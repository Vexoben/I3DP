import argparse
import json
import subprocess

import pytest

import i3dp_cli
from i3dp import cli
from i3dp import llm_interface


@pytest.fixture(autouse=True)
def reset_execution_log_state(monkeypatch):
    monkeypatch.delenv("I3DP_LLM_PROVIDER", raising=False)
    llm_interface.configure_llm_execution_log(
        spec_name="unused",
        seed=0,
    )
    yield
    llm_interface.configure_llm_execution_log(
        spec_name="unused",
        seed=0,
    )


def test_recorded_completion_replays_without_api_call(tmp_path, monkeypatch):
    log_path = tmp_path / "mongo.jsonl"
    prompt = "large Mongo prompt"
    response = '[{"clause_name":"term","clause":"currentTerm[s] >= 0"}]'

    monkeypatch.setattr(
        llm_interface,
        "_resolve_model",
        lambda model: (model, object()),
    )
    monkeypatch.setattr(
        llm_interface,
        "_request_llm_completion",
        lambda client, model, value: response,
    )
    llm_interface.configure_llm_execution_log(
        record_path=str(log_path),
        spec_name="MongoLoglessDynamicRaft",
        seed=123,
    )

    assert llm_interface._call_llm("anthropic/test", prompt) == response

    lines = [json.loads(line) for line in log_path.read_text().splitlines()]
    assert lines[0]["spec_name"] == "MongoLoglessDynamicRaft"
    assert lines[0]["seed"] == 123
    assert lines[1]["prompt"] == prompt
    assert lines[1]["response"] == response

    llm_interface.configure_llm_execution_log(
        replay_path=str(log_path),
        spec_name="MongoLoglessDynamicRaft",
        seed=123,
    )
    monkeypatch.setattr(
        llm_interface,
        "_resolve_model",
        lambda model: pytest.fail("replay attempted to resolve an API client"),
    )

    assert llm_interface._call_llm("different/replay-model", prompt) == response
    llm_interface.finish_llm_execution_log()


def test_claude_code_completions_record_and_replay(tmp_path, monkeypatch):
    monkeypatch.setenv("I3DP_LLM_PROVIDER", "claude-code")
    monkeypatch.setenv("ANTHROPIC_API_KEY", "test-key")
    calls = []
    response = '[{"clause_name":"term","clause":"currentTerm[s] >= 0"}]'

    def run_claude(command, **kwargs):
        assert command[:2] == ["claude", "--print"]
        assert command[command.index("--tools") + 1] == ""
        assert "--no-session-persistence" in command
        assert "ANTHROPIC_API_KEY" not in kwargs["env"]
        calls.append((command[-1], kwargs["input"]))
        return subprocess.CompletedProcess(
            command, 0, json.dumps({"result": response, "is_error": False}), ""
        )

    monkeypatch.setattr(llm_interface.subprocess, "run", run_claude)
    log_path = tmp_path / "claude-code.jsonl"
    llm_interface.configure_llm_execution_log(
        record_path=str(log_path),
        spec_name="test",
        seed=123,
    )

    assert llm_interface._call_llm("anthropic/claude-opus-4.6", "first") == response
    assert llm_interface._call_llm("sonnet", "second") == response
    assert calls == [("claude-opus-4-6", "first"), ("sonnet", "second")]

    llm_interface.configure_llm_execution_log(
        replay_path=str(log_path),
        spec_name="test",
        seed=123,
    )
    assert llm_interface._call_llm(None, "first") == response
    assert llm_interface._call_llm(None, "second") == response
    assert len(calls) == 2
    llm_interface.finish_llm_execution_log()


def test_claude_code_reports_login_failure(monkeypatch):
    monkeypatch.setenv("I3DP_LLM_PROVIDER", "claude-code")
    monkeypatch.setattr(
        llm_interface.subprocess,
        "run",
        lambda command, **kwargs: subprocess.CompletedProcess(
            command, 1, '{"is_error": true, "result": "Not logged in"}', ""
        ),
    )

    with pytest.raises(llm_interface.ClaudeCodeError, match="Not logged in"):
        llm_interface._call_llm(None, "prompt")


def test_replay_warns_on_prompt_drift(tmp_path, monkeypatch, caplog):
    log_path = tmp_path / "mongo.jsonl"
    monkeypatch.setattr(
        llm_interface,
        "_resolve_model",
        lambda model: (model, object()),
    )
    monkeypatch.setattr(
        llm_interface,
        "_request_llm_completion",
        lambda client, model, prompt: "[]",
    )
    llm_interface.configure_llm_execution_log(
        record_path=str(log_path),
        spec_name="MongoLoglessDynamicRaft",
        seed=123,
    )
    llm_interface._call_llm("anthropic/test", "recorded prompt")
    llm_interface.configure_llm_execution_log(
        replay_path=str(log_path),
        spec_name="MongoLoglessDynamicRaft",
        seed=123,
    )

    assert llm_interface._call_llm("anthropic/test", "different prompt") == "[]"
    assert "prompt mismatch" in caplog.text
    llm_interface.finish_llm_execution_log()


def test_replay_exhaustion_uses_specialized_error(tmp_path, monkeypatch):
    log_path = tmp_path / "mongo.jsonl"
    monkeypatch.setattr(
        llm_interface,
        "_resolve_model",
        lambda model: (model, object()),
    )
    monkeypatch.setattr(
        llm_interface,
        "_request_llm_completion",
        lambda client, model, prompt: "[]",
    )
    llm_interface.configure_llm_execution_log(
        record_path=str(log_path),
        spec_name="MongoLoglessDynamicRaft",
        seed=123,
    )
    llm_interface._call_llm("anthropic/test", "recorded prompt")
    llm_interface.configure_llm_execution_log(
        replay_path=str(log_path),
        spec_name="MongoLoglessDynamicRaft",
        seed=123,
    )

    assert llm_interface._call_llm("anthropic/test", "recorded prompt") == "[]"
    with pytest.raises(llm_interface.LLMReplayExhaustedError):
        llm_interface._call_llm("anthropic/test", "extra prompt")


def test_replay_requires_every_completion_to_be_consumed(tmp_path, monkeypatch):
    log_path = tmp_path / "mongo.jsonl"
    monkeypatch.setattr(
        llm_interface,
        "_resolve_model",
        lambda model: (model, object()),
    )
    monkeypatch.setattr(
        llm_interface,
        "_request_llm_completion",
        lambda client, model, prompt: "[]",
    )
    llm_interface.configure_llm_execution_log(
        record_path=str(log_path),
        spec_name="MongoLoglessDynamicRaft",
        seed=123,
    )
    llm_interface._call_llm("anthropic/test", "recorded prompt")
    llm_interface.configure_llm_execution_log(
        replay_path=str(log_path),
        spec_name="MongoLoglessDynamicRaft",
        seed=123,
    )

    with pytest.raises(llm_interface.LLMExecutionLogError, match="1 unused"):
        llm_interface.finish_llm_execution_log()


def test_replay_rejects_wrong_protocol_and_seed(tmp_path, monkeypatch):
    log_path = tmp_path / "mongo.jsonl"
    monkeypatch.setattr(
        llm_interface,
        "_resolve_model",
        lambda model: (model, object()),
    )
    monkeypatch.setattr(
        llm_interface,
        "_request_llm_completion",
        lambda client, model, prompt: "[]",
    )
    llm_interface.configure_llm_execution_log(
        record_path=str(log_path),
        spec_name="MongoLoglessDynamicRaft",
        seed=123,
    )

    with pytest.raises(llm_interface.LLMExecutionLogError, match="not 'Simple'"):
        llm_interface.configure_llm_execution_log(
            replay_path=str(log_path),
            spec_name="Simple",
            seed=123,
        )
    with pytest.raises(llm_interface.LLMExecutionLogError, match="not 456"):
        llm_interface.configure_llm_execution_log(
            replay_path=str(log_path),
            spec_name="MongoLoglessDynamicRaft",
            seed=456,
        )


def test_cli_restores_seed_from_replay_metadata(tmp_path):
    log_path = tmp_path / "mongo.jsonl"
    llm_interface.configure_llm_execution_log(
        record_path=str(log_path),
        spec_name="MongoLoglessDynamicRaft",
        seed=123,
    )
    args = argparse.Namespace(llm_replay=str(log_path), seed=None)

    cli._apply_llm_replay_seed(args)

    assert args.seed == 123


@pytest.mark.parametrize(
    ("provider", "arguments"),
    [
        ("openrouter", ["--llm-replay", "mongo.jsonl"]),
        ("claude-code", ["--spec", "TwoPhase"]),
    ],
)
def test_wrapper_allows_alternate_llm_access_without_api_key(
    monkeypatch, provider, arguments
):
    monkeypatch.setenv("I3DP_LLM_PROVIDER", provider)
    monkeypatch.delenv("OPENROUTER_API_KEY", raising=False)
    monkeypatch.setattr(
        i3dp_cli,
        "_run_with_output_capture",
        lambda argv: 7,
    )

    assert i3dp_cli.main(arguments) == 7


def test_output_capture_closes_tee_before_output_handle(monkeypatch, tmp_path):
    output_path = tmp_path / "run.out"
    monkeypatch.setattr(i3dp_cli, "_resolve_output_file", lambda argv: output_path)
    monkeypatch.setattr(i3dp_cli, "_run_cli_main", lambda: 0)
    monkeypatch.setattr(i3dp_cli, "update_success_output_backup", lambda *args: None)

    assert i3dp_cli._run_with_output_capture(["--spec", "Test"]) == 0
    assert "=== RETURN CODE: 0 ===" in output_path.read_text()
