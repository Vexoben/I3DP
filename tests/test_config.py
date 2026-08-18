from pathlib import Path

from i3dp.config import Config, DEFAULT_TLA2TOOLS_JAR


def test_default_tlc_jar_is_resolved_from_project_root(monkeypatch, tmp_path):
    monkeypatch.delenv("TLA2TOOLS_JAR", raising=False)

    config = Config(base_dir=tmp_path)

    assert config.tla2tools_jar_path == DEFAULT_TLA2TOOLS_JAR
    assert config.tla2tools_jar_path.is_file()


def test_relative_tlc_jar_override_is_resolved_from_base_dir(monkeypatch, tmp_path):
    monkeypatch.setenv("TLA2TOOLS_JAR", "custom/tla2tools.jar")

    config = Config(base_dir=tmp_path)

    assert config.tla2tools_jar_path == Path(tmp_path, "custom/tla2tools.jar")
