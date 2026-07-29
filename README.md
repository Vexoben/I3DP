<div align="center">

# I3DP

**Automatic Inductive Invariant Inference for TLA+ Protocols**

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Python 3.10+](https://img.shields.io/badge/Python-3.10%2B-3776AB.svg)](https://www.python.org/)
[![Java 11+](https://img.shields.io/badge/Java-11%2B-ED8B00.svg)](https://www.java.com/)

</div>

---

This repository accompanies the I3DP paper and contains the implementation, benchmark suite, proof artifacts, and evaluation scripts used to study automatic inductive invariant inference for TLA+ protocols.

I3DP targets safety verification of TLA+ specifications. It generates candidate inductive strengthenings, records run artifacts for debugging and reproduction, and can be paired with the [TLA+ proof system](https://tla.msr-inria.inria.fr/tlaps/content/Home.html) (TLAPS) for mechanized proof checking.

> **Paper:** *I3DP: Automatic Inductive Invariant Inference for TLA+ Protocols* (SOSP 2026).

## Environment

The artifact was developed and evaluated on the following setup:

- **OS:** macOS 26.5
- **Python:** 3.11.14
- **Hardware:** MacBook Pro with Apple M4 Pro (12 cores: 8 performance + 4 efficiency), 48 GB memory

No deliberate malicious or destructive operations are performed by any component of this artifact.

## What Is In This Repository

| Path | Description |
|:-----|:------------|
| `src/i3dp/` | Core implementation |
| `i3dp_cli.py` | Main CLI wrapper used for benchmark runs |
| `benchmarks/` | Benchmark specifications, configs, and proof files |
| `outputs/` | Saved benchmark outputs |
| `replays/` | Recovered LLM replay logs for all 29 benchmarks |
| `run_benchmarks.py` | Batch runner for the benchmark suite |
| `replay_all.py` | Offline replay runner for the complete benchmark suite |
| `evaluate_benchmarks.py` | Result summarization script |
| `evaluate_replays.py` | Replay result summarization script |
| `checkproofs.py` | TLAPS proof-checking report generator |
| `lib/tla2tools-checkall.jar` | Bundled TLC jar |
| `LICENSE` | MIT license for this release |

## Prerequisites

- **Java** 11 or newer, available on `PATH`, or pointed to by `JAVA_EXE`
- **Python** 3.10 or newer
- **Apalache** — artifacts were evaluated with Apalache 0.52.1; we expect later versions (up to at least v0.58.2) to work without issues. Download from [apalache-mc releases](https://github.com/informalsystems/apalache/releases), ensure `apalache-mc` is on `PATH`, or set `APALACHE_EXE=/path/to/apalache-mc`
- **LLM API key** — required only for live runs; obtain an [OpenRouter API key](https://openrouter.ai/) and set `OPENROUTER_API_KEY` to generate candidate invariants via LLM
- **TLAPS** (optional, for proof checking) — install from [TLAPS releases](https://github.com/tlaplus/tlapm/releases); required only if running `checkproofs.py`

The repository ships with a modified TLC jar at `lib/tla2tools-checkall.jar`, sourced from the [Endive repository](https://github.com/will62794/endive). This jar extends the standard `tla2tools.jar` with a `checkall` mode that batch-checks all candidate invariants against reachable states in a single TLC run, significantly reducing per-iteration overhead. To override it, set `TLA2TOOLS_JAR=/path/to/tla2tools.jar`.

> [!TIP]
> If your system Python is externally managed and rejects `pip install -e .`, use a virtual environment or a Conda environment.

> [!NOTE]
> IC3 queries (consecution, frontier, predecessor, and clause checks) default to Apalache. Pass `--tlc` to `run_benchmarks.py` to use TLC for all IC3 queries instead, which is faster for some protocols. Three protocols (`learning_switch`, `learning_switch_i4`, `paxos_epr`) cannot run IC3 queries under TLC and always use Apalache. Invariant screening is always performed by TLC regardless of this setting.

## Reproducing a Single Run

**Install and run:**

```bash
python -m venv .venv
source .venv/bin/activate
python -m pip install -U pip
pip install -e .
export OPENROUTER_API_KEY="sk-or-v1-..."
```

For a minimal end-to-end run, start with a small benchmark such as `TwoPhase`:

```bash
python run_benchmarks.py TwoPhase
```

`run_benchmarks.py` accepts either a benchmark alias such as `TwoPhase`, a benchmark directory such as `benchmarks/TwoPhase`, or a full spec stem such as `benchmarks/TwoPhase/TwoPhase`.

<details>
<summary><b>Typical outputs for one run</b></summary>

- Terminal output mirrored to `outputs/benchmarks/TwoPhase.out`
- Generated intermediate files under `benchmarks/TwoPhase/gen_tla/`
- Reachable-state and auxiliary data under `benchmarks/TwoPhase/states/` and `benchmarks/TwoPhase/tmp/`
- Per-run logs and debug bundles under `benchmarks/TwoPhase/results/`

</details>

If the run succeeds, the log includes an `IndAuto ==` block together with clause counts and timing statistics.

## Replaying Without LLM API Calls

We extracted the LLM responses from the saved run logs and stored them in `replays/`. These files cover all 29 benchmarks and allow the runs to be replayed without LLM API calls.

Run a quick API-free check:

```bash
python replay_all.py Consensus
```

Replay the complete benchmark suite:

```bash
python replay_all.py
```

The runner processes the benchmarks sequentially and writes each console log to `outputs/replays/<benchmark>.out`.

The Mongo replay is expected to take approximately 1–2 hours.

A successful single replay reports that every recorded completion was consumed and an inductive invariant was found:

```text
LLM replay consumed all ... recorded completions
Inductive invariant found!
[PASS] MongoLoglessDynamicRaft
```

A successful complete replay ends with:

```text
Replay summary: 29/29 passed
```

Evaluate the saved replay outputs:

```bash
python evaluate_replays.py
```

## Reproducing the Batch Evaluation

Run the default baseline suite:

```bash
python run_benchmarks.py
```

Run selected benchmarks only:

```bash
python run_benchmarks.py TwoPhase Simple
```

Runs are sequential by design.

To switch the LLM model (e.g., for the weaker-model ablation in the paper):

```bash
python run_benchmarks.py --llm_model google/gemini-3-flash-preview
```

The default is `anthropic/claude-opus-4.6`.

Summarize saved outputs:

```bash
python evaluate_benchmarks.py
```

This reads `outputs/` and converts run logs into compact summaries suitable for inspection or paper-oriented reporting.

## Benchmark Provenance

- 28 of the 29 benchmarks originate from the [Endive benchmark collection](https://github.com/will62794/endive).
- `paxos_epr` was sourced from the [IC3PO repository](https://github.com/avanhatt/IC3PO) and adapted to TLA+.

No original benchmark specifications were modified beyond what is required for correct TLC model checking (e.g., model-value declarations, symmetry-set annotations).

## Experiment-to-Paper Mapping

| Paper Table / Figure | Artifact Command | Output |
|:---------------------|:-----------------|:-------|
| Table 1 (I3DP column) | `python run_benchmarks.py` | Per-benchmark `.out` files under `outputs/benchmarks/` |
| Table 1 (LLM-var ablation) | `python run_benchmarks.py --llm_model google/gemini-3-flash-preview` | Same as above; back up `outputs/` before switching models |
| Table 1 (paper-style summary) | `python evaluate_benchmarks.py` | Printed table with Time and Inv columns |
| Table 1 (offline replay) | `python replay_all.py` | Per-benchmark replay logs under `outputs/replays/` |
| Table 1 (replay summary) | `python evaluate_replays.py` | Replay table and pass/fail summary |
| TLAPS unbounded proofs (Section 5.3) | `python checkproofs.py` | Proof-checking report for all `*_IndProofs.tla` files |

## Expected Resource Usage

Approximate resource usage per benchmark:

| Benchmark | Est. Time | Benchmark | Est. Time |
|:----------|----------:|:----------|----------:|
| Consensus | ~1 s | TCommit | ~1 s |
| lockserver | ~60 s | Simple | ~50 s |
| toy_consensus | ~34 s | SimpleRegular | ~45 s |
| firewall | ~35 s | simple_decentralized_lock | ~35 s |
| majorityset_leader_election | ~40 s | quorum_leader_election | ~41 s |
| toy_consensus_forall | ~42 s | simple_election | ~46 s |
| naive_consensus | ~55 s | lockserv | ~90 s |
| toy_consensus_epr | ~91 s | lockserv_automaton | ~92 s |
| consensus_wo_decide | ~92 s | sharded_kv | ~117 s |
| consensus_epr | ~122 s | client_server_ae | ~153 s |
| TwoPhase | ~165 s | two_phase_commit | ~171 s |
| sharded_kv_no_lost_keys | ~188 s | client_server_db_ae | ~198 s |
| learning_switch | ~315 s | consensus_forall | ~383 s |
| learning_switch_i4 | ~434 s | paxos_epr | ~1,806 s |
| MongoLoglessDynamicRaft | ~4,525 s | | |

**Total suite:** expect 2.5–3.5 hours wall-clock for a full sequential run. Disk usage per benchmark is typically under 200 MB for intermediate artifacts.

Timeout is 600 s per benchmark by default; `paxos_epr` and `MongoLoglessDynamicRaft` are given 2 hours each.
