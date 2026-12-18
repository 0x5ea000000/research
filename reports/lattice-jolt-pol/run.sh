#!/usr/bin/env bash
# PoL on Lattice Jolt, branch whiteout/e2e (a065660). Steps follow examples/mdoc-verify/README.md.
# Usage: run.sh clear|schedules|zk [workload]     workload: pol (default) or mdoc
# Optional: JOLT_BENCH_THREADS=1 for one prover thread, JOLT_POL_LOG_T=20 for a 2^20 padded trace.
set -euo pipefail
root=${JOLT_POL_ROOT:?directory that holds jolt/ (the patched checkout) and cli/}
export PATH="$root/cli/bin:$PATH"
cd "$root/jolt"
mkdir -p "$root/runs"
workload=${2:-pol}
export JOLT_BENCH_WORKLOAD=$workload
sched="$PWD/target/$workload-schedules"
tag="$workload-t${JOLT_BENCH_THREADS:-all}"

case "${1:-}" in
clear)
    # Akita proof without zero knowledge.
    cargo test --release -p jolt-prover --features akita,prover-fixtures --test akita_zk_e2e \
        benchmark::clear_vs_akita_zk -- --exact --ignored --nocapture \
        2>&1 | tee "$root/runs/clear-$tag.log"
    ;;
schedules)
    # One-time: Whiteout schedule rows for this workload's opening shape.
    # (The README passes a rejection parameter 32; this branch's binary takes none.)
    mkdir -p "$sched"
    cp crates/jolt-akita/schedules/jolt-fp128-{dense,onehot}-*.aks "$sched/"
    JOLT_ZK_SCHEDULE_CASES="$PWD/target/$workload-zk-shapes.json" cargo test --release \
        -p jolt-prover --features akita,zk,prover-fixtures --test akita_zk_e2e \
        schedule_cases::collect_mdoc_zk_schedule_cases -- --exact --ignored --nocapture \
        2>&1 | tee "$root/runs/schedules-$workload.log"
    cargo run --release -p jolt-akita --features zk --bin gen_zk_schedules -- \
        "target/$workload-zk-shapes.json" "$sched" \
        2>&1 | tee -a "$root/runs/schedules-$workload.log"
    ;;
zk)
    # Akita proof with Whiteout zero knowledge.
    JOLT_AKITA_SCHEDULE_DIR="$sched" \
        cargo test --release -p jolt-prover --features akita,zk,prover-fixtures --test akita_zk_e2e \
        benchmark::clear_vs_akita_zk -- --exact --ignored --nocapture \
        2>&1 | tee "$root/runs/zk-$tag.log"
    ;;
*)
    echo "usage: $0 clear|schedules|zk [pol|mdoc]" >&2
    exit 2
    ;;
esac
