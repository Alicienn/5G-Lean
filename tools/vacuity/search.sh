#!/usr/bin/env bash
# Runs tools/vacuity/Search.lean on every theorem, in shards, restarting a shard that
# crashes, stops making progress or grows too large. Run it after `lake build`.
# Usage: tools/vacuity/search.sh [shards]   (results in build/vacuity/shard*.tsv)
set -u
shards=${1:-3}
cd "$(dirname "$0")/../.." || exit 1
dir=build/vacuity
mkdir -p "$dir"

run_shard() {
  local shard=$1 out=$dir/shard$1.tsv pid big code before
  touch "$out"
  while true; do
    before=$(grep -c '^BEGIN' "$out")
    VACUITY_SHARD=$shard VACUITY_SHARDS=$shards VACUITY_OUT=$out \
      lake env lean tools/vacuity/Search.lean > "$dir/shard$shard.log" 2>&1 &
    pid=$!
    while kill -0 "$pid" 2>/dev/null; do
      sleep 10
      # `lake env` runs `lean` as a child; private memory above 3.8 GB means a runaway term.
      big=$(for c in $(pgrep -P "$pid"); do
        awk '/RssAnon/{print $2}' "/proc/$c/status" 2>/dev/null; done | sort -n | tail -1)
      if [ $(($(date +%s) - $(stat -c %Y "$out"))) -gt 120 ] || [ "${big:-0}" -gt 3800000 ]; then
        echo "stopped at: $(grep '^BEGIN' "$out" | tail -1)" >> "$dir/shard$shard.hangs"
        pkill -P "$pid"
        kill "$pid"
        touch "$out"
        break
      fi
    done
    wait "$pid"
    code=$?
    [ "$code" -eq 0 ] && return 0
    # A failed run that reached no new theorem would fail again.
    [ "$(grep -c '^BEGIN' "$out")" -gt "$before" ] ||
      { echo "shard $shard failed, see $dir/shard$shard.log"; return 1; }
  done
}

pids=()
for ((s = 0; s < shards; s++)); do
  run_shard "$s" &
  pids+=("$!")
done
status=0
for p in "${pids[@]}"; do wait "$p" || status=1; done
echo "Verdicts (theorem rows only):"
cat "$dir"/shard*.tsv | grep -v '^BEGIN\|^STAGE' | awk -F'\t' '{n = split($5, t, ","); print n ? t[n] : "no-hypothesis"}' | sort | uniq -c
exit $status
