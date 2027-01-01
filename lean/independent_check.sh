#!/bin/sh
# Second check, after check.sh: exports the theorems with everything they rest on and checks the
# export with nanoda, a type checker for Lean written separately in Rust.
# leanexport and nanoda_bin come with the Lean 4.37.0 toolchain.
set -e
cd "$(dirname "$0")"
BIN="$(lean --print-prefix)/bin"
lake env "$BIN/leanexport" AsianHedge LowestPrice Models TwoDates -- \
  AsianHedge.asian_iff_simple AsianHedge.asian_iff_simple_general AsianHedge.price_le_of_simple \
  AsianHedge.convexity_needed AsianHedge.nonneg_weights_needed AsianHedge.env_sub_mono \
  AsianHedge.GoodOn.next AsianHedge.GoodOn.observe \
  AsianHedge.lowest_two AsianHedge.lowest_one AsianHedge.merge_step \
  AsianHedge.highest_price AsianHedge.highest_price_general AsianHedge.swap AsianHedge.move \
  AsianHedge.lowest_price AsianHedge.merge \
  AsianTwoDates.stebegg_conjecture AsianTwoDates.exists_martingaleLaw > export.ndjson
"$BIN/nanoda_bin" nanoda.json
