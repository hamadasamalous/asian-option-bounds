# Model-independent price bounds for Asian options with several maturities: proofs in Lean and numbers

Lean files and scripts for the preprint of the same name by Hamada Samalous (December 2026).

The author set the questions, directed the work and takes full responsibility for the content. He used
Claude (Anthropic) to search the literature and to develop the proofs, the code and the text.

- `asian_option_bounds_paper.pdf`: the paper, a preprint that has not been peer reviewed. The MIT licence in this
  repository covers the code only; the paper is (c) 2026 Hamada Samalous, all rights reserved.
- `lean/AsianHedge.lean`, hedging, highest price: Theorem 2 of the paper (`asian_iff_simple`), its extension
  to payoffs that also depend on the last price (`asian_iff_simple_general`), examples showing that convexity
  and weights >= 0 are needed, and a bound on expected payoffs in finitely branching models
  (`price_le_of_simple`).
- `lean/LowestPrice.lean`, hedging, lowest price: Theorem 4 of the paper (`lowest_two`) and the case of one
  maturity that is itself an averaging date (`lowest_one`).
- `lean/Models.lean`, prices: Theorem 1 (`highest_price`, `highest_price_general`) and Theorem 3
  (`lowest_price`) for finitely many averaging dates and prices with finitely many values.
- `lean/DefinitionCheck.lean`: what the definitions say, written out for small cases.
- `lean/check.sh` builds the proofs (Lean 4.37.0, Mathlib v4.37.0), prints the axioms used and checks the
  definitions; `lean/independent_check.sh` checks the proofs again with a separately written checker.
- `numbers/construction.py`: carries out the constructions in the proofs of Theorems 1 and 3 for random
  martingales, in exact fractions (no packages; about two minutes).
- `numbers/check_numbers.py`: the numbers in Sections 2, 5, 6 and 7 (numpy, scipy; about six minutes).
- `numbers/price_range.py`: Figure 1 and its numbers (numpy, scipy, matplotlib; one minute).

Not formalised: the limit arguments that lead from finitely many dates and values to general martingales and
averaging rules, the models that show that the bounds are sharp, the versions with restricted prices,
Corollary 2 and the examples. Their proofs are in the paper.

What to read first in the Lean files: the definitions `Period`, `Observe`, `Asian`, `Simple` (AsianHedge.lean)
and `Mart`, `Dates`, `weights`, `sums`, `quoted`, `dot` (Models.lean), then the statements of
`asian_iff_simple`, `lowest_two`, `highest_price` and `lowest_price`. Everything else is proof.
