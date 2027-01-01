# Model-independent price bounds for Asian options with several maturities: proofs in Lean and numbers

Lean files and scripts for the preprint of the same name by Hamada Samalous (December 2026).

Hamada Samalous developed this work with Claude (Anthropic): the literature search, the proofs, the code and the
text. He set the questions, directed the work and takes full responsibility for the content.

- `asian_option_bounds_paper.pdf`: the paper, a preprint that has not been peer reviewed. The MIT licence in this
  repository covers the code only (`lean/mathfinlib` is under Apache 2.0); the paper is (c) 2026 Hamada Samalous,
  all rights reserved.
- `lean/AsianHedge.lean`, hedging, highest price: Theorem 2 of the paper (`asian_iff_simple`), its extension
  to payoffs that also depend on the last price (`asian_iff_simple_general`), examples showing that convexity
  and weights >= 0 are needed, and a bound on expected payoffs in finitely branching models
  (`price_le_of_simple`).
- `lean/LowestPrice.lean`, hedging, lowest price: Theorem 4 of the paper (`lowest_two`) and the case of one
  maturity that is itself an averaging date (`lowest_one`).
- `lean/Models.lean`, prices: Theorem 1 (`highest_price`, `highest_price_general`) and Theorem 3
  (`lowest_price`) for finitely many averaging dates and prices with finitely many values.
- `lean/TwoDates.lean`, prices for two quoted maturities and general laws: Corollary 1 of the paper, that is
  Conjecture 5.4 of Stebegg (2014) (`stebegg_conjecture`), and the stronger statement that one model serves
  all convex payoffs (`exists_martingaleLaw`). The laws may be continuous and unbounded, and no result outside
  Mathlib is assumed. This file was added after the paper was submitted, and the paper does not mention it yet.
- `lean/mathfinlib/EarlierAveragingDates.lean`: the same theorem written with the definitions of MathFinLib, for
  its open problem MF-OP-055. It builds inside that library and not here; the README in that folder says how.
- `lean/DefinitionCheck.lean`: what the definitions say, written out for small cases.
- `lean/check.sh` builds the proofs (Lean 4.37.0, Mathlib v4.37.0), prints the axioms used and checks the
  definitions; `lean/independent_check.sh` checks the proofs again with a separately written checker.
- `numbers/construction.py`: carries out the constructions in the proofs of Theorems 1 and 3 for random
  martingales, in exact fractions (no packages; about two minutes).
- `numbers/check_numbers.py`: the numbers in Sections 2, 5, 6 and 7 (numpy, scipy; about six minutes).
- `numbers/price_range.py`: Figure 1 and its numbers (numpy, scipy, matplotlib; one minute).

Not formalised: Theorem 1 for general laws beyond Corollary 1, that is, for more than two quoted maturities or
for an average over many dates, and Theorem 3 for general laws (the limit arguments are in the paper); the models
that show that the bounds are sharp; the versions with restricted prices; Corollary 2 and the examples.

Independent work: B. Rubtsov, *Earlier averaging dates in the robust pricing of Asian options* (December 2026,
https://doi.org/10.5281/zenodo.25785096), proves the conjecture by a different argument and asks what holds for
more than two quoted dates. That is Theorem 1 of the paper here. The next version of the paper will cite the
note.

What to read first in the Lean files: the definitions `Period`, `Observe`, `Asian`, `Simple` (AsianHedge.lean),
`Mart`, `Dates`, `weights`, `sums`, `quoted`, `dot` (Models.lean), and `expect`, `IsMartingaleLaw`
(TwoDates.lean), then the statements of `asian_iff_simple`, `lowest_two`, `highest_price`, `lowest_price` and
`stebegg_conjecture`. Everything else is proof.
