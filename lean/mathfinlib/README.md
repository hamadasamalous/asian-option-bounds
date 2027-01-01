# The theorem for two quoted maturities, written for MathFinLib

`EarlierAveragingDates.lean` is a module for [MathFinLib](https://github.com/formal-applied-math/mathfinlib). It
proves Conjecture 5.4 of Stebegg (2014), the open problem MF-OP-055 of that library
([issue 1399](https://github.com/formal-applied-math/mathfinlib/issues/1399)), with the library's own definitions
`IsMartingaleCoupling` and `erealIntegral`. The proof is the one in `../TwoDates.lean`.

- `MathFinLib.asian_twoDate_optimiser_dominates`: the statement of the issue.
- `MathFinLib.exists_isMartingaleCoupling_erealIntegral_le`: for given dates one martingale coupling serves all
  convex payoffs at once.

The module builds on commit `02bf5f8` of MathFinLib (Lean 4.36.0). It contains no `sorry`, and its only axioms are
`propext`, `Classical.choice` and `Quot.sound`. To check it, copy the file to
`MathFinLib/Probability/Martingales/` in a clone of MathFinLib at that commit and run

```
lake exe cache get
lake build MathFinLib.Probability.Martingales.EarlierAveragingDates
```

The module cites three works by keys that are not in the library's bibliography yet:

```bibtex
@misc{Stebegg2014,
  author = {Stebegg, Florian},
  title  = {Model-independent pricing of {A}sian options via optimal martingale transport},
  year   = {2014},
  eprint = {1412.1429},
  archivePrefix = {arXiv}
}

@misc{Samalous2026,
  author = {Samalous, Hamada},
  title  = {Model-independent price bounds for {A}sian options with several maturities},
  year   = {2026},
  url    = {https://github.com/hamadasamalous/asian-option-bounds},
  note   = {Preprint, December 2026}
}

@misc{Rubtsov2026,
  author = {Rubtsov, Bogdan},
  title  = {Earlier averaging dates in the robust pricing of {A}sian options},
  year   = {2026},
  doi    = {10.5281/zenodo.25785096},
  note   = {Preprint, Zenodo, 30 December 2026}
}
```

Licence of this folder: Apache 2.0, as in MathFinLib.
