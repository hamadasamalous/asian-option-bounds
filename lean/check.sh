#!/bin/sh
# Builds the proofs, prints the axioms behind each theorem and checks the definitions on small cases.
# Needs elan (https://lean-lang.org).
set -e
cd "$(dirname "$0")"
lake exe cache get          # compiled Mathlib, several GB
lake build
lake env lean Check.lean
lake env lean DefinitionCheck.lean && echo "definitions: no errors"
lake env leanchecker AsianHedge LowestPrice Models && echo "leanchecker: no errors"
