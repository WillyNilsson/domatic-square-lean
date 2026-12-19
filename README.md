# Domatic numbers of a Cartesian square are not bounded by those of the factor

Paper, Lean proof and finite checks. Direction: Willy Nilsson. Constructions and original Lean proof:
ChatGPT (GPT-6.3 Astra). Review, port to Lean 4.33.1, verification script and manuscript: Claude (Fable 5.2).

- `paper.pdf`, `paper.tex`, `references.bib`: the note.
- `Square.lean`: Lean 4 proof of the general theorem, standard library only. Final theorem
  `SquareExample.unboundedSquare`; reported axioms `propext`, `Classical.choice`, `Quot.sound`.
- `verify.py`: exhaustive checks of the 21-vertex example and of the construction for n = 1, 2.

    lake build
    python3 -I -S -B verify.py

The same files are kept in https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions under research/open-problem-sprint/graph-products/certxiv-package.
