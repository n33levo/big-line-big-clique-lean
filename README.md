# Big-line–big-clique

A Lean 4 formalization of *The big-line–big-clique conjecture is true* by Sohail (Neel) Sarkar.

For every ℓ, k ≥ 2, every sufficiently large finite set of points in the real plane contains ℓ collinear points or k pairwise visible points. Visibility is measured against the entire point set.

The library also proves the strengthened theorem allowing deletion of visibility edges with bounded maximum degree.

## Reading

- [Paper](paper/view.pdf) and [LaTeX source](paper/BLBC_projective_rigidity.tex).
- [Main results](Lean/BLBC.lean).
- [Theorem statements](Lean/Manuscript/Targets.lean).
- [Final proof](Lean/Proof/Final.lean).

## Building

The PDF is the submitted copy. Compiling the source reproduces its pages without the arXiv submission stamp.

Install [Lean and Elan](https://lean-lang.org/install/), then run

```sh
lake exe cache get
lake build
```

Lean and Mathlib are pinned to `v4.36.0`. The build checks the proofs and their axiom dependencies. GitHub Actions also runs a fresh kernel replay and compiles the paper. The only permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.

To compile the paper, run

```sh
cd paper
latexmk -pdf BLBC_projective_rigidity.tex
```

## Using

```lean
import BLBC

#check BLBC.main_theorem
#check BLBC.conjecture_verified
#check BLBC.green_70
#check BLBC.finite_threshold
```

All Lean sources are in `Lean/`. The manuscript and its source are in `paper/`.
