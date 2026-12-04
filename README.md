# Anapolitanos–Lewin Conjecture 1.2

Lean 4 formalization of [the original conjecture](https://doi.org/10.1007/s00205-019-01475-5).

[`Isomerization.conjecture12_proved`](Isomerization/CoulombConjecture12Proof.lean#L54) proves that two local minima of a neutral Coulomb molecule whose energies lie strictly below the mountain-pass level can be joined by a uniformly bounded sequence of nuclear paths whose maximum energies converge to that level.

- **Toolchain:** Lean 4.24.0 and Mathlib v4.24.0.
- **[Axiom audit](Audit.lean):** `propext`, `Classical.choice`, and `Quot.sound` only.

**The paper’s stronger conclusion that a single path attains the mountain-pass level has not been formalized in Lean.**
