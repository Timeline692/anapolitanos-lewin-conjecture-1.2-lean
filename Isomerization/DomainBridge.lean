import Isomerization.LocalizedInversePairing
import Isomerization.PhysicalSchurPhysicalSource

/-!
# Domain bridge for milestone 1-B

This file supplies the two purely functional-analytic bridge lemmas that were
missing between the localized high (Dirichlet graph) domain of
`Isomerization.LocalizedInversePairing` and the physical Schur theory of
`Isomerization.PhysicalLowSchur` / `Isomerization.PhysicalSchurPhysicalSource`.

* **T1** `localizedHighDomain_starProjection_eq`:
  the localized high domain `ker (K.starProjection ∘ J)` is *exactly* the
  physical low complement form domain `Kᗮ.comap J`.

* **T2** `physicalSchurPhysicalSource_hSource`:
  the Riesz representative `physicalSchurCrossSource J K L F p` of the physical
  off-diagonal form `q ↦ F (L p) q` realizes the `hSource` hypothesis of
  `physicalSchurPair_eq_sub_transported_weakInverse`.  Because `hSource` asks for
  a vector of the ambient space `A` while `physicalSchurCrossSource` lives in the
  graph space `physicalLowComplementFormDomain J K`, the source is transported
  through the isometry equivalence `e` and the coordinate map `JA`; the precise
  hypothesis is that the composite `JA ∘ e` preserves the inner product
  (`hJA`), which is the minimal structural condition under which the
  identification can hold.  In the canonical case `A = Q`, `JA = id`,
  `e = refl` the statement is literally `physicalSchurCrossSource_riesz`.

* **T3** `norm_physicalSchurDiagonal_sub_dipoleModel_le_crossSource`:
  the bound `norm_physicalSchurDiagonal_sub_dipoleModel_le` with its `hSource`
  hypothesis eliminated, the source being the transported cross source.

No `sorry`/`admit`/`axiom` is used; the file is self-contained and checks with
`lake env lean -DwarningAsError=true Isomerization/DomainBridge.lean`.
-/

open ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace Isomerization

/-! ## T1: the two form domains coincide -/

section Domain

variable {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **T1.** For `P = K.starProjection` the localized high domain
`ker (P ∘ J)` is exactly the physical low complement `Kᗮ.comap J`.

Both sides are read pointwise: `P (J x) = 0 ↔ J x ∈ Kᗮ` is
`Submodule.starProjection_apply_eq_zero_iff`. -/
theorem localizedHighDomain_starProjection_eq
    (J : D →L[ℂ] H) (K : Submodule ℂ H) [K.HasOrthogonalProjection] :
    localizedHighDomain J (K.starProjection : H →L[ℂ] H) =
      physicalLowComplementFormDomain J K := by
  ext x
  show K.starProjection (J x) = 0 ↔ J x ∈ Kᗮ
  exact Submodule.starProjection_apply_eq_zero_iff K

end Domain

/-! ## T2: the cross source is the Riesz representative of the off-diagonal form -/

section Source

variable {D H A : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A]

/-- The Riesz identity for the physical cross source: for `q` in the physical
low complement, `⟪q, crossSource p⟫ = F (L p) q`.

This is the public form of the private
`Isomerization.physicalSchurCrossSource_inner_rev` of
`Isomerization.PhysicalLowSchur`. -/
theorem physicalSchurCrossSource_riesz
    (J : D →L[ℂ] H) (K : Submodule ℂ H) (L : K →L[ℂ] D)
    (F : D →L⋆[ℂ] D →L[ℂ] ℂ) (hF : ∀ u v, conj (F u v) = F v u)
    (p : K) (q : physicalLowComplementFormDomain J K) :
    inner ℂ q (physicalSchurCrossSource J K L F p) = F q.val (L p) := by
  rw [← inner_conj_symm, physicalSchurCrossSource_inner, hF]

/-- The cross source is a state of the localized high domain of milestone 1-B.
This is the point where T1 is used: the graph vector representing the
off-diagonal form is an element of `ker (K.starProjection ∘ J)`. -/
theorem physicalSchurCrossSource_mem_localizedHighDomain
    (J : D →L[ℂ] H) (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (L : K →L[ℂ] D) (F : D →L⋆[ℂ] D →L[ℂ] ℂ) (p : K) :
    (physicalSchurCrossSource J K L F p).val ∈
      localizedHighDomain J (K.starProjection : H →L[ℂ] H) := by
  rw [localizedHighDomain_starProjection_eq J K]
  exact (physicalSchurCrossSource J K L F p).property

section Transport

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]

/-- **T2.** The `hSource` hypothesis of
`physicalSchurPair_eq_sub_transported_weakInverse` /
`norm_physicalSchurDiagonal_sub_dipoleModel_le` is satisfied by the transported
cross source `source p = JA (e (physicalSchurCrossSource J K L F p))`:
for every `p : K` and every `v` in the physical low complement,

`F v.val (L p) = ⟪JA (e v), source p⟫`.

The only extra hypothesis is `hJA`, the inner-product preservation of the
composite `JA ∘ e`; it is exactly what is needed to move the Riesz
representation of `q ↦ F (L p) q` from the graph space to the ambient space
`A` (see `physicalSchurPhysicalSource_hSource_of_inner_map` for the case where
`Q` itself carries an inner product and `JA` is an isometry). -/
theorem physicalSchurPhysicalSource_hSource
    (J : D →L[ℂ] H) (K : Submodule ℂ H) (L : K →L[ℂ] D)
    (F : D →L⋆[ℂ] D →L[ℂ] ℂ) (hF : ∀ u v, conj (F u v) = F v u)
    (e : physicalLowComplementFormDomain J K ≃ₗᵢ[ℂ] Q)
    (JA : Q →L[ℂ] A)
    (hJA : ∀ x y : physicalLowComplementFormDomain J K,
      inner ℂ (JA (e x)) (JA (e y)) = inner ℂ x y) :
    ∀ (p : K) (v : physicalLowComplementFormDomain J K),
      F v.val (L p) =
        inner ℂ (JA (e v)) (JA (e (physicalSchurCrossSource J K L F p))) := by
  intro p v
  calc
    F v.val (L p) = inner ℂ v (physicalSchurCrossSource J K L F p) :=
      (physicalSchurCrossSource_riesz J K L F hF p v).symm
    _ = inner ℂ (JA (e v)) (JA (e (physicalSchurCrossSource J K L F p))) :=
      (hJA v (physicalSchurCrossSource J K L F p)).symm

end Transport

section TransportInner

variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

/-- **T2, isometric form.** If `Q` is itself an inner product space and `JA`
preserves the inner product, then the inner-product preservation of the
composite `JA ∘ e` follows from `e` being a linear isometry equivalence. -/
theorem physicalSchurPhysicalSource_hSource_of_inner_map
    (J : D →L[ℂ] H) (K : Submodule ℂ H) (L : K →L[ℂ] D)
    (F : D →L⋆[ℂ] D →L[ℂ] ℂ) (hF : ∀ u v, conj (F u v) = F v u)
    (e : physicalLowComplementFormDomain J K ≃ₗᵢ[ℂ] Q)
    (JA : Q →L[ℂ] A)
    (hJA : ∀ x y : Q, inner ℂ (JA x) (JA y) = inner ℂ x y) :
    ∀ (p : K) (v : physicalLowComplementFormDomain J K),
      F v.val (L p) =
        inner ℂ (JA (e v)) (JA (e (physicalSchurCrossSource J K L F p))) :=
  physicalSchurPhysicalSource_hSource J K L F hF e JA fun x y => by
    rw [hJA]
    exact e.inner_map_map x y

end TransportInner

end Source

/-! ## T3: `hSource` eliminated from the Schur-diagonal bound -/

section Eliminate

variable {D H A Q : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q]

/-- **T3.** The exact-Schur-diagonal-versus-dipole-model bound of
`norm_physicalSchurDiagonal_sub_dipoleModel_le`, with the abstract `hSource`
hypothesis removed: the source is now the explicit transported cross source
`JA (e (physicalSchurCrossSource J K L F p))`, and `hSource` is discharged by
T2.  The approximation hypothesis consequently refers to that explicit source. -/
theorem norm_physicalSchurDiagonal_sub_dipoleModel_le_crossSource
    (J : D →L[ℂ] H) (K : Submodule ℂ H) (L : K →L[ℂ] D)
    (F : D →L⋆[ℂ] D →L[ℂ] ℂ) (hF : ∀ u v, conj (F u v) = F v u)
    {g : ℝ} (hg : 0 < g)
    (hG : ∀ w : physicalLowComplementFormDomain J K,
      g * ‖w‖ ^ 2 ≤ (physicalSchurComplementPair J K F w w).re)
    (e : physicalLowComplementFormDomain J K ≃ₗᵢ[ℂ] Q)
    (JA : Q →L[ℂ] A) (B : Q →L⋆[ℂ] Q →L[ℂ] ℂ)
    (U : A →L[ℂ] Q)
    (hB : ∀ v w : physicalLowComplementFormDomain J K, B (e v) (e w) = F v.val w.val)
    (hU : ∀ t v, B v (U t) = inner ℂ (JA v) t)
    (hJA : ∀ x y : physicalLowComplementFormDomain J K,
      inner ℂ (JA (e x)) (JA (e y)) = inner ℂ x y)
    (p : K) (dipole : ℂ) {r ε : ℝ}
    (hApprox : ‖inner ℂ (JA (e (physicalSchurCrossSource J K L F p)))
        (JA (U (JA (e (physicalSchurCrossSource J K L F p))))) -
      (r⁻¹ ^ 6 : ℝ) • dipole‖ ≤ ε) :
    ‖physicalSchurPair J K L F hg hG p p -
      (F (L p) (L p) - (r⁻¹ ^ 6 : ℝ) • dipole)‖ ≤ ε :=
  norm_physicalSchurDiagonal_sub_dipoleModel_le J K L F hF hg hG e JA B U
    (fun p => JA (e (physicalSchurCrossSource J K L F p))) hB hU
    (physicalSchurPhysicalSource_hSource J K L F hF e JA hJA) p dipole hApprox

end Eliminate

end Isomerization
