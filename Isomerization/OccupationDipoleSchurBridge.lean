import Isomerization.PhysicalDipoleSchurError
import Isomerization.CutoffSourcePairing
import Isomerization.OccupationAssignmentSchurSource
import Isomerization.OccupationAssignmentCrossBound

open scoped InnerProductSpace ComplexConjugate

noncomputable section
namespace Isomerization

/-- On the actual cutoff complement, convert the projected inverse-radius
estimate to the unprojected inverse-distance pairing needed by Schur. -/
theorem norm_localizedHighDiagonal_sub_le_inv_distance
    {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (JD : G →L[ℂ] H) (P : H →L[ℂ] H)
    (hP : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y))
    (U₀ : H →L[ℂ] localizedHighDomain JD P)
    (t : H) (z : ℂ) {C r R τ : ℝ}
    (hC : 0 ≤ C) (hr : 0 < r) (hτ : 0 < τ) (hscale : τ * r ≤ R)
    (hPair : ‖inner ℂ (t - P t) (JD (U₀ t).val) - z‖ ≤ C / R) :
    ‖inner ℂ t (JD (U₀ t).val) - z‖ ≤ (C / τ) * r⁻¹ := by
  have hEq := inner_cutoffSource_sub_lowProjection_eq JD P hP t (U₀ t)
  have h := hPair.trans (div_le_div_of_nonneg_left hC (mul_pos hτ hr) hscale)
  rw [hEq] at h
  exact h.trans_eq (by field_simp [hr.ne', hτ.ne'])

/-- A mass perturbation on the same cutoff complement, with a kinetic
residual and a cubic dipole source, gives a uniform diagonal Schur error. -/
theorem exists_localizedHighPerturbedSchur_dipole_error
    {G H α : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (JD : G →L[ℂ] H) (P : H →L[ℂ] H)
    (hP : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y))
    (F F₀ : G →L⋆[ℂ] G →L[ℂ] ℂ)
    (T : H →L[ℂ] H) (b x w : α → H) (z : α → ℂ)
    {g κ δ r R τ I M A B C N : ℝ}
    (hg : 0 < g) (hκ : 0 < κ) (hr : 1 ≤ r) (hτ : 0 < τ) (hscale : τ * r ≤ R)
    (hδ : 0 ≤ δ) (hSmall : δ ≤ g / 2) (hRate : δ ≤ I * r⁻¹) (hC : 0 ≤ C) :
    let Q := localizedHighDomain JD P
    let J := JD.comp Q.subtypeL
    ∀ (U₀ : H →L[ℂ] Q),
      (∀ (v u : Q), conj (F v.val u.val) = F u.val v.val) →
      (∀ v : Q, g * ‖J v‖ ^ 2 ≤ (F₀ v.val v.val).re) →
      (∀ v : Q, κ * ‖v‖ ^ 2 ≤ (F₀ v.val v.val).re) →
      (∀ f (v : Q), F₀ v.val (U₀ f).val = inner ℂ (J v) f) →
      (∀ v u : Q, ‖F v.val u.val - F₀ v.val u.val‖ ≤ δ * ‖J v‖ * ‖J u‖) →
      ‖J.comp U₀‖ ≤ M →
      (∀ a, ‖T (w a)‖ ≤ N) →
      (∀ a, ‖b a‖ ≤ A * r⁻¹ ^ 4) →
      (∀ a, ‖x a - ((r⁻¹ ^ 3 : ℝ) : ℂ) • T (w a)‖ ≤ B * r⁻¹ ^ 4) →
      (∀ a, ‖inner ℂ (T (w a) - P (T (w a))) (JD (U₀ (T (w a))).val) - z a‖ ≤ C / R) →
      ∃ U : H →L[ℂ] Q,
        (∀ f (v : Q), F v.val (U f).val = inner ℂ (J v) f) ∧
        ∀ a, ‖inner ℂ (b a + x a) ((J.comp U) (b a + x a)) - (r⁻¹ ^ 6 : ℝ) • z a‖ ≤
          ((A + B + N) * (I / ((g / 2) * g)) * (A + B + N) +
            (A + B) * M * (A + B + N) + N * M * (A + B) + C / τ) * r⁻¹ ^ 7 := by
  intro Q J U₀ hAdj hMass hGraph hSolve hMassDiff hM hN hb hx hPair
  have hClosed : IsClosed (Q : Set G) := isClosed_singleton.preimage (P.comp JD).continuous
  letI : CompleteSpace Q := hClosed.completeSpace_coe
  let i := Q.subtypeL
  let F' := ((F.flip.comp i).flip).comp i
  let F₀' := ((F₀.flip.comp i).flip).comp i
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hData := exists_physicalPerturbedWeakInverse_dipole_error J F' F₀' U₀ hg hκ
    hδ hSmall hr₀ hRate hAdj hMass hGraph hSolve hMassDiff hM
  obtain ⟨U, hU, hError⟩ := hData
  refine ⟨U, hU, ?_⟩
  intro a
  have hSource := norm_schurSource_add_residual_dipole_bounds (b a) (x a) (T (w a)) hr (hb a) (hN a) (hx a)
  have hCompare := norm_localizedHighDiagonal_sub_le_inv_distance JD P hP U₀ (T (w a)) (z a)
    hC hr₀ hτ hscale (hPair a)
  exact hError (b a + x a) (b a + x a) (T (w a)) (T (w a)) (z a)
    hSource.2 hSource.2 (hN a) hSource.1 hSource.1 hCompare

set_option maxHeartbeats 1400000 in
/-- Apply the Schur estimate to the actual interacting occupation form in
one assignment cell. The given sources use the same physical cutoff and
the same reduced inverse, without a graph identification between inverses. -/
theorem exists_occupationAssignmentHighSchur_dipole_error
    {n : ℕ} {α : Type*} (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    {ρ d : ℝ} (hρ : 0 < ρ) (hd : 0 < d) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hsep : Pairwise fun a b => 2 * ρ + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * ρ ≤ dist (c a) (c b)) (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ ρ)
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q)
    (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (P T : FermionAmbientL2 n →L[ℂ] FermionAmbientL2 n)
    (hP : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y))
    (b x w : α → FermionAmbientL2 n) (z : α → ℂ) (E shift : ℝ)
    {g r R τ I M A B C N : ℝ}
    (hg : 0 < g) (hr : 1 ≤ r) (hτ : 0 < τ) (hscale : τ * r ≤ R)
    (hSmall : clusterCrossNormBound m n d + |shift| ≤ g / 2)
    (hRate : clusterCrossNormBound m n d + |shift| ≤ I * r⁻¹) (hC : 0 ≤ C) :
    let H := FermionAmbientL2 n
    let Ω := clusterAssignmentCell ρ c σ
    let JD := fullProductDirichletEmbedding S Ω
    let Q := localizedHighDomain JD P
    let J := JD.comp Q.subtypeL
    let m₁ := nuclearFragment m ν false
    let m₂ := nuclearFragment m ν true
    let Y₁ := nuclearFragmentConfiguration m Y ν false
    let Y₂ := nuclearFragmentConfiguration m Y ν true
    let BD := fullDecoupledDirichletAtEnergyPair m₁ Y₁ m₂ Y₂ S Ω E
    let F := occupationAssignmentInteractingAtEnergyPair m Y hρ c q hFour σ hσ S hS (E + shift)
    ∀ (U₀ : H →L[ℂ] Q),
      (∀ v : Q, g * ‖J v‖ ^ 2 ≤ (BD v.val v.val).re) →
      (∀ f (v : Q), BD v.val (U₀ f).val = inner ℂ (J v) f) →
      ‖J.comp U₀‖ ≤ M →
      (∀ a, ‖T (w a)‖ ≤ N) →
      (∀ a, ‖b a‖ ≤ A * r⁻¹ ^ 4) →
      (∀ a, ‖x a - ((r⁻¹ ^ 3 : ℝ) : ℂ) • T (w a)‖ ≤ B * r⁻¹ ^ 4) →
      (∀ a, ‖inner ℂ (T (w a) - P (T (w a))) (JD (U₀ (T (w a))).val) - z a‖ ≤ C / R) →
      ∃ U : H →L[ℂ] Q,
        (∀ f (v : Q), F v.val (U f).val = inner ℂ (J v) f) ∧
        ∀ a, ‖inner ℂ (b a + x a) ((J.comp U) (b a + x a)) - (r⁻¹ ^ 6 : ℝ) • z a‖ ≤
          ((A + B + N) * (I / ((g / 2) * g)) * (A + B + N) +
            (A + B) * M * (A + B + N) + N * M * (A + B) + C / τ) * r⁻¹ ^ 7 := by
  let H := FermionAmbientL2 n
  let Ω := clusterAssignmentCell ρ c σ
  let G := fullProductDirichletFormDomain S Ω
  letI : CompleteSpace G := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  letI : InnerProductSpace ℂ G := Submodule.innerProductSpace G
  let JD := fullProductDirichletEmbedding S Ω
  let Q := localizedHighDomain JD P
  let J := JD.comp Q.subtypeL
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let Y₁ := nuclearFragmentConfiguration m Y ν false
  let Y₂ := nuclearFragmentConfiguration m Y ν true
  let BD := fullDecoupledDirichletAtEnergyPair m₁ Y₁ m₂ Y₂ S Ω E
  let F := occupationAssignmentInteractingAtEnergyPair m Y hρ c q hFour σ hσ S hS (E + shift)
  let κ := fullDecoupledComplementCoercivity m₁ m₂ n E g
  let δ := clusterCrossNormBound m n d + |shift|
  dsimp only
  intro U₀ hGap hSolve hM hN hb hx hPair
  have hκ : 0 < κ := fullDecoupledComplementCoercivity_pos m₁ m₂ n E hg
  have hδ : 0 ≤ δ := add_nonneg ((norm_nonneg _).trans
    (norm_ambientAssignmentCrossOperator_le m Y ν hd c q hsep hY)) (abs_nonneg _)
  have hHerm (u v : Q) : conj (F u.val v.val) = F v.val u.val :=
    closedShiftedElectronicPair_hermitian m Y (nuclearRepulsion m Y - 1 - (E + shift)) _ _
  have hGraph (v : Q) : κ * ‖v‖ ^ 2 ≤ (BD v.val v.val).re := by
    have hm := hGap v
    change g * ‖fullProductAmbientEmbedding S v.val.val‖ ^ 2 ≤
      (fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E v.val.val v.val.val).re at hm
    rw [← fullProductFormMass_eq_norm_sq_ambientEmbedding] at hm
    exact fullDecoupledAtEnergyPair_graph_coercive_of_massGap m₁ Y₁ m₂ Y₂ S E hg v.val.val hm
  have hDiff (u v : Q) : ‖F u.val v.val - BD u.val v.val‖ ≤ δ * ‖J u‖ * ‖J v‖ :=
    norm_occupationAssignmentInteracting_sub_decoupled_apply_le m Y ν hρ hd c q hsep hFour hY
      σ hσ S hS E shift u.val v.val
  exact exists_localizedHighPerturbedSchur_dipole_error JD P hP F BD T b x w z
    hg hκ hr hτ hscale hδ hSmall hRate hC U₀ hHerm hGap hGraph hSolve hDiff hM hN hb hx hPair

end Isomerization

