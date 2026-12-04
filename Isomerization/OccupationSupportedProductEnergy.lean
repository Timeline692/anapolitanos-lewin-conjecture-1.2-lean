import Isomerization.OccupationProductEnergy
import Isomerization.OccupationSupportedProduct

open MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace Isomerization

variable {n : ℕ}

private theorem sesquilinear_diag_smul_re {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (B : H →L⋆[ℂ] H →L[ℂ] ℂ) (z : ℂ) (u : H) :
    (B (z • u) (z • u)).re = ‖z‖ ^ 2 * (B u u).re := by
  simp only [ContinuousLinearMap.map_smulₛₗ, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  change (z * (conj z * B u u)).re = _
  rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul]

private theorem unnormalizedFragmentEnergyForm_core_smul (m : Molecule) (Y : Configuration m)
    (z : ℂ) (ψ : FermionFormCore n) :
    unnormalizedFragmentEnergyForm m Y n (z • ψ).val = ‖z‖ ^ 2 * unnormalizedFragmentEnergyForm m Y n ψ.val := by
  rw [← closedFragmentEnergyForm_core m Y (z • ψ), ← closedFragmentEnergyForm_core m Y ψ, map_smul]
  exact sesquilinear_diag_smul_re _ z (formCoreToClosure n ψ)

/-- Freezing either factor of a smooth product yields the exact energy of
the other factor times the frozen factor's pointwise squared norm. -/
theorem decoupledTwoFragmentEnergy_clusterProduct (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (ψ : FermionFormCore S.card) (φ : FermionFormCore (n - S.card)) :
    decoupledTwoFragmentEnergy m₁ Y₁ m₂ Y₂ S (clusterProduct S ψ.val φ.val) =
      unnormalizedFragmentEnergyForm m₁ Y₁ S.card ψ.val * mass φ.val +
        mass ψ.val * unnormalizedFragmentEnergyForm m₂ Y₂ (n - S.card) φ.val := by
  let v := clusterProduct S ψ.val φ.val
  have hv := clusterProduct_smooth_compact S ψ.property.2 φ.property.2
  have hL (t : Spins (n - S.card)) (y : Positions (n - S.card)) :
      sliceClusterSpinor S v t y = (φ.val t y • ψ).val := by
    funext s x
    change v ((electronicClusterSpinSplit S).symm (s, t)) ((electronicClusterFinSplit S).symm (x, y)) =
      φ.val t y * ψ.val s x
    dsimp only [v]
    rw [clusterProduct_split_apply, mul_comm]
  have hR (s : Spins S.card) (x : Positions S.card) :
      rightSliceClusterSpinor S v s x = (ψ.val s x • φ).val := by
    funext t y
    exact clusterProduct_split_apply S ψ.val φ.val s t x y
  change decoupledTwoFragmentEnergy m₁ Y₁ m₂ Y₂ S v = _
  rw [decoupledTwoFragmentEnergy, restrictedFragmentEnergy_eq_integral_slices m₁ Y₁ S v hv,
    restrictedFragmentEnergy_eq_integral_rightSlices m₂ Y₂ S v hv]
  simp only [hL, hR, unnormalizedFragmentEnergyForm_core_smul, integral_mul_const, ← Finset.sum_mul]
  change mass φ.val * unnormalizedFragmentEnergyForm m₁ Y₁ S.card ψ.val +
      mass ψ.val * unnormalizedFragmentEnergyForm m₂ Y₂ (n - S.card) φ.val = _
  rw [mul_comm (mass φ.val)]

set_option maxHeartbeats 1500000 in
/-- The decoupled diagonal on the normalized representative of a smooth
fragment product is the mass-weighted sum of the isolated forms. -/
theorem closedOccupationDecoupledPair_diag_of_supportedCoreProduct
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q)
    (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (ψ : FermionFormCore S.card) (φ : FermionFormCore (n - S.card))
    (hψ : ∀ s x, ψ.val s x ≠ 0 → ∀ i, x i ∈ ball (c false) R)
    (hφ : ∀ s x, φ.val s x ≠ 0 → ∀ i, x i ∈ ball (c true) R)
    {u : sobolevGraphClosure n} (hu : u ∈ closedDirichletFormDomain (clusterOccupationSector R c q))
    (hRep : occupationRepresentativeProductMap R c q σ S u =
      l2ProductTensor (fermionFormJointL2 S.card (formCoreToClosure S.card ψ))
        (fermionFormJointL2 (n - S.card) (formCoreToClosure (n - S.card) φ))) :
    (closedOccupationDecoupledPair m Y ν hd c q hsep hY (nuclearRepulsion m Y - 1) u u).re =
      closedFragmentEnergyForm (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false)
        S.card (formCoreToClosure S.card ψ) * closedMass (formCoreToClosure (n - S.card) φ) +
      closedMass (formCoreToClosure S.card ψ) *
        closedFragmentEnergyForm (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true)
          (n - S.card) (formCoreToClosure (n - S.card) φ) := by
  obtain ⟨z, hz, hzComponent, hzRep, _⟩ :=
    exists_supportedOccupationProduct_core_witness hR hFour q σ hσ S hS ψ φ hψ hφ
  let N : ℝ := occupationAssignmentCellCount q
  let b : ℂ := (↑(Real.sqrt N) : ℂ)⁻¹
  have hN : 0 < N := Nat.cast_pos.mpr (occupationAssignmentCellCount_pos q σ hσ)
  have hzMem : formCoreToClosure n z ∈ closedDirichletFormDomain (clusterOccupationSector R c q) :=
    Submodule.le_topologicalClosure _ ⟨z, hz, rfl⟩
  have heq : u = b • formCoreToClosure n z :=
    occupationRepresentativeProductMap_injOn hR hFour q σ hσ S hu
      ((closedDirichletFormDomain _).smul_mem b hzMem) (hRep.trans hzRep.symm)
  have hScale : ‖b‖ ^ 2 = N⁻¹ := by
    dsimp only [b]
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hN.le]
  have hRaw := closedOccupationDecoupledPair_core_diag_eq_assignmentEnergy
    m Y ν hR hd c q hsep hFour hY σ hσ z hz
  rw [← hS, hzComponent, decoupledTwoFragmentEnergy_clusterProduct] at hRaw
  rw [heq, sesquilinear_diag_smul_re, hScale, hRaw, ← mul_assoc,
    show (occupationAssignmentCellCount q : ℝ) = N from rfl, inv_mul_cancel₀ hN.ne', one_mul,
    closedFragmentEnergyForm_core, closedFragmentEnergyForm_core, closedMass_core, closedMass_core]

private def supportedCoreToClosed {k : ℕ} (A : Set (Positions k)) :
    fermionCoreSupportedIn A → closedDirichletFormDomain A :=
  fun ψ => ⟨formCoreToClosure k ψ.val, Submodule.le_topologicalClosure _ ⟨ψ.val, ψ.property, rfl⟩⟩

private theorem supportedCoreToClosed_denseRange {k : ℕ} (A : Set (Positions k)) :
    DenseRange (supportedCoreToClosed A) := by
  intro u
  rw [closure_subtype, ← Set.range_comp]
  have he : Set.range (Subtype.val ∘ supportedCoreToClosed A) =
      formCoreToClosure k '' {ψ : FermionFormCore k | ∀ s x, ψ.val s x ≠ 0 → x ∈ A} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨ψ, rfl⟩
      exact ⟨ψ.val, ψ.property, rfl⟩
    · rintro _ ⟨ψ, hψ, rfl⟩
      exact ⟨⟨ψ, hψ⟩, rfl⟩
  rw [he, ← closedDirichletFormDomain_carrier]
  exact u.property

set_option maxHeartbeats 1600000 in
/-- The unique occupation lift of elementary tensors is jointly bilinear and
bounded in the graph norms on the two Dirichlet domains. -/
theorem exists_supportedOccupationProductBilinear {R : ℝ} (hR : 0 < R) (c : Bool → Spatial)
    (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (q : ElectronAllocation Bool n)
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q)
    (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false) :
    let A := closedDirichletFormDomain (ball (fun _ : Fin S.card => c false) R)
    let B := closedDirichletFormDomain (ball (fun _ : Fin (n - S.card) => c true) R)
    let D := closedDirichletFormDomain (clusterOccupationSector R c q)
    ∃ P : A →L[ℂ] B →L[ℂ] D, ∀ v w, occupationRepresentativeProductMap R c q σ S (P v w).val =
      l2ProductTensor (fermionFormJointL2 S.card v.val) (fermionFormJointL2 (n - S.card) w.val) := by
  let A := closedDirichletFormDomain (ball (fun _ : Fin S.card => c false) R)
  let B := closedDirichletFormDomain (ball (fun _ : Fin (n - S.card) => c true) R)
  let D := closedDirichletFormDomain (clusterOccupationSector R c q)
  let J := (occupationRepresentativeProductMap R c q σ S).comp (Submodule.subtypeL D)
  let L := (fermionFormJointL2 S.card).comp (Submodule.subtypeL A)
  let M := (fermionFormJointL2 (n - S.card)).comp (Submodule.subtypeL B)
  have hJ : Function.Injective J := fun u v h =>
    Subtype.ext (occupationRepresentativeProductMap_injOn hR hFour q σ hσ S u.property v.property h)
  have hex (v : A) (w : B) : ∃ u : D,
      J u = l2ProductTensor (L v) (M w) ∧ ‖u‖ ≤ ‖v‖ * ‖w‖ := by
    obtain ⟨u, hu, hrep, hnorm⟩ := exists_supportedOccupationProduct hR hFour q σ hσ S hS
      v.val w.val v.property w.property
    exact ⟨⟨u, hu⟩, hrep, hnorm⟩
  choose P hP hBound using hex
  let b : A →ₗ[ℂ] B →ₗ[ℂ] D :=
    { toFun := fun v =>
        { toFun := P v
          map_add' := fun w w' => by
            apply hJ
            simp only [hP, map_add]
            exact map_add (l2ProductTensorLeft (L v)) (M w) (M w')
          map_smul' := fun a w => by
            apply hJ
            simp only [hP, map_smul, RingHom.id_apply]
            exact map_smul (l2ProductTensorLeft (L v)) a (M w) }
      map_add' := fun v v' => by
        apply LinearMap.ext
        intro w
        change P (v + v') w = P v w + P v' w
        apply hJ
        simp only [hP, map_add]
        exact map_add (l2ProductTensorRight (M w)) (L v) (L v')
      map_smul' := fun a v => by
        apply LinearMap.ext
        intro w
        change P (a • v) w = a • P v w
        apply hJ
        simp only [hP, map_smul]
        exact map_smul (l2ProductTensorRight (M w)) a (L v) }
  refine ⟨b.mkContinuous₂ 1 (fun v w => by simpa only [one_mul] using hBound v w), ?_⟩
  exact hP

set_option maxHeartbeats 2300000 in
/-- The exact decoupled diagonal extends to the product of arbitrary
graph-domain fragment states supported in the fragment balls. -/
theorem closedOccupationDecoupledPair_diag_of_supportedProduct
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q)
    (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (v : sobolevGraphClosure S.card) (w : sobolevGraphClosure (n - S.card))
    (hv : v ∈ closedDirichletFormDomain (ball (fun _ : Fin S.card => c false) R))
    (hw : w ∈ closedDirichletFormDomain (ball (fun _ : Fin (n - S.card) => c true) R))
    {u : sobolevGraphClosure n} (hu : u ∈ closedDirichletFormDomain (clusterOccupationSector R c q))
    (hRep : occupationRepresentativeProductMap R c q σ S u =
      l2ProductTensor (fermionFormJointL2 S.card v) (fermionFormJointL2 (n - S.card) w)) :
    (closedOccupationDecoupledPair m Y ν hd c q hsep hY (nuclearRepulsion m Y - 1) u u).re =
      closedFragmentEnergyForm (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false)
        S.card v * closedMass w +
      closedMass v * closedFragmentEnergyForm (nuclearFragment m ν true)
        (nuclearFragmentConfiguration m Y ν true) (n - S.card) w := by
  let A := ball (fun _ : Fin S.card => c false) R
  let B := ball (fun _ : Fin (n - S.card) => c true) R
  let D := closedDirichletFormDomain (clusterOccupationSector R c q)
  let a : closedDirichletFormDomain A := ⟨v, hv⟩
  let b : closedDirichletFormDomain B := ⟨w, hw⟩
  obtain ⟨P, hP⟩ := exists_supportedOccupationProductBilinear hR c hFour q σ hσ S hS
  let F := closedOccupationDecoupledPair m Y ν hd c q hsep hY (nuclearRepulsion m Y - 1)
  let J := Submodule.subtypeL D
  let E₁ := closedFragmentEnergyForm (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false) S.card
  let E₂ := closedFragmentEnergyForm (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true) (n - S.card)
  have hF : Continuous (fun z : sobolevGraphClosure n => (F z z).re) :=
    Complex.continuous_re.comp (F.continuous.clm_apply continuous_id)
  have hE₁ : Continuous E₁ := continuous_closedFragmentEnergyForm _ _ _
  have hE₂ : Continuous E₂ := continuous_closedFragmentEnergyForm _ _ _
  have hdiag (v' : closedDirichletFormDomain A) (w' : closedDirichletFormDomain B) :
      (F (J (P v' w')) (J (P v' w'))).re =
        E₁ v'.val * closedMass w'.val + closedMass v'.val * E₂ w'.val := by
    refine (supportedCoreToClosed_denseRange A).induction_on v' ?_ ?_
    · exact isClosed_eq (hF.comp (J.continuous.comp (P.flip w').continuous))
        (((hE₁.comp continuous_subtype_val).mul continuous_const).add
          (((continuous_closedMass _).comp continuous_subtype_val).mul continuous_const))
    · intro ψ
      refine (supportedCoreToClosed_denseRange B).induction_on w' ?_ ?_
      · exact isClosed_eq (hF.comp (J.continuous.comp (P (supportedCoreToClosed A ψ)).continuous))
          ((continuous_const.mul ((continuous_closedMass _).comp continuous_subtype_val)).add
            (continuous_const.mul (hE₂.comp continuous_subtype_val)))
      · intro φ
        exact closedOccupationDecoupledPair_diag_of_supportedCoreProduct m Y ν hR hd c q hsep hFour hY
          σ hσ S hS ψ.val φ.val
          (fun s x hx => (dist_pi_lt_iff hR).mp (ψ.property s x hx))
          (fun s x hx => (dist_pi_lt_iff hR).mp (φ.property s x hx))
          (P (supportedCoreToClosed A ψ) (supportedCoreToClosed B φ)).property
          (hP (supportedCoreToClosed A ψ) (supportedCoreToClosed B φ))
  have huEq : u = (P a b).val :=
    occupationRepresentativeProductMap_injOn hR hFour q σ hσ S hu (P a b).property (hRep.trans (hP a b).symm)
  rw [huEq]
  exact hdiag a b

end Isomerization
