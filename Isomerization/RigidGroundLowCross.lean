import Isomerization.AssignmentGroundLowCross
import Isomerization.AssignmentBodyMultipoleRotation
import Isomerization.AssignmentSourceRotation

open MeasureTheory Filter
open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace Isomerization

variable {n a : ℕ}

private theorem norm_rotatePositions (A : Spatial ≃ₗᵢ[ℝ] Spatial) (p : Positions a) :
    ‖rotatePositions a A p‖ = ‖p‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    rw [rotatePositions_apply, A.norm_map]
    exact norm_le_pi_norm p i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa only [rotatePositions_apply, A.norm_map] using norm_le_pi_norm (rotatePositions a A p) i

set_option maxHeartbeats 2000000 in
/-- The split exponential moment is unchanged when the ground products are
transported by independent rigid motions. -/
theorem assignmentSplitExponentialMomentLE_rotate_iff {ι : Type*} [Fintype ι]
    (σ : Fin n → Bool) (c : Bool → Spatial) (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (τ H : ℝ) :
    let S := electronicRegionIndices (some ∘ σ) false
    ∀ (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
      (z : ι → ℂ),
      AssignmentSplitExponentialMomentLE S c τ H
        (assignmentGroundProductSum σ c Finset.univ z
          (fun i => rotateClosedForm S.card A (u i))
          (fun i => rotateClosedForm (n - S.card) B (v i))) ↔
      AssignmentSplitExponentialMomentLE S (fun _ => 0) τ H
        (assignmentGroundProductSum σ (fun _ => 0) Finset.univ z u v) := by
  dsimp only
  intro u v z
  let S := electronicRegionIndices (some ∘ σ) false
  let X := Positions S.card × Positions (n - S.card)
  let E := electronicClusterFinSplit S
  let d : X := (fun _ => c false, fun _ => c true)
  let D : X ≃ᵐ X := MeasurableEquiv.addRight d
  let R := bodyFrameRotatePositions S.card (n - S.card) A B
  let T := R.trans D
  have hD : MeasurePreserving D volume volume := by
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_add_right volume d.1).prod (measurePreserving_add_right volume d.2)
  have hT : MeasurePreserving T volume volume :=
    hD.comp (measurePreserving_bodyFrameRotatePositions S.card (n - S.card) A B)
  let u' (i : ι) := rotateClosedForm S.card A (u i)
  let v' (i : ι) := rotateClosedForm (n - S.card) B (v i)
  let U := assignmentGroundProductSum σ c Finset.univ z u' v'
  let U₀ := assignmentGroundProductSum σ (fun _ => 0) Finset.univ z u v
  let F (s : Spins n) (p : X) := Real.exp (2 * τ * max ‖p.1 - d.1‖ ‖p.2 - d.2‖) * ‖U s (E.symm p)‖ ^ 2
  let G (s : Spins n) (p : X) := Real.exp (2 * τ * max ‖p.1‖ ‖p.2‖) * ‖U₀ s (E.symm p)‖ ^ 2
  have hsub (p : X) : ((T p).1 - d.1, (T p).2 - d.2) = R p := by
    change ((R p).1 + d.1 - d.1, (R p).2 + d.2 - d.2) = R p
    simp
  have hae (s : Spins n) : (F s) ∘ T =ᵐ[volume] G s := by
    have h := hT.quasiMeasurePreserving.ae
      (assignmentGroundProductSum_split_bodyFrame_ae σ c u' v' z s)
    have h₀ := assignmentGroundProductSum_split_bodyFrame_ae σ (fun _ => 0) u v z s
    filter_upwards [h, h₀, bodyFrameProductSumValue_rotate_ae S A B u v z s] with p hp hp₀ hrot
    change U s (E.symm (T p)) = bodyFrameProductSumValue S u' v' z s
      ((T p).1 - d.1, (T p).2 - d.2) at hp
    rw [hsub p] at hp
    change U₀ s (E.symm p) = bodyFrameProductSumValue S u v z s (p.1 - 0, p.2 - 0) at hp₀
    rw [sub_zero, sub_zero] at hp₀
    have h₁ : ‖(T p).1 - d.1‖ = ‖p.1‖ :=
      (congrArg (fun q : X => ‖q.1‖) (hsub p)).trans (norm_rotatePositions A p.1)
    have h₂ : ‖(T p).2 - d.2‖ = ‖p.2‖ :=
      (congrArg (fun q : X => ‖q.2‖) (hsub p)).trans (norm_rotatePositions B p.2)
    change Real.exp (2 * τ * max ‖(T p).1 - d.1‖ ‖(T p).2 - d.2‖) *
      ‖U s (E.symm (T p))‖ ^ 2 = G s p
    dsimp only [G]
    rw [h₁, h₂, hp, hrot, hp₀]
  have hi (s : Spins n) : Integrable (F s) ↔ Integrable (G s) :=
    (hT.integrable_comp_emb T.measurableEmbedding (g := F s)).symm.trans (integrable_congr (hae s))
  have hI (s : Spins n) : (∫ p, F s p) = ∫ p, G s p :=
    (hT.integral_comp T.measurableEmbedding (F s)).symm.trans (integral_congr_ae (hae s))
  unfold AssignmentSplitExponentialMomentLE
  change ((∀ s, Integrable (F s)) ∧ (∑ s, ∫ p, F s p) ≤ H) ↔ _
  simp only [hi, hI]
  change ((∀ s, Integrable (G s)) ∧ (∑ s, ∫ p, G s p) ≤ H) ↔
    ((∀ s : Spins n, Integrable (fun p : X =>
        Real.exp (2 * τ * max ‖p.1 - 0‖ ‖p.2 - 0‖) * ‖U₀ s (E.symm p)‖ ^ 2)) ∧
      (∑ s : Spins n, ∫ p : X, Real.exp (2 * τ * max ‖p.1 - 0‖ ‖p.2 - 0‖) * ‖U₀ s (E.symm p)‖ ^ 2) ≤ H)
  simp only [sub_zero, G]


set_option maxHeartbeats 2000000 in
/-- An exponential moment gives the physical sixth-moment bound used in the
localized Coulomb matrix estimate. -/
theorem AssignmentSplitExponentialMomentLE.sixthMoment (σ : Fin n → Bool)
    (c : Bool → Spatial) (hn : 0 < n) (U : FermionAmbientL2 n) (B : ℝ)
    {τ H : ℝ} (hτ : 0 < τ)
    (hExp : AssignmentSplitExponentialMomentLE (electronicRegionIndices (some ∘ σ) false) c τ H U) :
    (∀ s, Integrable (fun x => farthestClusterDistance c x hn ^ 6 * ‖U s x‖ ^ 2)) ∧
    assignmentPhysicalSixthMoment hn c B U ≤ (B ^ 6 + (Nat.factorial 6 : ℝ) / τ ^ 6) * H := by
  let S := electronicRegionIndices (some ∘ σ) false
  let E := electronicClusterFinSplit S
  let X := Positions S.card × Positions (n - S.card)
  let ρ (p : X) := max ‖p.1 - fun _ => c false‖ ‖p.2 - fun _ => c true‖
  let f (s : Spins n) (x : Positions n) :=
    Real.exp (2 * τ * ρ (E x)) * ‖U s x‖ ^ 2
  let g (s : Spins n) (x : Positions n) :=
    farthestClusterDistance c x hn ^ 6 * ‖U s x‖ ^ 2
  let K := (Nat.factorial 6 : ℝ) / τ ^ 6
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hρ (p : X) : 0 ≤ ρ p := (norm_nonneg _).trans (le_max_left _ _)
  have hDist (x : Positions n) : farthestClusterDistance c x hn ≤ 2 * ρ (E x) := by
    have h := farthestClusterDistance_le_centeredSplit σ c hn x
    change farthestClusterDistance c x hn ≤
      ‖(E (x - fun i => c (σ i))).1‖ + ‖(E (x - fun i => c (σ i))).2‖ at h
    rw [electronicClusterFinSplit_sub_assignment_centers] at h
    have hLeft : ‖(E x).1 - fun _ => c false‖ ≤ ρ (E x) := le_max_left _ _
    have hRight : ‖(E x).2 - fun _ => c true‖ ≤ ρ (E x) := le_max_right _ _
    change farthestClusterDistance c x hn ≤ ‖(E x).1 - fun _ => c false‖ +
      ‖(E x).2 - fun _ => c true‖ at h
    exact h.trans ((add_le_add hLeft hRight).trans_eq (two_mul _).symm)
  have hdom (s : Spins n) (x : Positions n) : g s x ≤ K * f s x := by
    have ht : 0 ≤ 2 * τ * ρ (E x) := mul_nonneg (by positivity) (hρ _)
    have h := Real.pow_div_factorial_le_exp (2 * τ * ρ (E x)) ht 6
    have h' : (2 * ρ (E x)) ^ 6 ≤ K * Real.exp (2 * τ * ρ (E x)) := by
      calc
        _ = K * ((2 * τ * ρ (E x)) ^ 6 / (Nat.factorial 6 : ℝ)) := by
          dsimp [K]
          have hfac : (Nat.factorial 6 : ℝ) ≠ 0 := by positivity
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h hK
    exact (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (farthestClusterDistance_nonneg c x hn) (hDist x) 6).trans h')
      (sq_nonneg _)).trans_eq (by unfold f; ring)
  have hfi (s : Spins n) : Integrable (f s) := by
    have hsplit : Integrable (fun p : X => Real.exp (2 * τ * ρ p) * ‖U s (E.symm p)‖ ^ 2) := hExp.1 s
    have hi := (measurePreserving_electronicClusterFinSplit S).integrable_comp_of_integrable hsplit
    refine hi.congr (ae_of_all _ fun x => ?_)
    change Real.exp (2 * τ * ρ (E x)) * ‖U s (E.symm (E x))‖ ^ 2 = f s x
    rw [MeasurableEquiv.symm_apply_apply]
  have hf (s : Spins n) : (∫ x, f s x) =
      ∫ p, Real.exp (2 * τ * ρ p) * ‖U s (E.symm p)‖ ^ 2 := by
    exact ((measurePreserving_electronicClusterFinSplit S).symm.integral_comp
      E.symm.measurableEmbedding (f s)).symm.trans (integral_congr_ae (ae_of_all _ fun p => by
        change Real.exp (2 * τ * ρ (E (E.symm p))) * ‖U s (E.symm p)‖ ^ 2 = _
        rw [MeasurableEquiv.apply_symm_apply]))
  have hsum : (∑ s, ∫ x, f s x) ≤ H := by
    simpa only [hf] using hExp.2
  have hgi (s : Spins n) : Integrable (g s) := by
    refine ((hfi s).const_mul K).mono' ?_ (ae_of_all _ fun x => ?_)
    · exact ((measurable_assignmentFarthest c hn).aestronglyMeasurable.pow 6).mul
        ((Lp.aestronglyMeasurable (U s)).norm.pow 2)
    · rw [Real.norm_of_nonneg (mul_nonneg
        (pow_nonneg (farthestClusterDistance_nonneg c x hn) 6) (sq_nonneg ‖U s x‖))]
      exact hdom s x
  have hG : (∑ s, ∫ x, g s x) ≤ K * H := by
    refine (Finset.sum_le_sum (g := fun s : Spins n => K * ∫ x, f s x)
      (fun s _ => ?_)).trans ?_
    · change (∫ x, g s x) ≤ K * ∫ x, f s x
      rw [← integral_const_mul]
      exact integral_mono_ae (hgi s) ((hfi s).const_mul K) (ae_of_all _ (hdom s))
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum hK
  have hnorm : ‖U‖ ^ 2 ≤ H := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine (Finset.sum_le_sum (g := fun s => ∫ x, f s x) (fun s _ => ?_)).trans hsum
    rw [spinorL2_norm_sq_eq_integral]
    refine integral_mono_ae ?_ (hfi s) (ae_of_all _ fun x => ?_)
    · exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (U s))).mp (Lp.memLp (U s))
    · have h := Real.one_le_exp (mul_nonneg (by positivity : 0 ≤ 2 * τ) (hρ (E x)))
      exact le_mul_of_one_le_left (sq_nonneg _) h
  refine ⟨hgi, ?_⟩
  unfold assignmentPhysicalSixthMoment
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hnorm (by positivity)) hG


/-- A physical cutoff Taylor error bound for a single oriented pair of shapes. -/
def AssignmentPhysicalCrossTaylorErrorLE {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true))
    (σ : Fin n → Bool) (M : ℝ) :
    let S := electronicRegionIndices (some ∘ σ) false
    (ι → sobolevGraphClosure S.card) → (ι → sobolevGraphClosure (n - S.card)) → Prop :=
  fun u v =>
    let m₁ := nuclearFragment m ν false
    let m₂ := nuclearFragment m ν true
    let S := electronicRegionIndices (some ∘ σ) false
    ∀ (Y : Configuration m) (c : Bool → Spatial) (e : Spatial) {r : ℝ}
      (hr : 10 * sourceScale m ν Z₁ Z₂ ≤ r) (he : ‖e‖ = 1) (hc : c true - c false = r • e)
      (hY₁ : nuclearFragmentConfiguration m Y ν false = translate m₁ (c false) Z₁)
      (hY₂ : nuclearFragmentConfiguration m Y ν true = translate m₂ (c true) Z₂)
      (z z' : PiLp 2 (fun _ : ι => ℂ)), ‖z‖ ≤ 1 → ‖z'‖ ≤ 1 →
      let E := electronicClusterFinSplit S
      let X := Positions S.card × Positions (n - S.card)
      let T := ambientScaledProductBallCutoff (fun i => if i ∈ S then c false else c true) (4 * r / 5)
      let V := ambientAssignmentCrossOperator m Y ν (half_pos_of_sourceScale_le m ν Z₁ Z₂ hr) c
        (clusterAssignmentAllocation σ) (pairwise_separation_of_sourceScale_le m ν Z₁ Z₂ c e hr he hc)
        (fun j => (dist_le_sourceScale m Y ν Z₁ Z₂ c hY₁ hY₂ j).trans
          (sourceScale_le_tenth m ν Z₁ Z₂ hr))
      let P (p : X) := clusterCrossKernelSum m Y ν (c false) (c true) (coulombFarFieldTaylor r e) p.1 p.2
      let U := assignmentGroundProductSum σ c Finset.univ (fun i => z i) u v
      let U' := assignmentGroundProductSum σ c Finset.univ (fun i => z' i) u v
      ‖inner ℂ (T U) (V (T U')) -
        ∑ s : Spins n, ∫ p, (P p : ℂ) * conj (U s (E.symm p)) * U' s (E.symm p)‖ ≤ M / r ^ 7

set_option maxHeartbeats 3500000 in
private theorem physicalCrossTaylorErrorLE_of_splitMoments {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (ZA : Configuration (nuclearFragment m ν false))
    (ZB : Configuration (nuclearFragment m ν true))
    (σ : Fin n → Bool) (hn : 0 < n) (b τ H : ℝ)
    (hscale : sourceScale m ν ZA ZB = b) (hτ : 0 < τ) (hH : 0 ≤ H)
    (u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card)
    (v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card))
    (hExp : ∀ (c : Bool → Spatial) (z : PiLp 2 (fun _ : ι => ℂ)), ‖z‖ ≤ 1 →
      AssignmentSplitExponentialMomentLE (electronicRegionIndices (some ∘ σ) false) c τ H
        (assignmentGroundProductSum σ c Finset.univ (fun i => z i) u v)) :
    let S := electronicRegionIndices (some ∘ σ) false
    let N := Real.sqrt ((b ^ 6 + (Nat.factorial 6 : ℝ) / τ ^ 6) * H)
    AssignmentPhysicalCrossTaylorErrorLE m ν ZA ZB σ
      (assignmentCrossTaylorErrorConst m ν S.card (n - S.card) b N τ H) u v := by
  dsimp only [AssignmentPhysicalCrossTaylorErrorLE]
  intro Y c e r hr he hc hY₁ hY₂ z z' hz hz'
  let S := electronicRegionIndices (some ∘ σ) false
  let U (q : PiLp 2 (fun _ : ι => ℂ)) := assignmentGroundProductSum σ c Finset.univ (fun i => q i) u v
  have hBr : 10 * b ≤ r := (congrArg (fun x : ℝ => 10 * x) hscale.symm).le.trans hr
  have hb : 0 ≤ b := hscale ▸ (sourceScale_pos m ν ZA ZB).le
  have hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ b := fun j =>
    (dist_le_sourceScale m Y ν ZA ZB c hY₁ hY₂ j).trans hscale.le
  have hSix (q : PiLp 2 (fun _ : ι => ℂ)) (hq : ‖q‖ ≤ 1) :=
    AssignmentSplitExponentialMomentLE.sixthMoment σ c hn (U q) b hτ (hExp c q hq)
  have hr₁ : 1 ≤ r := by linarith only [half_le_sourceScale m ν ZA ZB, hr]
  have hR : 0 < 4 * r / 5 := by linarith only [hr₁]
  have hRadius : (4 * r / 5) / 8 ≤ r / 10 := by linarith
  rw [ambientAssignmentCrossOperator_scaledCutoff_inner_eq m Y ν c _ σ rfl
    (half_pos_of_sourceScale_le m ν ZA ZB hr) hR hRadius]
  exact (assignment_cutoff_cross_sub_uncutTaylor_le_of_moments m ν S hn Y c e
    hb hτ hH hr₁ hBr he hc hY (U z) (U z')
    (hSix z hz).1 (hSix z' hz').1 (Real.sqrt_le_sqrt (hSix z hz).2)
    (Real.sqrt_le_sqrt (hSix z' hz').2) (hExp c z hz) (hExp c z' hz')).2.2

set_option maxHeartbeats 3800000 in
/-- The exact physical cross operator admits an inverse-seventh-order Taylor
error with one constant for all independent orientations of the two fragments. -/
theorem exists_assignmentGroundProductSum_physical_cross_sub_uncutTaylor_le_rigid_uniform
    {ι : Type*} [Fintype ι] (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true))
    (σ : Fin n → Bool) (hn : 0 < n) :
    let S := electronicRegionIndices (some ∘ σ) false
    let m₁ := nuclearFragment m ν false
    let m₂ := nuclearFragment m ν true
    ∀ (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card)),
      0 < S.card → 0 < n - S.card →
      S.card ≤ m₁.electrons → n - S.card ≤ m₂.electrons →
      (∀ i, IsClosedFragmentGroundMinimizer m₁ Z₁ _ (u i)) →
      (∀ i, IsClosedFragmentGroundMinimizer m₂ Z₂ _ (v i)) →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ (A B : Spatial ≃ₗᵢ[ℝ] Spatial),
        AssignmentPhysicalCrossTaylorErrorLE m ν (rotateConfiguration m₁ A Z₁)
          (rotateConfiguration m₂ B Z₂) σ M (fun i => rotateClosedForm S.card A (u i))
          (fun i => rotateClosedForm (n - S.card) B (v i)) := by
  dsimp only
  intro u v h₁ h₂ hn₁ hn₂ hu hv
  let S := electronicRegionIndices (some ∘ σ) false
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let b := sourceScale m ν Z₁ Z₂
  obtain ⟨τ, H, hτ, hH, hExp⟩ :=
    exists_assignmentGroundProductSum_splitExponentialMoment m₁ Z₁ m₂ Z₂ σ S rfl
      u v h₁ h₂ hn₁ hn₂ hu hv
  let L := (b ^ 6 + (Nat.factorial 6 : ℝ) / τ ^ 6) * H
  let N := Real.sqrt L
  let M := assignmentCrossTaylorErrorConst m ν S.card (n - S.card) b N τ H
  refine ⟨M, assignmentCrossTaylorErrorConst_nonneg _ _ _ _ _ _ _ _ hτ hH, ?_⟩
  intro A B
  refine physicalCrossTaylorErrorLE_of_splitMoments m ν (rotateConfiguration m₁ A Z₁)
    (rotateConfiguration m₂ B Z₂) σ hn b τ H (sourceScale_rotate m ν Z₁ Z₂ A B) hτ hH _ _ ?_
  intro c z hz
  exact (assignmentSplitExponentialMomentLE_rotate_iff σ c A B τ H u v (fun i => z i)).mpr
    (hExp (fun _ => 0) z hz)

end Isomerization
