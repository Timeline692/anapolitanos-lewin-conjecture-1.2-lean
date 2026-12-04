import Isomerization.FragmentTranslationDirichletSectorSupport
import Isomerization.FragmentTranslationOccupationKinetic
import Isomerization.DissociationUpper
import Isomerization.CoulombCutoff
import Isomerization.ClosedFragmentTranslationCoulombAffineLine

open Filter MeasureTheory Metric Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι]

private theorem norm_fragmentShift_apply_le_sum (h : ι → Spatial) (a : ι) :
    ‖h a‖ ≤ ∑ b, ‖h b‖ :=
  Finset.single_le_sum (f := fun b => ‖h b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)

set_option maxHeartbeats 1500000 in
/-- For two particle coordinates in rigid cores, the Coulomb kernel has an
inverse-square-radius modulus in the fragment displacements. Within one
core the pair separation itself is unchanged. -/
theorem abs_fragmentTranslationInvDistance_sub_le_shift_in_rigid_cores
    {r : ℝ} (hr : 0 < r) (c y y' : ι → Spatial)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (hy : (∑ a, ‖y a‖) ≤ r / 8) (hy' : (∑ a, ‖y' a‖) ≤ r / 8)
    (a b : ι) (z w : Spatial) (hz : dist z (c a) ≤ r / 8) (hw : dist w (c b) ≤ r / 8) :
    |fragmentTranslationInvDistance r c y z w - fragmentTranslationInvDistance r c y' z w| ≤
      8 * (∑ j, ‖y j - y' j‖) / r ^ 2 := by
  let L := ∑ j, ‖y j - y' j‖
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => norm_nonneg _
  simp only [fragmentTranslationInvDistance,
    fragmentTranslationMap_eq_on_core r hr c y hSep a z hz,
    fragmentTranslationMap_eq_on_core r hr c y hSep b w hw,
    fragmentTranslationMap_eq_on_core r hr c y' hSep a z hz,
    fragmentTranslationMap_eq_on_core r hr c y' hSep b w hw]
  by_cases hab : a = b
  · have hEq (v : Spatial) : z + v - (w + v) = z - w := by abel
    change |invDistance (z + y a) (w + y b) - invDistance (z + y' a) (w + y' b)| ≤ 8 * L / r ^ 2
    rw [hab]
    simp only [invDistance, dist_eq_norm, hEq, sub_self, abs_zero]
    positivity
  have hCore (h : ι → Spatial) (hh : (∑ j, ‖h j‖) ≤ r / 8) :
      r / 2 ≤ dist (z + h a) (w + h b) := by
    have hRad (p : Spatial) (j : ι) (hp : dist p (c j) ≤ r / 8) :
        p + h j ∈ closedBall (c j) (r / 4) := by
      apply mem_closedBall.mpr
      have hTri := dist_triangle (p + h j) p (c j)
      rw [dist_eq_norm (p + h j) p, add_sub_cancel_left] at hTri
      linarith only [hTri, hp, (norm_fragmentShift_apply_le_sum h j).trans hh]
    exact distance_between_closedBalls (by linarith only [hSep a b hab]) (hRad z a hz) (hRad w b hw)
  let X := z + y a - (w + y b)
  let X' := z + y' a - (w + y' b)
  have hX : r / 2 ≤ ‖X‖ := by simpa only [X, dist_eq_norm] using hCore y hy
  have hX' : r / 2 ≤ ‖X'‖ := by simpa only [X', dist_eq_norm] using hCore y' hy'
  have hDist : dist X X' ≤ 2 * L := by
    have hVec : X - X' = (y a - y' a) - (y b - y' b) := by dsimp only [X, X']; abel
    rw [dist_eq_norm, hVec, two_mul]
    exact (norm_sub_le _ _).trans
      (add_le_add (norm_fragmentShift_apply_le_sum (y - y') a) (norm_fragmentShift_apply_le_sum (y - y') b))
  have hK := abs_cappedCoulomb_sub_le (r := r / 2) (by positivity) (0 : Spatial) X X'
  simp only [cappedCoulomb, dist_zero_left, max_eq_right hX, max_eq_right hX'] at hK
  change |invDistance (z + y a) (w + y b) - invDistance (z + y' a) (w + y' b)| ≤ 8 * L / r ^ 2
  simp only [invDistance, dist_eq_norm]
  change |‖X‖⁻¹ - ‖X'‖⁻¹| ≤ 8 * L / r ^ 2
  calc
    _ ≤ dist X X' / (r / 2) ^ 2 := hK
    _ ≤ (2 * L) / (r / 2) ^ 2 := div_le_div_of_nonneg_right hDist (by positivity)
    _ = _ := by
      field_simp [hr.ne']
      ring

/-- Sum of the absolute physical charge weights after the pairwise
inverse-square modulus is included. -/
def dirichletOccupationCoulombLipschitzConstant (m : Molecule) : ℝ :=
  8 * ∑ i : Fin m.nuclei ⊕ Fin m.electrons, ∑ j : Fin m.nuclei ⊕ Fin m.electrons,
    |moleculeCoulombPairCharge m m.electrons i j|

theorem dirichletOccupationCoulombLipschitzConstant_nonneg (m : Molecule) :
    0 ≤ dirichletOccupationCoulombLipschitzConstant m := by
  unfold dirichletOccupationCoulombLipschitzConstant
  positivity

set_option maxHeartbeats 2400000 in
/-- The full signed Coulomb potential has the same inverse-square modulus
on the entire closed occupation sector. -/
theorem abs_fragmentTranslationCoulombPotential_sub_le_shift_of_mem_closedOccupationSector
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι) {r s : ℝ} (hr : 0 < r) (hs : s ≤ r / 8)
    (c y y' : ι → Spatial) (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (hCoreNuc : ∀ j, dist (Y.val j) (c (ν j)) ≤ r / 8)
    (hy : (∑ a, ‖y a‖) ≤ r / 8) (hy' : (∑ a, ‖y' a‖) ≤ r / 8)
    (q : ElectronAllocation ι m.electrons) {x : Positions m.electrons} (hx : x ∈ clusterOccupationClosedSector s c q) :
    |fragmentTranslationCoulombPotential m Y r c y x - fragmentTranslationCoulombPotential m Y r c y' x| ≤
      dirichletOccupationCoulombLipschitzConstant m * (∑ a, ‖y a - y' a‖) / r ^ 2 := by
  obtain ⟨σ, _, hxσ⟩ := (mem_clusterOccupationClosedSector s c q x).mp hx
  let label (i : Fin m.nuclei ⊕ Fin m.electrons) := i.elim ν σ
  let p (i : Fin m.nuclei ⊕ Fin m.electrons) := moleculeCoulombPosition m Y i x
  let a (i j : Fin m.nuclei ⊕ Fin m.electrons) := moleculeCoulombPairCharge m m.electrons i j
  let F (h : ι → Spatial) (i j : Fin m.nuclei ⊕ Fin m.electrons) := fragmentTranslationInvDistance r c h (p i) (p j)
  let L := ∑ j, ‖y j - y' j‖
  have hP (i : Fin m.nuclei ⊕ Fin m.electrons) : dist (p i) (c (label i)) ≤ r / 8 := by
    cases i with
    | inl i => exact hCoreNuc i
    | inr i => exact (hxσ i).trans hs
  have hPair (i j : Fin m.nuclei ⊕ Fin m.electrons) : |F y i j - F y' i j| ≤ 8 * L / r ^ 2 :=
    abs_fragmentTranslationInvDistance_sub_le_shift_in_rigid_cores hr c y y' hSep hy hy'
      (label i) (label j) (p i) (p j) (hP i) (hP j)
  rw [fragmentTranslationCoulombPotential_eq_labelled_sum, fragmentTranslationCoulombPotential_eq_labelled_sum]
  change |(∑ i, ∑ j, a i j * F y i j) - ∑ i, ∑ j, a i j * F y' i j| ≤ _
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ i, |∑ j, a i j * (F y i j - F y' i j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |a i j * (F y i j - F y' i j)| := Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |a i j| * (8 * L / r ^ 2) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hPair i j) (abs_nonneg _)
    _ = _ := by
      simp only [← Finset.sum_mul, dirichletOccupationCoulombLipschitzConstant, a, L]
      ring

set_option maxHeartbeats 3200000 in
/-- The difference of two actual frozen energies on the fixed Dirichlet
sector is bounded by the physical mass times the Coulomb modulus. -/
theorem exists_abs_closedFragmentTranslationEnergyExpectation_sub_le_mass_of_mem_occupationSector :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ s < r / 8, ∀ (c y y' : ι → Spatial),
      (∑ a, ‖y a‖) ≤ r / (2 * C) → (∑ a, ‖y' a‖) ≤ r / (2 * C) →
      (∀ a b, a ≠ b → r ≤ dist (c a) (c b)) →
      ∀ (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι),
      (∀ j, dist (Y.val j) (c (ν j)) ≤ r / 8) → ∀ (q : ElectronAllocation ι m.electrons),
      ∀ u ∈ closedDirichletFormDomain (clusterOccupationSector s c q),
      |closedFragmentTranslationEnergyExpectation m Y r c y u -
        closedFragmentTranslationEnergyExpectation m Y r c y' u| ≤
        (dirichletOccupationCoulombLipschitzConstant m * (∑ a, ‖y a - y' a‖) / r ^ 2) * closedMass u := by
  obtain ⟨C₀, hC₀, hPair⟩ := exists_closedCoulomb_pair_affineLine_integral_derivatives (A := ι)
  let C := C₀ + 4
  refine ⟨C, by dsimp only [C]; positivity,
    fun r hr s hs c y y' hy hy' hSep m Y ν hCore q u hu => ?_⟩
  let S := clusterOccupationClosedSector s c q
  let W (p : Spins m.electrons) (x : Positions m.electrons) := ‖u.val (p, none) x‖ ^ 2
  let P (z : ι → Spatial) := fragmentTranslationCoulombPotential m Y r c z
  let B := dirichletOccupationCoulombLipschitzConstant m * (∑ a, ‖y a - y' a‖) / r ^ 2
  have hWE (p : Spins m.electrons) : Integrable (W p) := spinorL2_integrable_norm_sq (u.val (p, none))
  have hB : 0 ≤ B := by
    have hK := dirichletOccupationCoulombLipschitzConstant_nonneg m
    dsimp only [B]
    positivity
  have hEighth (z : ι → Spatial) (hz : (∑ a, ‖z a‖) ≤ r / (2 * C)) : (∑ a, ‖z a‖) ≤ r / 8 :=
    hz.trans (div_le_div_of_nonneg_left hr.le (by norm_num) (by dsimp only [C]; linarith only [hC₀]))
  have hPairInt (z : ι → Spatial) (hz : (∑ a, ‖z a‖) ≤ r / (2 * C))
      (p : Spins m.electrons) (i j : Fin m.nuclei ⊕ Fin m.electrons) :
      Integrable (fun x => fragmentTranslationInvDistance r c z (moleculeCoulombPosition m Y i x)
        (moleculeCoulombPosition m Y j x) * W p x) := by
    have hSmall : (∑ a, ‖z a‖) < r / (2 * C₀) :=
      hz.trans_lt (div_lt_div_of_pos_left hr (by positivity) (by dsimp only [C]; linarith))
    have ht : (0 : ℝ) ∈ fragmentTranslationAffineLineDomain r C₀ z (0 : ι → Spatial) := by
      simpa only [fragmentTranslationAffineLineDomain, mem_setOf_eq, zero_smul, add_zero] using hSmall
    simpa only [zero_smul, add_zero] using (hPair r hr c z 0 m Y u p i j 0 ht).1
  have hInt (z : ι → Spatial) (hz : (∑ a, ‖z a‖) ≤ r / (2 * C)) (p : Spins m.electrons) :
      Integrable (fun x => P z x * W p x) := by
    simp only [P, fragmentTranslationCoulombPotential_eq_labelled_sum, Finset.sum_mul, mul_assoc]
    exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
      (hPairInt z hz p i j).const_mul _
  have hOff (p : Spins m.electrons) : ∀ᵐ x : Positions m.electrons ∂volume, x ∉ S → u.val (p, none) x = 0 :=
    (ae_restrict_iff' (clusterOccupationClosedSector_isClosed s c q).measurableSet.compl).mp
      (closedDirichletFormDomain_massEntry_ae_zero_of_subset (clusterOccupationClosedSector_isClosed s c q).measurableSet
        (clusterOccupationSector_subset_closedSector s c q) hu p)
  have hAE (p : Spins m.electrons) :
      ∀ᵐ x : Positions m.electrons ∂volume, |(P y x - P y' x) * W p x| ≤ B * W p x := by
    filter_upwards [hOff p] with x hx
    by_cases hIn : x ∈ S
    · have h := abs_fragmentTranslationCoulombPotential_sub_le_shift_of_mem_closedOccupationSector
        m Y ν hr hs.le c y y' hSep hCore (hEighth y hy) (hEighth y' hy') q hIn
      rw [abs_mul, abs_of_nonneg (show 0 ≤ W p x from sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
    · have hW : W p x = 0 := by simp only [W, hx hIn, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      simp only [hW, mul_zero, abs_zero, le_refl]
  have hIntDiff (p : Spins m.electrons) : Integrable (fun x => (P y x - P y' x) * W p x) := by
    simpa only [sub_mul] using (hInt y hy p).sub (hInt y' hy' p)
  have hK := closedFragmentTranslationKineticExpectation_eq_of_mem_occupationSector r hr c y y' hSep hs q hu
  unfold closedFragmentTranslationEnergyExpectation
  rw [hK, add_sub_add_left_eq_sub]
  have hDiff : closedFragmentTranslationCoulombExpectation m Y r c y u -
      closedFragmentTranslationCoulombExpectation m Y r c y' u =
      ∑ p : Spins m.electrons, ∫ x, (P y x - P y' x) * W p x := by
    change (∑ p : Spins m.electrons, ∫ x, P y x * W p x) - (∑ p : Spins m.electrons, ∫ x, P y' x * W p x) = _
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [← integral_sub (hInt y hy p) (hInt y' hy' p)]; simp only [sub_mul]
  rw [hDiff]
  change |∑ p : Spins m.electrons, ∫ x, (P y x - P y' x) * W p x| ≤ B * closedMass u
  calc
    _ ≤ ∑ p : Spins m.electrons, |∫ x, (P y x - P y' x) * W p x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p : Spins m.electrons, ∫ x, B * W p x := by
      refine Finset.sum_le_sum fun p _ => abs_integral_le_integral_abs.trans ?_
      exact integral_mono_ae (hIntDiff p).abs ((hWE p).const_mul B) (hAE p)
    _ = B * closedMass u := by
      simp only [integral_const_mul, ← Finset.mul_sum]
      rw [closedMass_eq_integral]

private theorem abs_csInf_image_sub_le_of_pointwise {X : Type*} {T : Set X} (hT : T.Nonempty)
    {f g : X → ℝ} (hf : BddBelow (f '' T)) (hg : BddBelow (g '' T)) {D : ℝ}
    (h : ∀ x ∈ T, |f x - g x| ≤ D) : |sInf (f '' T) - sInf (g '' T)| ≤ D := by
  apply abs_le.mpr
  have hfg : sInf (f '' T) - D ≤ sInf (g '' T) := by
    apply le_csInf (hT.image g)
    rintro _ ⟨x, hx, rfl⟩
    linarith only [csInf_le hf (mem_image_of_mem f hx), (abs_le.mp (h x hx)).2]
  have hgf : sInf (g '' T) - D ≤ sInf (f '' T) := by
    apply le_csInf (hT.image f)
    rintro _ ⟨x, hx, rfl⟩
    linarith only [csInf_le hg (mem_image_of_mem g hx), (abs_le.mp (h x hx)).1]
  exact ⟨by linarith only [hgf], by linarith only [hfg]⟩

set_option maxHeartbeats 3000000 in
/-- Dirichlet energy of a fixed occupation is Lipschitz under small rigid
shifts. The inequality compares the two given physical nuclear
configurations and their correspondingly re-centred sectors. -/
theorem exists_closedDirichletOccupation_groundEnergy_lipschitz :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ s < r / 8, ∀ (c y y' : ι → Spatial),
      (∑ a, ‖y a‖) ≤ r / (2 * C) → (∑ a, ‖y' a‖) ≤ r / (2 * C) →
      (∀ a b, a ≠ b → r ≤ dist (c a) (c b)) →
      ∀ (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι),
      (∀ j, dist (Y.val j) (c (ν j)) ≤ r / 8) → ∀ (q : ElectronAllocation ι m.electrons),
      (dirichletTrialEnergies m Y (clusterOccupationSector s c q)).Nonempty →
      ∀ (Z Z' : Configuration m), (∀ j, Z.val j = Y.val j + y (ν j)) →
      (∀ j, Z'.val j = Y.val j + y' (ν j)) →
      |closedDirichletGroundEnergy m Z (clusterOccupationSector s (c + y) q) -
        closedDirichletGroundEnergy m Z' (clusterOccupationSector s (c + y') q)| ≤
        dirichletOccupationCoulombLipschitzConstant m * (∑ a, ‖y a - y' a‖) / r ^ 2 := by
  obtain ⟨C₁, hC₁, hCont⟩ := exists_abs_closedFragmentTranslationEnergyExpectation_sub_le_mass_of_mem_occupationSector (ι := ι)
  obtain ⟨C₂, hC₂, hTransport⟩ := exists_fragmentTranslation_closedDirichletOccupation_trialEnergies (ι := ι)
  let C := max C₁ C₂
  refine ⟨C, hC₁.trans_le (le_max_left _ _),
    fun r hr s hs c y y' hy hy' hSep m Y ν hCore q hNe Z Z' hZ hZ' => ?_⟩
  have hSmall (z : ι → Spatial) (hz : (∑ a, ‖z a‖) ≤ r / (2 * C))
      (D : ℝ) (hD : 0 < D) (hle : D ≤ C) : (∑ a, ‖z a‖) ≤ r / (2 * D) :=
    hz.trans (div_le_div_of_nonneg_left hr.le (by positivity)
      (mul_le_mul_of_nonneg_left hle (by norm_num)))
  let T := {u : sobolevGraphClosure m.electrons |
    u ∈ closedDirichletFormDomain (clusterOccupationSector s c q) ∧ closedMass u = 1}
  let E (z : ι → Spatial) := closedFragmentTranslationEnergyExpectation m Y r c z
  have hT : T.Nonempty := by
    obtain ⟨_, u, hu, _⟩ := hNe
    exact ⟨u, hu⟩
  have hTransportEq (z : ι → Spatial) (hz : (∑ a, ‖z a‖) ≤ r / (2 * C))
      (W : Configuration m) (hW : ∀ j, W.val j = Y.val j + z (ν j)) :
      dirichletTrialEnergies m W (clusterOccupationSector s (c + z) q) = E z '' T := by
    obtain ⟨W₀, hW₀, hEq, _⟩ := hTransport r hr s hs.le c z (hSmall z hz C₂ hC₂ (le_max_right _ _))
      hSep m Y ν hCore q
    have hWW : W₀ = W := Subtype.ext (funext fun j => (hW₀ j).trans (hW j).symm)
    rw [hWW] at hEq
    exact hEq
  have hLower (W : Configuration m) (z : ι → Spatial) :
      BddBelow (dirichletTrialEnergies m W (clusterOccupationSector s (c + z) q)) :=
    ⟨fragmentGroundEnergy m W m.electrons, fun _ hE => fragmentGroundEnergy_le_of_mem_dirichletTrialEnergies m W hE⟩
  have hEq := hTransportEq y hy Z hZ
  have hEq' := hTransportEq y' hy' Z' hZ'
  have hBb : BddBelow (E y '' T) := hEq ▸ hLower Z y
  have hBb' : BddBelow (E y' '' T) := hEq' ▸ hLower Z' y'
  unfold closedDirichletGroundEnergy
  rw [hEq, hEq']
  refine abs_csInf_image_sub_le_of_pointwise hT hBb hBb' fun u hu => ?_
  have hU : u ∈ closedDirichletFormDomain (clusterOccupationSector s c q) ∧ closedMass u = 1 := hu
  have hBound := hCont r hr s hs c y y' (hSmall y hy C₁ hC₁ (le_max_left _ _))
    (hSmall y' hy' C₁ hC₁ (le_max_left _ _)) hSep m Y ν hCore q u hU.1
  simpa only [E, hU.2, mul_one] using hBound

end Isomerization
