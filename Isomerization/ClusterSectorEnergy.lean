import Isomerization.ClusterSpinSlice
import Isomerization.ExteriorPotential
import Isomerization.LocalizationGap
import Isomerization.BallLocalization

open MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

variable {n : ℕ}

theorem sum_clusterInside (S : Finset (Fin n)) (f : Fin n → ℝ) :
    (∑ i : Fin S.card, f ((clusterInsideIndex S).symm i)) = ∑ i ∈ S, f i := by
  rw [← Finset.sum_coe_sort S f]
  exact Fintype.sum_equiv (clusterInsideIndex S).symm _ _ (fun _ => rfl)

theorem clusterInsideInsertion_coordinateDirection (S : Finset (Fin n))
    (i : Fin S.card) (j : Fin 3) :
    clusterInsideInsertion S (coordinateDirection i j) =
      coordinateDirection (((clusterInsideIndex S).symm i : S) : Fin n) j := by
  funext l
  by_cases hl : l ∈ S
  · rw [clusterInsideInsertion_apply_inside S _ ⟨l, hl⟩]
    by_cases he : (⟨l, hl⟩ : S) = (clusterInsideIndex S).symm i
    · have hi : clusterInsideIndex S ⟨l, hl⟩ = i := by rw [he, Equiv.apply_symm_apply]
      have he' : l = ↑((clusterInsideIndex S).symm i) := congrArg Subtype.val he
      rw [hi, he']
      simp [coordinateDirection]
    · have hl' : l ≠ (((clusterInsideIndex S).symm i : S) : Fin n) :=
        fun h => he (Subtype.ext h)
      have hi : clusterInsideIndex S ⟨l, hl⟩ ≠ i := fun h =>
        he ((clusterInsideIndex S).injective (h.trans (Equiv.apply_symm_apply _ _).symm))
      unfold coordinateDirection
      rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hl']
  · rw [clusterInsideInsertion_apply_outside S _ ⟨l, hl⟩]
    have hl' : l ≠ (((clusterInsideIndex S).symm i : S) : Fin n) :=
      fun h => hl (h.symm ▸ ((clusterInsideIndex S).symm i).property)
    unfold coordinateDirection
    rw [Pi.single_eq_of_ne hl']

theorem sliceClusterSpinor_directionalDerivative (S : Finset (Fin n)) (ψ : Spinor n)
    (hψ : ∀ s, Differentiable ℝ (ψ s)) (s : Spins S.card) (t : Spins (n - S.card))
    (x : Positions S.card) (y : Positions (n - S.card)) (i : Fin S.card) (j : Fin 3) :
    fderiv ℝ (sliceClusterSpinor S ψ t y s) x (coordinateDirection i j) =
      fderiv ℝ (ψ ((electronicClusterSpinSplit S).symm (s, t)))
        ((electronicClusterFinSplit S).symm (x, y))
        (coordinateDirection (((clusterInsideIndex S).symm i : S) : Fin n) j) := by
  let q (x : Positions S.card) := (electronicClusterFinSplit S).symm (x, y)
  have hq : HasFDerivAt q (clusterInsideInsertion S) x := by
    have h : q = fun z => clusterInsideInsertion S z + (electronicClusterFinSplit S).symm (0, y) :=
      funext fun z => electronicClusterFinSplit_symm_affine S z y
    rw [h]
    exact (clusterInsideInsertion S).hasFDerivAt.add_const _
  let sp := (electronicClusterSpinSplit S).symm (s, t)
  change fderiv ℝ ((ψ sp) ∘ q) x (coordinateDirection i j) = _
  rw [((hψ sp (q x)).hasFDerivAt.comp x hq).fderiv, ContinuousLinearMap.comp_apply,
    clusterInsideInsertion_coordinateDirection]

theorem clusterSpinIntegral (S : Finset (Fin n))
    (f : Spins n → Positions n → ℝ) (hf : ∀ s, Integrable (f s)) :
    (∑ s, ∫ x, f s x) = ∑ t : Spins (n - S.card), ∫ y : Positions (n - S.card),
      ∑ s : Spins S.card, ∫ x : Positions S.card,
        f ((electronicClusterSpinSplit S).symm (s, t)) ((electronicClusterFinSplit S).symm (x, y)) := by
  let e := electronicClusterSpinSplit S
  let p := electronicClusterFinSplit S
  let g (s : Spins S.card) (t : Spins (n - S.card)) (xy : Positions S.card × Positions (n - S.card)) :=
    f (e.symm (s, t)) (p.symm xy)
  have hg s t : Integrable (g s t) :=
    (integrable_electronicClusterFinSplit_iff S _).mpr (hf (e.symm (s, t)))
  calc
    _ = ∑ st : Spins S.card × Spins (n - S.card), ∫ x, f (e.symm st) x :=
      Fintype.sum_equiv e _ _ (fun s => by rw [e.symm_apply_apply])
    _ = ∑ t : Spins (n - S.card), ∑ s : Spins S.card, ∫ xy, g s t xy := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
      exact ((measurePreserving_electronicClusterFinSplit S).symm.integral_comp
        p.symm.measurableEmbedding (f (e.symm (s, t)))).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun t _ => ?_
      calc
        _ = ∑ s : Spins S.card, ∫ y, ∫ x, g s t (x, y) :=
          Finset.sum_congr rfl fun s _ => integral_prod_symm _ (hg s t)
        _ = _ := (integral_finset_sum _ fun s _ => (hg s t).integral_prod_right).symm

private theorem clusterSlice_density_le (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) (ψ : Spinor n) (hψ : ∀ s, Differentiable ℝ (ψ s))
    {B R : ℝ} (hBR : B < R) (hY : ∀ a, ‖Y.val a‖ ≤ B)
    (hsupp : ∀ s x, ψ s x ≠ 0 → ∀ i ∉ S, R ≤ ‖x i‖)
    (s : Spins S.card) (t : Spins (n - S.card)) (x : Positions S.card) (y : Positions (n - S.card)) :
    fragmentFormDensity m Y (sliceClusterSpinor S ψ t y) s x -
      ((Sᶜ.card : ℝ) * ((m.electrons : ℝ) * (R - B)⁻¹)) * ‖sliceClusterSpinor S ψ t y s x‖ ^ 2 ≤
        fragmentFormDensity m Y ψ ((electronicClusterSpinSplit S).symm (s, t))
          ((electronicClusterFinSplit S).symm (x, y)) := by
  let p := (electronicClusterFinSplit S).symm (x, y)
  let sp := (electronicClusterSpinSplit S).symm (s, t)
  let T (i : Fin n) := ∑ j : Fin 3, ‖fderiv ℝ (ψ sp) p (coordinateDirection i j)‖ ^ 2
  have hT : (∑ i, ∑ j, ‖fderiv ℝ (sliceClusterSpinor S ψ t y s) x (coordinateDirection i j)‖ ^ 2) ≤
      ∑ i, T i := by
    simp_rw [sliceClusterSpinor_directionalDerivative S ψ hψ s t x y]
    change (∑ i : Fin S.card, T (↑((clusterInsideIndex S).symm i) : Fin n)) ≤ ∑ i, T i
    rw [sum_clusterInside]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg _
  let u := sliceClusterSpinor S ψ t y
  let C : ℝ := (Sᶜ.card : ℝ) * ((m.electrons : ℝ) * (R - B)⁻¹)
  have hu : u s x = ψ sp p := rfl
  have hV : (nuclearRepulsion m Y + fragmentElectronicPotential m Y x - C) * ‖u s x‖ ^ 2 ≤
      (nuclearRepulsion m Y + fragmentElectronicPotential m Y p) * ‖ψ sp p‖ ^ 2 := by
    by_cases hz : u s x = 0
    · simp [hz, ← hu]
    have hy (i : Fin (n - S.card)) : R ≤ ‖y i‖ := by
      have hv := hsupp sp p (hu ▸ hz) ((clusterOutsideIndex S).symm i)
        ((clusterOutsideIndex S).symm i).property
      change R ≤ ‖(electronicClusterFinSplit S).symm (x, y) ((clusterOutsideIndex S).symm i)‖ at hv
      rwa [electronicClusterFinSplit_symm_outside, Equiv.apply_symm_apply] at hv
    have hp := fragmentElectronicPotential_ge_cluster_split m Y S x y hBR hY hy
    rw [hu]
    exact mul_le_mul_of_nonneg_right (by dsimp only [p, C]; linarith only [hp]) (sq_nonneg _)
  change (∑ i, ∑ j, ‖fderiv ℝ (u s) x (coordinateDirection i j)‖ ^ 2) +
      (nuclearRepulsion m Y + fragmentElectronicPotential m Y x) * ‖u s x‖ ^ 2 - C * ‖u s x‖ ^ 2 ≤
    (∑ i, T i) + (nuclearRepulsion m Y + fragmentElectronicPotential m Y p) * ‖ψ sp p‖ ^ 2
  rw [add_sub_assoc, ← sub_mul]
  exact add_le_add hT hV

/-- Lower bound for a sector whose exterior electrons are beyond the nuclear ball.
The kinetic energy outside the selected cluster is discarded. -/
theorem fragmentSectorEnergy_ge (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (hanti : ∀ t y, antisymmetric (sliceClusterSpinor S ψ t y))
    {B R : ℝ} (hBR : B < R) (hY : ∀ a, ‖Y.val a‖ ≤ B)
    (hsupp : ∀ s x, ψ s x ≠ 0 → ∀ i ∉ S, R ≤ ‖x i‖) :
    (fragmentGroundEnergy m Y S.card - (Sᶜ.card : ℝ) * ((m.electrons : ℝ) * (R - B)⁻¹)) * mass ψ ≤
      unnormalizedFragmentEnergyForm m Y n ψ := by
  let e := electronicClusterSpinSplit S
  let p := electronicClusterFinSplit S
  let E₀ := fragmentGroundEnergy m Y S.card
  let C := (Sᶜ.card : ℝ) * ((m.electrons : ℝ) * (R - B)⁻¹)
  let f := fragmentFormDensity m Y ψ
  let w (s : Spins n) (x : Positions n) := ‖ψ s x‖ ^ 2
  let F (s : Spins S.card) (t : Spins (n - S.card)) (xy : Positions S.card × Positions (n - S.card)) :=
    f (e.symm (s, t)) (p.symm xy)
  let W (s : Spins S.card) (t : Spins (n - S.card)) (xy : Positions S.card × Positions (n - S.card)) :=
    w (e.symm (s, t)) (p.symm xy)
  have hf := fragmentFormDensity_integrable m Y ψ hψ
  have hw (s : Spins n) : Integrable (w s) :=
    continuous_compact_mass_integrable (hψ s).1.continuous (hψ s).2
  have hF s t : Integrable (F s t) :=
    (integrable_electronicClusterFinSplit_iff S _).mpr (hf (e.symm (s, t)))
  have hW s t : Integrable (W s t) :=
    (integrable_electronicClusterFinSplit_iff S _).mpr (hw (e.symm (s, t)))
  have hmass : mass ψ = ∑ t, ∫ y, ∑ s, ∫ x, W s t (x, y) := clusterSpinIntegral S w hw
  have hform : unnormalizedFragmentEnergyForm m Y n ψ = ∑ t, ∫ y, ∑ s, ∫ x, F s t (x, y) :=
    (unnormalizedFragmentEnergyForm_eq_integral_density m Y ψ hψ).trans (clusterSpinIntegral S f hf)
  rw [hmass, hform, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  rw [← integral_const_mul]
  refine integral_mono_ae ((integrable_finset_sum _ fun s _ => (hW s t).integral_prod_right).const_mul _)
    (integrable_finset_sum _ fun s _ => (hF s t).integral_prod_right) ?_
  filter_upwards [ae_all_iff.mpr (fun s => (hF s t).prod_left_ae)] with y hy
  let u : FermionFormCore S.card := ⟨sliceClusterSpinor S ψ t y, hanti t y,
    sliceClusterSpinor_smooth S hψ t y⟩
  have hWu (s : Spins S.card) : Integrable (fun x => ‖u.val s x‖ ^ 2) :=
    continuous_compact_mass_integrable (u.property.2 s).1.continuous (u.property.2 s).2
  change (E₀ - C) * mass u.val ≤ _
  calc
    _ ≤ unnormalizedFragmentEnergyForm m Y S.card u.val - C * mass u.val := by
      rw [sub_mul]
      exact sub_le_sub_right (rawFragmentEnergy_ge_ground_mul_mass m Y u) _
    _ = ∑ s, ∫ x, fragmentFormDensity m Y u.val s x - C * ‖u.val s x‖ ^ 2 := by
      rw [unnormalizedFragmentEnergyForm_eq_integral_density m Y u.val u.property.2, mass,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [integral_sub (fragmentFormDensity_integrable m Y u.val u.property.2 s)
        ((hWu s).const_mul C), integral_const_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro s _
      exact integral_mono ((fragmentFormDensity_integrable m Y u.val u.property.2 s).sub
        ((hWu s).const_mul C)) (hy s) (fun x =>
          clusterSlice_density_le m Y S ψ (fun s => (hψ s).1.differentiable (by simp))
            hBR hY hsupp s t x y)

/-- Each sector of the ball IMS partition is bounded below by the inside
occupation energy minus the exterior nuclear attraction bound. -/
theorem fragmentBallSectorEnergy_ge (m : Molecule) (Y : Configuration m)
    {B R : ℝ} (hR : 0 < R) (hBR : B < R) (hY : ∀ a, ‖Y.val a‖ ≤ B)
    (ψ : FermionFormCore n) (label : Fin n → Bool) :
    let S := Finset.univ.filter (fun i => label i = false)
    let v := localizeSpinor (electronProductPartition (ballPartition R 0) label) ψ.val
    (fragmentGroundEnergy m Y S.card - (n : ℝ) * ((m.electrons : ℝ) * (R - B)⁻¹)) * mass v ≤
      unnormalizedFragmentEnergyForm m Y n v := by
  let S := Finset.univ.filter (fun i => label i = false)
  let v := localizeSpinor (electronProductPartition (ballPartition R 0) label) ψ.val
  change (fragmentGroundEnergy m Y S.card - (n : ℝ) * ((m.electrons : ℝ) * (R - B)⁻¹)) * mass v ≤
    unnormalizedFragmentEnergyForm m Y n v
  have hv := localizeSpinor_smooth
    (electronProductPartition_smooth _ (ballPartition_smooth R 0) label) ψ.property.2
  have hlabels (i j : Fin n) (hi : i ∈ S) (hj : j ∈ S) : label i = label j :=
    (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
  have hanti (t : Spins (n - S.card)) (y : Positions (n - S.card)) :
      antisymmetric (sliceClusterSpinor S v t y) :=
    (sliceClusterSpinor_localized_mem_core S (ballPartition R 0) (ballPartition_smooth R 0)
      label hlabels ψ t y).1
  have hsupp (s : Spins n) (x : Positions n) (hx : v s x ≠ 0) (i : Fin n) (hi : i ∉ S) :
      R ≤ ‖x i‖ := by
    have hl : label i = true := by
      cases he : label i with
      | false => exact (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)).elim
      | true => rfl
    have hd := (ballProductLocalization_support hR 0 label ψ.val s x hx i).2 hl
    simpa only [dist_zero_right] using hd.le
  have hcard : (Sᶜ.card : ℝ) ≤ n := by
    exact_mod_cast (show Sᶜ.card ≤ n from by simpa using Finset.card_le_univ Sᶜ)
  have hcost := mul_le_mul_of_nonneg_right hcard
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) m.electrons) (inv_nonneg.mpr (sub_nonneg.mpr hBR.le)))
  have hmass : 0 ≤ mass v := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hcost _) hmass).trans
    (fragmentSectorEnergy_ge m Y S v hv hanti hBR hY hsupp)

end Isomerization
