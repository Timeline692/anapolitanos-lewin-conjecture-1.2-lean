import Isomerization.VariationalEigenstate

open Set Filter ContinuousLinearMap
open scoped Topology

noncomputable section

namespace Isomerization

private def shiftedVariationalBottom (m : Molecule) (Y : Configuration m) (n : ℕ) : ℝ :=
  fragmentGroundEnergy m Y n - nuclearEnergyShift m Y n

private def fragmentExcessPair (m : Molecule) (Y : Configuration m) (n : ℕ) :
    sobolevGraphClosure n →SL[starRingEnd ℂ] sobolevGraphClosure n →L[ℂ] ℂ :=
  closedShiftedElectronicPair m Y n (coulombFormShift m n) -
    (shiftedVariationalBottom m Y n : ℂ) • closedMassPair n

private def fragmentExcess (m : Molecule) (Y : Configuration m) (n : ℕ) (u : sobolevGraphClosure n) : ℝ :=
  (fragmentExcessPair m Y n u u).re

private theorem fragmentExcess_eq (m : Molecule) (Y : Configuration m) (n : ℕ) (u : sobolevGraphClosure n) :
    fragmentExcess m Y n u =
      (closedShiftedElectronicPair m Y n (coulombFormShift m n) u u).re -
        shiftedVariationalBottom m Y n * closedMass u := by
  simp only [fragmentExcess, fragmentExcessPair, closedMass, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

private theorem fragmentExcess_of_normalized (m : Molecule) (Y : Configuration m) (n : ℕ)
    {u : sobolevGraphClosure n} (hu : closedMass u = 1) :
    fragmentExcess m Y n u = closedFragmentTrialEnergy m Y n (coulombFormShift m n) u -
      fragmentGroundEnergy m Y n := by
  rw [fragmentExcess_eq, hu, mul_one]
  unfold closedFragmentTrialEnergy shiftedVariationalBottom nuclearEnergyShift
  ring

private theorem norm_one_of_mass_one {n : ℕ} {u : sobolevGraphClosure n} (hu : closedMass u = 1) :
    ‖formEmbedding n u‖ = 1 := by
  rw [closedMass_eq_norm_sq_formEmbedding] at hu
  simpa [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hu

private theorem sesq_diagonal_real_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (B : V →SL[starRingEnd ℂ] V →L[ℂ] ℂ) (r : ℝ) (u : V) :
    (B ((r : ℂ) • u) ((r : ℂ) • u)).re = r ^ 2 * (B u u).re := by
  have hleft (v : V) : B ((r : ℂ) • u) v = (r : ℂ) * B u v := by
    rw [ContinuousLinearMap.map_smulₛₗ, ContinuousLinearMap.smul_apply]
    change (starRingEnd ℂ) (r : ℂ) * B u v = _
    rw [show (starRingEnd ℂ) (r : ℂ) = (r : ℂ) from Complex.conj_ofReal r]
  rw [hleft, map_smul]
  simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem fragmentExcess_nonneg (m : Molecule) (Y : Configuration m) (n : ℕ)
    (u : sobolevGraphClosure n) : 0 ≤ fragmentExcess m Y n u := by
  by_cases hz : ‖formEmbedding n u‖ = 0
  · have hu : u = 0 := formEmbedding_injective n ((norm_eq_zero.mp hz).trans (map_zero _).symm)
    simp [fragmentExcess, hu]
  · let r := ‖formEmbedding n u‖⁻¹
    have hr : 0 < r := inv_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
    let v := (r : ℂ) • u
    have hv : closedMass v = 1 := by
      rw [closedMass_eq_norm_sq_formEmbedding]
      change ‖formEmbedding n ((r : ℂ) • u)‖ ^ 2 = 1
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.le]
      rw [show r = ‖formEmbedding n u‖⁻¹ from rfl, inv_mul_cancel₀ hz, one_pow]
    have hnonneg : 0 ≤ fragmentExcess m Y n v := by
      rw [fragmentExcess_of_normalized m Y n hv]
      exact sub_nonneg.mpr (closedFragmentTrialEnergy_ge_ground_of_norm_one m Y n
        (coulombFormShift m n) v (norm_one_of_mass_one hv))
    change 0 ≤ (fragmentExcessPair m Y n ((r : ℂ) • u) ((r : ℂ) • u)).re at hnonneg
    rw [sesq_diagonal_real_smul] at hnonneg
    exact nonneg_of_mul_nonneg_right hnonneg (sq_pos_of_pos hr)

private theorem sesq_diagonal_parallelogram {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (B : V →SL[starRingEnd ℂ] V →L[ℂ] ℂ) (x y : V) :
    (B (x + y) (x + y)).re + (B (x - y) (x - y)).re = 2 * ((B x x).re + (B y y).re) := by
  simp only [map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    Complex.add_re, Complex.sub_re]
  ring

private theorem fragmentExcess_sub_le (m : Molecule) (Y : Configuration m) (n : ℕ)
    (u v : sobolevGraphClosure n) :
    fragmentExcess m Y n (u - v) ≤ 2 * (fragmentExcess m Y n u + fragmentExcess m Y n v) := by
  have h := sesq_diagonal_parallelogram (fragmentExcessPair m Y n) u v
  change fragmentExcess m Y n (u + v) + fragmentExcess m Y n (u - v) =
    2 * (fragmentExcess m Y n u + fragmentExcess m Y n v) at h
  linarith only [h, fragmentExcess_nonneg m Y n (u + v)]

private theorem graph_distance_sq_le (m : Molecule) (Y : Configuration m) (n : ℕ)
    (u v : sobolevGraphClosure n) :
    dist u v ^ 2 ≤ 4 * (fragmentExcess m Y n u + fragmentExcess m Y n v) +
      (2 * shiftedVariationalBottom m Y n) * dist (formEmbedding n u) (formEmbedding n v) ^ 2 := by
  have h := ((closedShiftedElectronicPair_bounds m n).choose_spec.2 Y (u - v)).1
  change ‖u - v‖ ^ 2 / 2 ≤ (closedShiftedElectronicPair m Y n (coulombFormShift m n) (u - v) (u - v)).re at h
  have hEx := fragmentExcess_eq m Y n (u - v)
  rw [closedMass_eq_norm_sq_formEmbedding, (formEmbedding n).map_sub] at hEx
  simp only [dist_eq_norm]
  linarith only [h, hEx, fragmentExcess_sub_le m Y n u v]

/-- A normalized minimizing sequence that is Cauchy in physical L² is also
Cauchy in the closed form graph norm. -/
theorem closedFragment_minimizingSeq_graph_cauchy (m : Molecule) (Y : Configuration m) (n : ℕ)
    (u : ℕ → sobolevGraphClosure n) (hm : ∀ k, closedMass (u k) = 1)
    (hEnergy : Tendsto (fun k => closedFragmentTrialEnergy m Y n (coulombFormShift m n) (u k))
      atTop (𝓝 (fragmentGroundEnergy m Y n)))
    (hL2 : CauchySeq (fun k => formEmbedding n (u k))) : CauchySeq u := by
  have hEx : Tendsto (fun k => fragmentExcess m Y n (u k)) atTop (𝓝 0) := by
    simp_rw [fragmentExcess_of_normalized m Y n (hm _)]
    simpa only [sub_self] using hEnergy.sub (tendsto_const_nhds (x := fragmentGroundEnergy m Y n))
  have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := tendsto_atTop.2
    (fun k => eventually_atTop.2 ⟨(k, k), fun p hp => hp.1⟩)
  have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := tendsto_atTop.2
    (fun k => eventually_atTop.2 ⟨(k, k), fun p hp => hp.2⟩)
  have hPhys := cauchySeq_iff_tendsto_dist_atTop_0.mp hL2
  have hRight : Tendsto (fun p : ℕ × ℕ =>
      4 * (fragmentExcess m Y n (u p.1) + fragmentExcess m Y n (u p.2)) +
        (2 * shiftedVariationalBottom m Y n) * dist (formEmbedding n (u p.1)) (formEmbedding n (u p.2)) ^ 2)
      atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (((hEx.comp hfst).add (hEx.comp hsnd)).const_mul 4).add
        ((hPhys.pow 2).const_mul (2 * shiftedVariationalBottom m Y n))
  have hSq : Tendsto (fun p : ℕ × ℕ => dist (u p.1) (u p.2) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) (fun p => graph_distance_sq_le m Y n (u p.1) (u p.2)) hRight
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  have hSqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
  have he : (Real.sqrt ∘ fun p : ℕ × ℕ => dist (u p.1) (u p.2) ^ 2) =
      fun p => dist (u p.1) (u p.2) := funext (fun _ => Real.sqrt_sq dist_nonneg)
  rw [he, Real.sqrt_zero] at hSqrt
  exact hSqrt

/-- Strong physical compactness of one normalized minimizing sequence
attains the variational bottom on the completed form domain. -/
theorem exists_closedFragment_minimizer_of_cauchySeq (m : Molecule) (Y : Configuration m) (n : ℕ)
    (u : ℕ → sobolevGraphClosure n) (hm : ∀ k, closedMass (u k) = 1)
    (hEnergy : Tendsto (fun k => closedFragmentTrialEnergy m Y n (coulombFormShift m n) (u k))
      atTop (𝓝 (fragmentGroundEnergy m Y n)))
    (hL2 : CauchySeq (fun k => formEmbedding n (u k))) :
    ∃ v : sobolevGraphClosure n, Tendsto u atTop (𝓝 v) ∧ ‖formEmbedding n v‖ = 1 ∧
      closedFragmentTrialEnergy m Y n (coulombFormShift m n) v = fragmentGroundEnergy m Y n := by
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (closedFragment_minimizingSeq_graph_cauchy m Y n u hm hEnergy hL2)
  have hMassLim : Tendsto (fun k => closedMass (u k)) atTop (𝓝 (closedMass v)) :=
    (continuous_closedMass n).continuousAt.tendsto.comp hv
  have hMass : closedMass v = 1 := by
    apply tendsto_nhds_unique hMassLim
    simpa only [hm] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  have hlim : Tendsto (fun k => closedFragmentTrialEnergy m Y n (coulombFormShift m n) (u k)) atTop
      (𝓝 (closedFragmentTrialEnergy m Y n (coulombFormShift m n) v)) :=
    (continuous_closedFragmentTrialEnergy m Y n (coulombFormShift m n)).continuousAt.tendsto.comp hv
  exact ⟨v, hv, norm_one_of_mass_one hMass, tendsto_nhds_unique hlim hEnergy⟩

/-- Smooth normalized minimizing trials attain the bottom whenever their
physical L² representatives form a Cauchy sequence. -/
theorem exists_closedFragment_minimizer_of_core_cauchySeq (m : Molecule) (Y : Configuration m) {n : ℕ}
    (ψ : ℕ → FermionFormCore n) (hm : ∀ k, mass (ψ k).val = 1)
    (hEnergy : Tendsto (fun k => fragmentEnergyForm m Y n (ψ k).val) atTop
      (𝓝 (fragmentGroundEnergy m Y n)))
    (hL2 : CauchySeq (fun k => fermionCoreToL2 n (ψ k))) :
    ∃ v : sobolevGraphClosure n, Tendsto (fun k => formCoreToClosure n (ψ k)) atTop (𝓝 v) ∧
      ‖formEmbedding n v‖ = 1 ∧
      closedFragmentTrialEnergy m Y n (coulombFormShift m n) v = fragmentGroundEnergy m Y n := by
  refine exists_closedFragment_minimizer_of_cauchySeq m Y n (fun k => formCoreToClosure n (ψ k))
    (fun k => (closedMass_core (ψ k)).trans (hm k)) ?_ ?_
  · simpa only [closedFragmentTrialEnergy_core m Y (coulombFormShift m n) _ (hm _)] using hEnergy
  · simpa only [formEmbedding_core] using hL2

/-- The variational infimum admits a normalized smooth-core minimizing sequence. -/
theorem exists_fragmentCore_minimizingSeq (m : Molecule) (Y : Configuration m) (n : ℕ) :
    ∃ ψ : ℕ → FermionFormCore n, (∀ k, mass (ψ k).val = 1) ∧
      Tendsto (fun k => fragmentEnergyForm m Y n (ψ k).val) atTop (𝓝 (fragmentGroundEnergy m Y n)) := by
  choose u hu huE using fun k : ℕ => exists_trial_near_fragmentGroundEnergy m Y n
    (one_div_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1))
  let ψ (k : ℕ) : FermionFormCore n := ⟨u k, (hu k).1, (hu k).2.1⟩
  refine ⟨ψ, fun k => (hu k).2.2, ?_⟩
  have hUp : Tendsto (fun k : ℕ => fragmentGroundEnergy m Y n + 1 / ((k : ℝ) + 1)) atTop
      (𝓝 (fragmentGroundEnergy m Y n)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := fragmentGroundEnergy m Y n)).add tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUp
    (fun k => fragmentGroundEnergy_le_trial m Y (hu k)) (fun k => (huE k).le)

/-- A physical L² limit of a subsequence of smooth near-minimizers identifies
the form-domain limit and attains the variational energy. -/
theorem exists_closedFragment_minimizer_of_core_subsequence (m : Molecule) (Y : Configuration m) {n : ℕ}
    (ψ : ℕ → FermionFormCore n) (hm : ∀ k, mass (ψ k).val = 1)
    (hEnergy : Tendsto (fun k => fragmentEnergyForm m Y n (ψ k).val) atTop
      (𝓝 (fragmentGroundEnergy m Y n)))
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) {f : FermionHilbertL2 n}
    (hL2 : Tendsto (fun k => fermionCoreToL2 n (ψ (φ k))) atTop (𝓝 f)) :
    ∃ v : sobolevGraphClosure n, formEmbedding n v = f ∧
      Tendsto (fun k => formCoreToClosure n (ψ (φ k))) atTop (𝓝 v) ∧
      ‖formEmbedding n v‖ = 1 ∧
      closedFragmentTrialEnergy m Y n (coulombFormShift m n) v = fragmentGroundEnergy m Y n := by
  obtain ⟨v, hv, hn, he⟩ := exists_closedFragment_minimizer_of_core_cauchySeq m Y (ψ ∘ φ)
    (fun k => hm (φ k)) (hEnergy.comp hφ) hL2.cauchySeq
  have hfv : Tendsto (fun k => fermionCoreToL2 n (ψ (φ k))) atTop (𝓝 (formEmbedding n v)) := by
    simpa only [Function.comp_apply, formEmbedding_core] using
      (formEmbedding n).continuous.continuousAt.tendsto.comp hv
  exact ⟨v, tendsto_nhds_unique hfv hL2, hv, hn, he⟩

/-- A strong subsequential physical limit of smooth minimizing trials is a
normalized eigenstate of the actual self-adjoint Coulomb Hamiltonian. -/
theorem coulombHamiltonian_groundEigen_of_core_subsequence (m : Molecule) (Y : Configuration m) {n : ℕ}
    (ψ : ℕ → FermionFormCore n) (hm : ∀ k, mass (ψ k).val = 1)
    (hEnergy : Tendsto (fun k => fragmentEnergyForm m Y n (ψ k).val) atTop
      (𝓝 (fragmentGroundEnergy m Y n)))
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) {f : FermionHilbertL2 n}
    (hL2 : Tendsto (fun k => fermionCoreToL2 n (ψ (φ k))) atTop (𝓝 f)) :
    ‖f‖ = 1 ∧ (f, (fragmentGroundEnergy m Y n : ℂ) • f) ∈ (coulombHamiltonian m Y n).graph := by
  obtain ⟨v, rfl, _, hn, he⟩ := exists_closedFragment_minimizer_of_core_subsequence m Y ψ hm hEnergy φ hφ hL2
  exact ⟨hn, coulombHamiltonian_graph_of_groundMinimizer m Y n v hn he⟩

end Isomerization
