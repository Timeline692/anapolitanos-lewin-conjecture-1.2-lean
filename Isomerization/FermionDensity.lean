import Isomerization.FormMetric
import Isomerization.SmoothDensity
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Filter Set
open scoped BigOperators ContDiff ENNReal

noncomputable section

namespace Isomerization

private def fermionSign {n : ℕ} (p : Equiv.Perm (Fin n)) : ℂ := ((p.sign : ℤ) : ℂ)

private theorem fermionSign_cases {n : ℕ} (p : Equiv.Perm (Fin n)) :
    fermionSign p = 1 ∨ fermionSign p = -1 := by
  obtain h | h := Int.units_eq_one_or p.sign
  · exact Or.inl (by simp [fermionSign, h])
  · exact Or.inr (by simp [fermionSign, h])

private theorem fermionSign_sq {n : ℕ} (p : Equiv.Perm (Fin n)) :
    fermionSign p * fermionSign p = 1 := by
  obtain h | h := fermionSign_cases p <;> simp [h]

private theorem fermionSign_mul {n : ℕ} (p q : Equiv.Perm (Fin n)) :
    fermionSign (p * q) = fermionSign p * fermionSign q := by
  simp [fermionSign]

/-- The alternating sum over simultaneous spatial and spin permutations. -/
def signedPermutationSum {n : ℕ} (g : Spinor n) : Spinor n :=
  fun s x => ∑ p : Equiv.Perm (Fin n), fermionSign p * g (s ∘ p) (x ∘ p)

private theorem signedPermutationSum_antisymmetric {n : ℕ} (g : Spinor n) :
    antisymmetric (signedPermutationSum g) := by
  intro q s x
  change (∑ p : Equiv.Perm (Fin n), fermionSign p * g ((s ∘ q) ∘ p) ((x ∘ q) ∘ p)) =
    fermionSign q * ∑ p : Equiv.Perm (Fin n), fermionSign p * g (s ∘ p) (x ∘ p)
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft q)
    (fun p => fermionSign q * (fermionSign p * g (s ∘ p) (x ∘ p)))]
  apply Finset.sum_congr rfl
  intro p hp
  have hs : (s ∘ q) ∘ p = s ∘ ⇑(q * p) := rfl
  have hx : (x ∘ q) ∘ p = x ∘ ⇑(q * p) := rfl
  rw [hs, hx]
  change fermionSign p * g (s ∘ ⇑(q * p)) (x ∘ ⇑(q * p)) =
    fermionSign q * (fermionSign (q * p) * g (s ∘ ⇑(q * p)) (x ∘ ⇑(q * p)))
  rw [fermionSign_mul, ← mul_assoc, ← mul_assoc, fermionSign_sq, one_mul]

private def spatialPermutation {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Positions n ≃L[ℝ] Positions n :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin n => Spatial) p.symm

private theorem spatialPermutation_eq {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Positions n) :
    spatialPermutation p x = x ∘ p := by
  funext i
  simpa [spatialPermutation] using
    (Equiv.piCongrLeft_apply_apply (fun _ : Fin n => Spatial) p.symm x (p i))

theorem measurePreserving_spatialPermutation {n : ℕ} (p : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : Positions n => x ∘ p) volume volume := by
  convert volume_measurePreserving_piCongrLeft (fun _ : Fin n => Spatial) p.symm using 1
  funext x i
  simpa using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Spatial) p.symm x (p i)).symm

/-- The alternating sum of a smooth compactly supported spinor lies in the fermionic core. -/
theorem signedPermutationSum_mem_core {n : ℕ} {g : Spinor n}
    (hg : ∀ s, ContDiff ℝ ∞ (g s) ∧ HasCompactSupport (g s)) :
    signedPermutationSum g ∈ FermionFormCore n := by
  refine ⟨signedPermutationSum_antisymmetric g, fun s => ⟨?_, ?_⟩⟩
  have hterm (p : Equiv.Perm (Fin n)) :
      ContDiff ℝ ∞ (fun x => fermionSign p * g (s ∘ p) (x ∘ p)) := by
    simpa only [Function.comp_apply, spatialPermutation_eq] using
      (contDiff_const.mul ((hg (s ∘ p)).1.comp (spatialPermutation p).toContinuousLinearMap.contDiff) :
        ContDiff ℝ ∞ (fun x => fermionSign p * g (s ∘ p) (spatialPermutation p x)))
  · exact ContDiff.sum (fun p _ => hterm p)
  · have htermCompact (p : Equiv.Perm (Fin n)) :
        HasCompactSupport (fun x => fermionSign p * g (s ∘ p) (x ∘ p)) := by
      have hc := ((hg (s ∘ p)).2.comp_homeomorph (spatialPermutation p).toHomeomorph).smul_left
        (f := fun _ : Positions n => fermionSign p)
      change HasCompactSupport (fun x => fermionSign p * g (s ∘ p) (spatialPermutation p x)) at hc
      simpa only [spatialPermutation_eq] using hc
    change HasCompactSupport (fun x => ∑ p ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      fermionSign p * g (s ∘ p) (x ∘ p))
    generalize (Finset.univ : Finset (Equiv.Perm (Fin n))) = A
    induction A using Finset.induction_on with
    | empty => simpa using (HasCompactSupport.zero : HasCompactSupport (0 : Positions n → ℂ))
    | insert p A hp ih =>
        simpa only [Finset.sum_insert hp, Pi.add_apply] using (htermCompact p).add ih

/-- Antisymmetry of a spinor representative up to sets of product Lebesgue measure zero. -/
def aeAntisymmetric {n : ℕ} (ψ : Spinor n) : Prop :=
  ∀ (p : Equiv.Perm (Fin n)) (s : Spins n),
    (fun x => ψ (s ∘ p) (x ∘ p)) =ᵐ[volume] (fun x => ((p.sign : ℤ) : ℂ) * ψ s x)

private theorem signedPermutationSum_restores {n : ℕ} {ψ : Spinor n}
    (hψ : aeAntisymmetric ψ) (s : Spins n) :
    signedPermutationSum
      (fun s x => (Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ * ψ s x) s =ᵐ[volume] ψ s := by
  let N := Fintype.card (Equiv.Perm (Fin n))
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ((ae_all_iff).mpr (fun (p : Equiv.Perm (Fin n)) => hψ p s)).mono ?_
  intro x hx
  change (∑ p : Equiv.Perm (Fin n), fermionSign p * ((N : ℂ)⁻¹ * ψ (s ∘ p) (x ∘ p))) = ψ s x
  have hterm (p : Equiv.Perm (Fin n)) :
      fermionSign p * ((N : ℂ)⁻¹ * ψ (s ∘ p) (x ∘ p)) = (N : ℂ)⁻¹ * ψ s x := by
    have hx' : ψ (s ∘ p) (x ∘ p) = fermionSign p * ψ s x := hx p
    rw [hx']
    calc
      _ = (N : ℂ)⁻¹ * ((fermionSign p * fermionSign p) * ψ s x) := by ring
      _ = _ := by rw [fermionSign_sq, one_mul]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]

/-- Simultaneous L² approximation of every spin component of an antisymmetric spinor. -/
theorem exists_fermionFormCore_approx_L2 {n : ℕ} {ψ : Spinor n}
    (hψ : aeAntisymmetric ψ) (hm : ∀ s, MemLp (ψ s) 2 volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : FermionFormCore n,
      ∀ s, eLpNorm (ψ s - u.val s) 2 volume ≤ ENNReal.ofReal ε := by
  let N := Fintype.card (Equiv.Perm (Fin n))
  have hN : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  let f : Spinor n := fun s x => (N : ℂ)⁻¹ * ψ s x
  have hf (s : Spins n) : MemLp (f s) 2 volume := by
    change MemLp ((N : ℂ)⁻¹ • ψ s) 2 volume
    exact (hm s).const_smul _
  have hδ : 0 < ε / N := div_pos hε hN
  choose g hgdiff hgc hgm hgclose using (fun s => exists_smoothCompact_approx_L2 (hf s) hδ)
  refine ⟨⟨signedPermutationSum g, signedPermutationSum_mem_core (fun s => ⟨hgdiff s, hgc s⟩)⟩, ?_⟩
  intro s
  let d (p : Equiv.Perm (Fin n)) : Positions n → ℂ :=
    fermionSign p • ((f (s ∘ p) - g (s ∘ p)) ∘ (fun x : Positions n => x ∘ p))
  have hcomp (p : Equiv.Perm (Fin n)) := hf (s ∘ p) |>.sub (hgm (s ∘ p))
  have hdm (p : Equiv.Perm (Fin n)) : MemLp (d p) 2 volume :=
    ((hcomp p).comp_measurePreserving (measurePreserving_spatialPermutation p)).const_smul _
  have hdn (p : Equiv.Perm (Fin n)) : eLpNorm (d p) 2 volume ≤ ENNReal.ofReal (ε / N) := by
    have hone : ‖fermionSign p‖ₑ = 1 := by
      obtain h | h := fermionSign_cases p <;> simp [h]
    change eLpNorm (fermionSign p • _) 2 volume ≤ _
    rw [eLpNorm_const_smul, hone, one_mul,
      eLpNorm_comp_measurePreserving (hcomp p).aestronglyMeasurable
        (measurePreserving_spatialPermutation p)]
    exact hgclose _
  have hsum : (ψ s - signedPermutationSum g s) =ᵐ[volume] ∑ p, d p := by
    refine (signedPermutationSum_restores hψ s).mono ?_
    intro x hx
    change signedPermutationSum f s x = ψ s x at hx
    change ψ s x - signedPermutationSum g s x = (∑ p, d p) x
    rw [← hx, signedPermutationSum, signedPermutationSum, ← Finset.sum_sub_distrib]
    simp [d, f, mul_sub]
  change eLpNorm (ψ s - signedPermutationSum g s) 2 volume ≤ _
  calc
    _ = eLpNorm (∑ p, d p) 2 volume := eLpNorm_congr_ae hsum
    _ ≤ ∑ p, eLpNorm (d p) 2 volume :=
      eLpNorm_sum_le (fun p _ => (hdm p).aestronglyMeasurable) (by norm_num)
    _ ≤ ∑ _p : Equiv.Perm (Fin n), ENNReal.ofReal (ε / N) := Finset.sum_le_sum (fun p _ => hdn p)
    _ = ENNReal.ofReal ε := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul hN.le, mul_div_cancel₀ _ hN.ne']

abbrev FermionAmbientL2 (n : ℕ) := PiLp 2 (fun _ : Spins n => SpinorL2 n)

private def fermionPermutationL2 {n : ℕ} (p : Equiv.Perm (Fin n)) :
    SpinorL2 n →ₗᵢ[ℂ] SpinorL2 n :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : Positions n => x ∘ p)
    (measurePreserving_spatialPermutation p)

private theorem aeAntisymmetric_iff_Lp {n : ℕ} (u : FermionAmbientL2 n) :
    aeAntisymmetric (fun s => (u s : Positions n → ℂ)) ↔
      ∀ (p : Equiv.Perm (Fin n)) (s : Spins n),
        fermionPermutationL2 p (u (s ∘ p)) = fermionSign p • u s := by
  have hcomp (p : Equiv.Perm (Fin n)) (s : Spins n) :
      (fermionPermutationL2 p (u (s ∘ p)) : Positions n → ℂ) =ᵐ[volume]
        fun x => u (s ∘ p) (x ∘ p) :=
    Lp.coeFn_compMeasurePreserving (u (s ∘ p)) (measurePreserving_spatialPermutation p)
  constructor
  · intro h p s
    exact Lp.ext ((hcomp p s).trans ((h p s).trans (Lp.coeFn_smul (fermionSign p) (u s)).symm))
  · intro h p s
    refine (hcomp p s).symm.trans ?_
    rw [h p s]
    exact Lp.coeFn_smul (fermionSign p) (u s)

/-- The antisymmetric sector is closed in the spin-summed L² norm. -/
theorem isClosed_aeAntisymmetric (n : ℕ) :
    IsClosed {u : FermionAmbientL2 n | aeAntisymmetric (fun s => (u s : Positions n → ℂ))} := by
  have hset : {u : FermionAmbientL2 n | aeAntisymmetric (fun s => (u s : Positions n → ℂ))} =
      ⋂ (p : Equiv.Perm (Fin n)) (s : Spins n),
        {u | fermionPermutationL2 p (u (s ∘ p)) = fermionSign p • u s} := by
    ext u
    simp only [mem_setOf_eq, mem_iInter, aeAntisymmetric_iff_Lp]
  rw [hset]
  refine isClosed_iInter fun p => isClosed_iInter fun s => isClosed_eq ?_ ?_
  · exact (fermionPermutationL2 p).continuous.comp (PiLp.continuous_apply 2 _ (s ∘ p))
  · exact (PiLp.continuous_apply 2 _ s).const_smul (fermionSign p)

/-- The fermionic Hilbert subspace defined by the signed action of coordinate permutations. -/
def fermionL2Submodule (n : ℕ) : Submodule ℂ (FermionAmbientL2 n) where
  carrier := {u | aeAntisymmetric (fun s => (u s : Positions n → ℂ))}
  zero_mem' := by
    change aeAntisymmetric (fun s => ((0 : FermionAmbientL2 n) s : Positions n → ℂ))
    rw [aeAntisymmetric_iff_Lp]
    intro p s
    simp
  add_mem' := by
    intro u v hu hv
    change aeAntisymmetric (fun s => (u s : Positions n → ℂ)) at hu
    change aeAntisymmetric (fun s => (v s : Positions n → ℂ)) at hv
    change aeAntisymmetric (fun s => ((u + v) s : Positions n → ℂ))
    rw [aeAntisymmetric_iff_Lp] at hu hv ⊢
    intro p s
    rw [PiLp.add_apply, PiLp.add_apply, map_add, hu, hv, smul_add]
  smul_mem' := by
    intro c u hu
    change aeAntisymmetric (fun s => (u s : Positions n → ℂ)) at hu
    change aeAntisymmetric (fun s => ((c • u) s : Positions n → ℂ))
    rw [aeAntisymmetric_iff_Lp] at hu ⊢
    intro p s
    rw [PiLp.smul_apply, PiLp.smul_apply, map_smul, hu, smul_comm]

abbrev FermionHilbertL2 (n : ℕ) := ↥(fermionL2Submodule n)

theorem isClosed_fermionL2Submodule (n : ℕ) :
    IsClosed (fermionL2Submodule n : Set (FermionAmbientL2 n)) :=
  isClosed_aeAntisymmetric n

instance (n : ℕ) : CompleteSpace (FermionHilbertL2 n) :=
  (isClosed_fermionL2Submodule n).isComplete.completeSpace_coe

private theorem coreComponent_memLp {n : ℕ} (u : FermionFormCore n) (s : Spins n) :
    MemLp (u.val s) 2 volume :=
  (u.property.2 s).1.continuous.memLp_of_hasCompactSupport (u.property.2 s).2

/-- Regard a smooth core state as an antisymmetric L² state. -/
def fermionCoreToL2 (n : ℕ) (u : FermionFormCore n) : FermionHilbertL2 n := by
  let U : PiLp 2 (fun _ : Spins n => SpinorL2 n) :=
    WithLp.toLp 2 (fun s => (coreComponent_memLp u s).toLp (u.val s))
  refine ⟨U, ?_⟩
  intro p s
  have h₁ := ((coreComponent_memLp u (s ∘ p)).coeFn_toLp).comp_tendsto
    (measurePreserving_spatialPermutation p).quasiMeasurePreserving.tendsto_ae
  have h₂ := (coreComponent_memLp u s).coeFn_toLp
  filter_upwards [h₁, h₂] with x hx hx'
  change U (s ∘ p) (x ∘ p) = fermionSign p * U s x
  change U (s ∘ p) (x ∘ p) = u.val (s ∘ p) (x ∘ p) at hx
  change U s x = u.val s x at hx'
  rw [hx, hx']
  exact u.property.1 p s x

theorem fermionCoreToL2_coe {n : ℕ} (u : FermionFormCore n) (s : Spins n) :
    ((fermionCoreToL2 n u).val s : Positions n → ℂ) =ᵐ[volume] u.val s :=
  (coreComponent_memLp u s).coeFn_toLp

/-- Smooth, compactly supported fermionic states are dense in the antisymmetric L² sector. -/
theorem fermionCoreToL2_denseRange (n : ℕ) : DenseRange (fermionCoreToL2 n) := by
  rw [DenseRange, Metric.dense_iff]
  intro u ε hε
  let N : ℝ := Fintype.card (Spins n)
  let r := N + 1
  let δ := (ε / 2) / r
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hr : 0 < r := by dsimp [r]; linarith
  have hδ : 0 < δ := div_pos (half_pos hε) hr
  have hu : aeAntisymmetric (fun s => (u.val s : Positions n → ℂ)) := u.property
  obtain ⟨v, hv⟩ := exists_fermionFormCore_approx_L2 hu
    (fun s => Lp.memLp (u.val s)) hδ
  refine ⟨fermionCoreToL2 n v, ⟨?_, ⟨v, rfl⟩⟩⟩
  rw [Metric.mem_ball, dist_comm]
  change dist u.val (fermionCoreToL2 n v).val < ε
  apply (sq_lt_sq₀ dist_nonneg hε.le).mp
  rw [PiLp.dist_sq_eq_of_L2]
  have hdist (s : Spins n) : dist (u.val s) ((fermionCoreToL2 n v).val s) ≤ δ := by
    have hclose : edist (u.val s) ((fermionCoreToL2 n v).val s) ≤ ENNReal.ofReal δ := by
      rw [Lp.edist_def]
      exact (eLpNorm_congr_ae ((Filter.EventuallyEq.rfl :
        (u.val s : Positions n → ℂ) =ᵐ[volume] u.val s).sub
        (fermionCoreToL2_coe v s))).le.trans (hv s)
    rw [Lp.dist_edist]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hclose).trans_eq (ENNReal.toReal_ofReal hδ.le)
  calc
    _ ≤ N * δ ^ 2 := by
      rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun s _ => pow_le_pow_left₀ dist_nonneg (hdist s) 2)
    _ ≤ r ^ 2 * δ ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg δ)
      dsimp only [r]
      nlinarith [sq_nonneg N]
    _ = (ε / 2) ^ 2 := by rw [← mul_pow, mul_comm, div_mul_cancel₀ _ hr.ne']
    _ < ε ^ 2 := (sq_lt_sq₀ (half_pos hε).le hε.le).mpr (half_lt_self hε)

end Isomerization
