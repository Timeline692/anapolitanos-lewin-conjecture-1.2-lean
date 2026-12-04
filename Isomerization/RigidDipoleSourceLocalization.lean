import Isomerization.RigidProductGroundCutoff
import Isomerization.DipoleTranslationCalibration

open MeasureTheory Filter
open scoped BigOperators ENNReal InnerProductSpace

noncomputable section
namespace Isomerization

variable {n a b : ℕ}

theorem fragmentShapeDipole_rotateConfiguration (m : Molecule) (ν : Fin m.nuclei → Bool)
    (d : Bool) (Z : Configuration (nuclearFragment m ν d)) (A : Spatial ≃ₗᵢ[ℝ] Spatial) :
    fragmentShapeDipole m ν d (rotateConfiguration (nuclearFragment m ν d) A Z) =
      A (fragmentShapeDipole m ν d Z) := by
  simp only [fragmentShapeDipole, rotateConfiguration_apply, map_sum, map_smul]

theorem sourceScale_rotateConfiguration (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (A B : Spatial ≃ₗᵢ[ℝ] Spatial) :
    sourceScale m ν (rotateConfiguration (nuclearFragment m ν false) A Z₁)
      (rotateConfiguration (nuclearFragment m ν true) B Z₂) = sourceScale m ν Z₁ Z₂ := by
  simp only [sourceScale, shapeRadius, rotateConfiguration_apply, LinearIsometryEquiv.norm_map]

private theorem norm_rotateElectronPositions (A : Spatial ≃ₗᵢ[ℝ] Spatial) (p : Positions a) :
    ‖rotatePositions a A p‖ = ‖p‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    rw [rotatePositions_apply, A.norm_map]
    exact norm_le_pi_norm p i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa only [rotatePositions_apply, A.norm_map] using norm_le_pi_norm (rotatePositions a A p) i

private theorem norm_rotateProductPositions_le_reverse (S : Finset (Fin n))
    (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (p : Positions n) : ‖p‖ ≤ ‖rotateProductPositions S A B p‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have h := norm_le_pi_norm (rotateProductPositions S A B p) i
  change ‖(if i ∈ S then A else B) (p i)‖ ≤ _ at h
  rwa [LinearIsometryEquiv.norm_map] at h

private theorem norm_clusterSplit_le_two_max (S : Finset (Fin n)) (x : Positions n) :
    ‖x‖ ≤ 2 * max ‖(electronicClusterFinSplit S x).1‖ ‖(electronicClusterFinSplit S x).2‖ := by
  let E := electronicClusterFinSplit S
  have hn : ‖x‖ ≤ max ‖(E x).1‖ ‖(E x).2‖ := by
    apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (le_max_left _ _))).mpr
    intro i
    by_cases hi : i ∈ S
    · rw [← electronicClusterFinSplit_left S x ⟨i, hi⟩]
      exact (norm_le_pi_norm _ _).trans (le_max_left _ _)
    · rw [← electronicClusterFinSplit_right S x ⟨i, hi⟩]
      exact (norm_le_pi_norm _ _).trans (le_max_right _ _)
  have h0 : 0 ≤ max ‖(E x).1‖ ‖(E x).2‖ := (norm_nonneg _).trans (le_max_left _ _)
  exact hn.trans (by change max ‖(E x).1‖ ‖(E x).2‖ ≤ 2 * _; linarith only [h0])

private theorem abs_rotatedElectronicDipole_le (A B : Spatial ≃ₗᵢ[ℝ] Spatial)
    (e d₁ d₂ : Spatial) (he : ‖e‖ ≤ 1) (p : Positions a × Positions b) :
    |dipoleDipoleCoefficient e (A (d₁ - ∑ i, p.1 i)) (B (d₂ - ∑ i, p.2 i))| ≤
      (4 * ((‖d₁‖ + (a : ℝ)) * (‖d₂‖ + (b : ℝ)))) * (1 + max ‖p.1‖ ‖p.2‖) ^ 2 := by
  let ρ := max ‖p.1‖ ‖p.2‖
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans (le_max_left _ _)
  have h := norm_electronicDipoleInteraction_bound e (A d₁) (B d₂)
    (rotatePositions a A p.1) (rotatePositions b B p.2)
  simp only [electronicDipoleInteraction, rotatePositions_apply, ← map_sum, ← map_sub,
    Real.norm_eq_abs, LinearIsometryEquiv.norm_map, norm_rotateElectronPositions] at h
  have h₁ : ‖d₁‖ + (a : ℝ) * ‖p.1‖ ≤ (‖d₁‖ + (a : ℝ)) * (1 + ρ) := by
    have h' := mul_le_mul_of_nonneg_left (le_max_left ‖p.1‖ ‖p.2‖) (Nat.cast_nonneg (α := ℝ) a)
    nlinarith only [h', mul_nonneg (norm_nonneg d₁) hρ, Nat.cast_nonneg (α := ℝ) a]
  have h₂ : ‖d₂‖ + (b : ℝ) * ‖p.2‖ ≤ (‖d₂‖ + (b : ℝ)) * (1 + ρ) := by
    have h' := mul_le_mul_of_nonneg_left (le_max_right ‖p.1‖ ‖p.2‖) (Nat.cast_nonneg (α := ℝ) b)
    nlinarith only [h', mul_nonneg (norm_nonneg d₂) hρ, Nat.cast_nonneg (α := ℝ) b]
  have he' : 1 + 3 * ‖e‖ ^ 2 ≤ 4 := by
    have ht := pow_le_pow_left₀ (norm_nonneg e) he 2
    nlinarith only [ht]
  refine h.trans ((mul_le_mul he' (mul_le_mul h₁ h₂ (by positivity) (by positivity))
    (by positivity) (by norm_num)).trans_eq ?_)
  change 4 * (((‖d₁‖ + (a : ℝ)) * (1 + ρ)) * ((‖d₂‖ + (b : ℝ)) * (1 + ρ))) = _
  ring

set_option maxHeartbeats 2200000 in
private theorem exists_bodyFrameProductSum_exponentialMoment {ι : Type*} [Fintype ι]
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂)
    (σ : Fin n → Bool) (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hZ₁ : S.card ≤ m₁.electrons) (hZ₂ : n - S.card ≤ m₂.electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer m₁ Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer m₂ Z₂ _ (v i)) :
    let X := Positions S.card × Positions (n - S.card)
    let ρ (p : X) := max ‖p.1‖ ‖p.2‖
    ∃ τ M : ℝ, 0 < τ ∧ 0 ≤ M ∧
      ∀ (z : PiLp 2 (fun _ : ι => ℂ)), ‖z‖ ≤ 1 →
      let F (s : Spins n) (p : X) :=
        Real.exp (2 * τ * ρ p) * ‖bodyFrameProductSumValue S u v (fun i => z i) s p‖ ^ 2
      (∀ s, Integrable (F s)) ∧ (∑ s, ∫ p, F s p) ≤ M := by
  subst S
  let S := electronicRegionIndices (some ∘ σ) false
  obtain ⟨τ, M, hτ, hM, hExp⟩ := exists_assignmentGroundProductSum_splitExponentialMoment
    m₁ Z₁ m₂ Z₂ σ S rfl u v h₁ h₂ hZ₁ hZ₂ hu hv
  refine ⟨τ, M, hτ, hM, fun z hz => ?_⟩
  let E := electronicClusterFinSplit S
  let X := Positions S.card × Positions (n - S.card)
  let c : Bool → Spatial := fun _ => 0
  let U := assignmentGroundProductSum σ c Finset.univ (fun i => z i) u v
  let F (s : Spins n) (p : X) :=
    Real.exp (2 * τ * max ‖p.1‖ ‖p.2‖) * ‖bodyFrameProductSumValue S u v (fun i => z i) s p‖ ^ 2
  let G (s : Spins n) (p : X) :=
    Real.exp (2 * τ * max ‖p.1‖ ‖p.2‖) * ‖U s (E.symm p)‖ ^ 2
  let G₀ (s : Spins n) (p : X) :=
    Real.exp (2 * τ * max ‖p.1 - (0 : Positions S.card)‖ ‖p.2 - (0 : Positions (n - S.card))‖) *
      ‖U s (E.symm p)‖ ^ 2
  have hEq (s : Spins n) : G s =ᵐ[volume] F s := by
    filter_upwards [(measurePreserving_electronicClusterFinSplit S).symm.quasiMeasurePreserving.ae
      (assignmentGroundProductSum_ae σ c Finset.univ (fun i => z i) u v s)] with p hp
    change U s (E.symm p) = bodyFrameProductSumValue S u v (fun i => z i) s
      (E (E.symm p - (fun i => c (σ i)))) at hp
    have h0 : (fun i : Fin n => c (σ i)) = 0 := rfl
    rw [h0, sub_zero, MeasurableEquiv.apply_symm_apply] at hp
    simp only [G, F, hp]
  have hG₀ : (∀ s, Integrable (G₀ s)) ∧ (∑ s, ∫ p, G₀ s p) ≤ M := hExp c z hz
  have hG' : G₀ = G := by
    funext s p
    simp only [G₀, G, sub_zero]
  rw [hG'] at hG₀
  refine ⟨fun s => (hG₀.1 s).congr (hEq s), ?_⟩
  calc
    _ = ∑ s, ∫ p, G s p := Finset.sum_congr rfl fun s _ => (integral_congr_ae (hEq s)).symm
    _ ≤ _ := hG₀.2

set_option maxHeartbeats 3600000 in
/-- The uncut dipole sources of a fixed finite ground family admit a
common weighted physical bound for every independent rotation and
every placement of the centres. -/
theorem exists_uniform_groundDipoleSource_weighted_rigid
    {ι : Type*} [Fintype ι] (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂)
    (S : Finset (Fin n)) (hn₁ : 0 < S.card) (hn₂ : 0 < n - S.card)
    (hZ₁ : S.card ≤ m₁.electrons) (hZ₂ : n - S.card ≤ m₂.electrons)
    (d₁ d₂ : Spatial) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (hu : ∀ i, IsClosedFragmentGroundMinimizer m₁ Z₁ S.card (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer m₂ Z₂ (n - S.card) (v i)) :
    ∃ α M : ℝ, 0 < α ∧ 0 ≤ M ∧
      ∀ (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (c : Positions n) (e : Spatial), ‖e‖ ≤ 1 →
      ∀ z : PiLp 2 (fun _ : ι => ℂ), ‖z‖ ≤ 1 →
        ∃ w : FermionAmbientL2 n,
          (∀ s, (w s : Positions n → ℂ) =ᵐ[volume] groundDipoleSourceSpinor S c e (A d₁) (B d₂)
            Finset.univ (fun i => z i) (fun i => rotateClosedForm S.card A (u i))
            (fun i => rotateClosedForm (n - S.card) B (v i)) s) ∧ ‖w‖ ≤ M ∧
          ∃ hw : ∀ s, MemLp (fun x => Real.exp (α * ‖x - c‖) • w s x) 2 volume,
            ‖ambientExponentialL2 c α w hw‖ ≤ M := by
  let σ (i : Fin n) : Bool := if i ∈ S then false else true
  have hS : S = electronicRegionIndices (some ∘ σ) false := by
    ext i
    rw [mem_electronicRegionIndices]
    by_cases hi : i ∈ S <;> simp [σ, hi]
  obtain ⟨τ, M, hτ, hM, hBody⟩ := exists_bodyFrameProductSum_exponentialMoment m₁ Z₁ m₂ Z₂ σ S hS
    u v hn₁ hn₂ hZ₁ hZ₂ hu hv
  let C := 4 * ((‖d₁‖ + (S.card : ℝ)) * (‖d₂‖ + ((n - S.card : ℕ) : ℝ)))
  let L := C ^ 2 * ((Nat.factorial 4 : ℝ) / τ ^ 4) * Real.exp τ
  let α := τ / 4
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hLM : 0 ≤ L * M := mul_nonneg hL hM
  refine ⟨α, Real.sqrt (L * M), by dsimp only [α]; positivity, Real.sqrt_nonneg _, ?_⟩
  intro A B c e he z hz
  let X := Positions S.card × Positions (n - S.card)
  let E := electronicClusterFinSplit S
  let R := rotateProductPositions S A.symm B.symm
  let k (x : Positions n) : X := E (R (x - c))
  let ρ (p : X) := max ‖p.1‖ ‖p.2‖
  let U (i : ι) := rotateClosedForm S.card A (u i)
  let V (i : ι) := rotateClosedForm (n - S.card) B (v i)
  let f (s : Spins n) := bodyFrameProductSumValue S u v (fun i => z i) s
  have hc : MeasurePreserving (fun x : Positions n => x - c) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-c)
  have hR := measurePreserving_rotateProductPositions S A.symm B.symm
  have hk : MeasurePreserving k volume volume :=
    (measurePreserving_electronicClusterFinSplit S).comp (hR.comp hc)
  have hU (i : ι) : IsClosedFragmentGroundMinimizer m₁ (rotateConfiguration m₁ A Z₁) _ (U i) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm m₁ Z₁ A (u i) (hu i)
  have hV (i : ι) : IsClosedFragmentGroundMinimizer m₂ (rotateConfiguration m₂ B Z₂) _ (V i) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm m₂ Z₂ B (v i) (hv i)
  obtain ⟨_, _, hSource⟩ := exists_groundDipoleSource_scaledProductPhysicalCutoff_tail
    (ι := ι) m₁ (rotateConfiguration m₁ A Z₁) m₂ (rotateConfiguration m₂ B Z₂) S hn₁ hn₂ hZ₁ hZ₂
  obtain ⟨w₀, hw₀, _⟩ := hSource 0 e (A d₁) (B d₂) Finset.univ (fun i => z i) U V
    (fun i _ => hU i) (fun i _ => hV i)
  obtain ⟨q, hq, hq₀⟩ := exists_bodyFrameRotatedDipoleSource_of_rotated S A B e d₁ d₂ u v (fun i => z i) w₀ hw₀
  let w := translateAmbientSpinor c w₀
  have hw (s : Spins n) : (w s : Positions n → ℂ) =ᵐ[volume]
      groundDipoleSourceSpinor S c e (A d₁) (B d₂) Finset.univ (fun i => z i) U V s := by
    filter_upwards [translateAmbientSpinor_ae c w₀ s, hc.quasiMeasurePreserving.ae (hw₀ s)] with x h₁ h₂
    change w s x = w₀ s (x - c) at h₁
    change w₀ s (x - c) = groundDipoleSourceSpinor S 0 e (A d₁) (B d₂)
      Finset.univ (fun i => z i) U V s (x - c) at h₂
    rw [h₁, h₂]
    simp only [groundDipoleSourceSpinor, sub_zero]
  let K (p : X) := dipoleDipoleCoefficient e (A (d₁ - ∑ i, p.1 i)) (B (d₂ - ∑ j, p.2 j))
  have hBodyEq (s : Spins n) : (w s : Positions n → ℂ) =ᵐ[volume] fun x => K (k x) • f s (k x) := by
    have h₀ := rotateProductAmbientSpinor_ae S A B q s
    rw [hq₀] at h₀
    filter_upwards [translateAmbientSpinor_ae c w₀ s, hc.quasiMeasurePreserving.ae h₀,
      (hR.comp hc).quasiMeasurePreserving.ae (hq s)] with x h₁ h₂ h₃
    change w s x = w₀ s (x - c) at h₁
    change w₀ s (x - c) = q s (R (x - c)) at h₂
    change q s (R (x - c)) = _ at h₃
    exact h₁.trans (h₂.trans h₃)
  have hnorm (x : Positions n) : ‖x - c‖ ≤ 2 * ρ (k x) :=
    (norm_rotateProductPositions_le_reverse S A.symm B.symm (x - c)).trans
      (norm_clusterSplit_le_two_max S (R (x - c)))
  have hρ (p : X) : 0 ≤ ρ p := (norm_nonneg _).trans (le_max_left _ _)
  have hPoly (p : X) : (1 + ρ p) ^ 4 ≤ ((Nat.factorial 4 : ℝ) / τ ^ 4) * Real.exp (τ * (1 + ρ p)) := by
    have hF : (0 : ℝ) < (Nat.factorial 4 : ℝ) := by norm_num [Nat.factorial]
    have h := (div_le_iff₀ hF).mp (Real.pow_div_factorial_le_exp (τ * (1 + ρ p))
      (mul_nonneg hτ.le (by linarith only [hρ p])) 4)
    rw [mul_pow] at h
    calc
      _ ≤ (Real.exp (τ * (1 + ρ p)) * (Nat.factorial 4 : ℝ)) / τ ^ 4 := by
        apply (le_div_iff₀ (pow_pos hτ 4)).mpr
        simpa only [mul_comm ((1 + ρ p) ^ 4)] using h
      _ = _ := by ring
  have hK (p : X) : ‖K p‖ ^ 2 ≤ L * Real.exp (τ * ρ p) := by
    have hK0 : ‖K p‖ ≤ C * (1 + ρ p) ^ 2 := by
      rw [Real.norm_eq_abs]
      exact abs_rotatedElectronicDipole_le A B e d₁ d₂ he p
    calc
      _ ≤ (C * (1 + ρ p) ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hK0 2
      _ = C ^ 2 * (1 + ρ p) ^ 4 := by ring
      _ ≤ C ^ 2 * ((Nat.factorial 4 : ℝ) / τ ^ 4 * Real.exp (τ * (1 + ρ p))) :=
        mul_le_mul_of_nonneg_left (hPoly p) (sq_nonneg _)
      _ = _ := by rw [mul_add, mul_one, Real.exp_add]; dsimp only [L]; ring
  let H (s : Spins n) (p : X) := Real.exp (2 * τ * ρ p) * ‖f s p‖ ^ 2
  let Vw (s : Spins n) (x : Positions n) := Real.exp (α * ‖x - c‖) • w s x
  have hDom (s : Spins n) : ∀ᵐ x : Positions n, ‖Vw s x‖ ^ 2 ≤ L * H s (k x) := by
    filter_upwards [hBodyEq s] with x hx
    change w s x = K (k x) • f s (k x) at hx
    have hαx : 2 * α * ‖x - c‖ ≤ τ * ρ (k x) := by
      have h := mul_le_mul_of_nonneg_left (hnorm x) (by positivity : 0 ≤ τ / 2)
      dsimp only [α]
      linarith only [h]
    have hExp (t : ℝ) : Real.exp (α * t) ^ 2 = Real.exp (2 * α * t) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    calc
      _ = Real.exp (2 * α * ‖x - c‖) * ‖K (k x)‖ ^ 2 * ‖f s (k x)‖ ^ 2 := by
        simp only [Vw, hx, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), hExp]
        ring
      _ ≤ Real.exp (τ * ρ (k x)) * (L * Real.exp (τ * ρ (k x))) * ‖f s (k x)‖ ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (Real.exp_le_exp.mpr hαx) (hK (k x)) (sq_nonneg _) (Real.exp_nonneg _)) (sq_nonneg _)
      _ = _ := by
        have heq : Real.exp (2 * τ * ρ (k x)) = Real.exp (τ * ρ (k x)) ^ 2 := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        change _ = L * (Real.exp (2 * τ * ρ (k x)) * ‖f s (k x)‖ ^ 2)
        rw [heq]
        ring
  have hInt (s : Spins n) : Integrable (H s) := (hBody z hz).1 s
  have hVw (s : Spins n) : AEStronglyMeasurable (Vw s) :=
    (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_id.sub continuous_const).norm))).aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  have hMaj (s : Spins n) : Integrable (fun x => L * H s (k x)) :=
    hk.integrable_comp_of_integrable ((hInt s).const_mul L)
  have hWeight (s : Spins n) : Integrable (fun x => ‖Vw s x‖ ^ 2) :=
    (hMaj s).mono' ((hVw s).norm.pow 2)
      ((hDom s).mono fun x hx => by simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖Vw s x‖)] using hx)
  have hIntBound (s : Spins n) : (∫ x, ‖Vw s x‖ ^ 2) ≤ L * ∫ p, H s p := by
    calc
      _ ≤ ∫ x, L * H s (k x) :=
        integral_mono_ae (hWeight s) (hMaj s) (hDom s)
      _ = _ := by
        rw [integral_const_mul]
        congr 1
        have hkEmb : MeasurableEmbedding k := by
          simpa only [k, sub_eq_add_neg, Function.comp_apply, MeasurableEquiv.trans_apply] using
            ((MeasurableEquiv.addRight (-c)).trans
              (R.toHomeomorph.toMeasurableEquiv.trans E)).measurableEmbedding
        exact hk.integral_comp hkEmb (H s)
  have hMem (s : Spins n) : MemLp (Vw s) 2 volume :=
    (memLp_two_iff_integrable_sq_norm (hVw s)).mpr (hWeight s)
  have hSum : (∑ s : Spins n, ∫ x, ‖Vw s x‖ ^ 2) ≤ L * M := by
    refine (Finset.sum_le_sum fun s _ => hIntBound s).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hBody z hz).2 hL
  refine ⟨w, hw, ?_, hMem, ?_⟩
  · apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hLM, PiLp.norm_sq_eq_of_L2]
    refine (Finset.sum_le_sum fun s _ => ?_).trans hSum
    rw [spinorL2_norm_sq_eq_integral]
    apply integral_mono (spinorL2_integrable_norm_sq _) (hWeight s)
    intro x
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    rw [show Vw s x = _ from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by dsimp only [α]; positivity))
  · apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hLM, PiLp.norm_sq_eq_of_L2]
    refine le_trans (Finset.sum_le_sum fun s _ => ?_) hSum
    rw [spinorL2_norm_sq_eq_integral]
    apply le_of_eq
    exact integral_congr_ae ((hMem s).coeFn_toLp.mono fun x hx => by
      change ((hMem s).toLp (Vw s)) x = Vw s x at hx
      exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)

set_option maxHeartbeats 1800000 in
/-- One inverse-radius dipole calibration works for every independently
rotated pair of fragment shapes. -/
theorem exists_rigidDipoleCalibration
    {ι : Type*} [Fintype ι] (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂)
    (S : Finset (Fin n)) (hn₁ : 0 < S.card) (hn₂ : 0 < n - S.card)
    (hZ₁ : S.card ≤ m₁.electrons) (hZ₂ : n - S.card ≤ m₂.electrons)
    (d₁ d₂ : Spatial) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (hu : ∀ i, IsClosedFragmentGroundMinimizer m₁ Z₁ S.card (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer m₂ Z₂ (n - S.card) (v i)) :
    ∃ Atail M g K D L : ℝ, ∀ (A B : Spatial ≃ₗᵢ[ℝ] Spatial),
      TranslatedDipoleCalibration m₁ (rotateConfiguration m₁ A Z₁) m₂ (rotateConfiguration m₂ B Z₂) S
        (A d₁) (B d₂) (fun i => rotateClosedForm S.card A (u i))
        (fun i => rotateClosedForm (n - S.card) B (v i)) Atail M g K D L := by
  obtain ⟨g, hg, hGap⟩ := exists_boundDecoupledFragmentProductGap_rigid_uniform m₁ Z₁ m₂ Z₂ S
    (fragmentBindingCondition_of_le_charge m₁ Z₁ hZ₁) (fragmentBindingCondition_of_le_charge m₂ Z₂ hZ₂)
  obtain ⟨K, hK, hGround⟩ := exists_fullProductAmbientGroundSpan_scaledCutoff_invRadius_rigid_uniform
    m₁ Z₁ m₂ Z₂ S hn₁ hn₂ hZ₁ hZ₂
  obtain ⟨α, M, hα, hM, hSource⟩ := exists_uniform_groundDipoleSource_weighted_rigid
    m₁ Z₁ m₂ Z₂ S hn₁ hn₂ hZ₁ hZ₂ d₁ d₂ u v hu hv
  obtain ⟨D, L, hD, hL, hJet⟩ := exists_scaledProductBallCutoff_derivative_inv_radius n
  refine ⟨(32 / α) * M, M, g, K, D, L, fun A B =>
    ⟨by positivity, hM, hg, hK, hD, hL, hGap A B, hGround A B, ?_, hJet⟩⟩
  intro c e he z hz
  obtain ⟨w, hw, hnorm, hExp, hBound⟩ := hSource A B c e he z hz.le
  refine ⟨w, hw, hnorm, ?_⟩
  intro R hR
  refine (norm_sub_scaledProductPhysicalCutoff_le_inv_radius c w hR hα hExp).trans ?_
  calc
    _ ≤ ((32 / α) / R) * M := mul_le_mul_of_nonneg_left hBound (by positivity)
    _ = _ := by ring

end Isomerization
