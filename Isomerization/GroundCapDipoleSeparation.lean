import Isomerization.CompressedMomentSeparation
import Isomerization.GroundCapAxialMoments

open MeasureTheory
open scoped BigOperators Matrix ComplexOrder ComplexConjugate

noncomputable section
namespace Isomerization

/-- Evaluation of the actual dipole pencil at a real direction is the
real linear combination of the Cartesian dipole matrices. -/
theorem bodyFrameDipoleGroundPencil_real_eq_sum {k : ℕ} {a : Type*}
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : a → sobolevGraphClosure k) (d : Fin 3 → ℝ) :
    bodyFrameDipoleGroundPencil m ν side Z U u (fun i => (d i : ℂ)) =
      ∑ i, d i • bodyFrameDipoleCartesianGroundMatrix m ν side Z U u i := by
  refine Matrix.ext fun i j => ?_
  simp only [bodyFrameDipoleGroundPencil, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

theorem bodyFrameDipoleCartesianGroundMatrix_isHermitian {k : ℕ} {a : Type*}
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : a → sobolevGraphClosure k) (i : Fin 3) :
    (bodyFrameDipoleCartesianGroundMatrix m ν side Z U u i).IsHermitian := by
  have h := bodyFrameDipoleGroundPencil_isHermitian_real m ν side Z U u (Pi.single i (1 : ℝ))
  rw [bodyFrameDipoleGroundPencil_real_eq_sum] at h
  simpa [Pi.single_apply, ite_smul] using h

/-- If no density on the actual fragment family has zero mixed dipole,
the physical dipole pencil itself has a positive definite real direction. -/
theorem exists_posDef_bodyFrameDipoleGroundPencil_of_no_zero_mixedDipole
    {k : ℕ} {a : Type*} [Fintype a]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : a → sobolevGraphClosure k)
    (hZero : ¬ ∃ ρ : Matrix a a ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      mixedMomentExpectation (bodyFrameDipoleCartesianGroundMatrix m ν side Z U u) ρ = 0) :
    ∃ d : Fin 3 → ℝ, (bodyFrameDipoleGroundPencil m ν side Z U u (fun i => (d i : ℂ))).PosDef := by
  obtain ⟨d, hd⟩ := exists_posDef_sum_of_no_zero_mixedMomentExpectation
    (bodyFrameDipoleCartesianGroundMatrix m ν side Z U u)
    (bodyFrameDipoleCartesianGroundMatrix_isHermitian m ν side Z U u) hZero
  exact ⟨d, (bodyFrameDipoleGroundPencil_real_eq_sum m ν side Z U u d).symm ▸ hd⟩

private theorem spinorL2_sum_apply_ae {k : ℕ} {a : Type*}
    (s : Finset a) (f : a → SpinorL2 k) :
    (fun p => (∑ i ∈ s, f i) p) =ᵐ[volume] (fun p => ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with p h h'
    exact h.trans (congrArg (f i p + ·) h')

private theorem ground_basisCombination_spinValue_ae {k : ℕ} {a : Type*} [Fintype a]
    (u : a → sobolevGraphClosure k) (c : a → ℂ) (v : sobolevGraphClosure k)
    (hv : v = ∑ i, c i • u i) (s : Spins k) :
    ((v.val (s, none) : SpinorL2 k) : Positions k → ℂ) =ᵐ[volume]
      (fun p => ∑ i, c i * (u i).val (s, none) p) := by
  let J : sobolevGraphClosure k →ₗ[ℂ] SpinorL2 k :=
    { toFun := fun w => w.val (s, none)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hVal : v.val (s, none) = ∑ i, c i • (u i).val (s, none) := by
    change J v = ∑ i, c i • J (u i)
    rw [hv, map_sum]
    simp only [map_smul]
  rw [hVal]
  filter_upwards [spinorL2_sum_apply_ae Finset.univ (fun i => c i • (u i).val (s, none)),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (c i) ((u i).val (s, none)))] with p h h'
  exact h.trans (Finset.sum_congr rfl fun i _ => by simpa only [Pi.smul_apply, smul_eq_mul] using h' i)

set_option maxHeartbeats 2200000 in
/-- Linear combinations of actual fragment ground spinors act on every
complex axial moment by the usual congruence of its physical matrix. -/
theorem bodyFrameComplexAxialGroundMatrix_basisCombination
    {k : ℕ} {a b : Type*} [Fintype a]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : a → sobolevGraphClosure k) (v : b → sobolevGraphClosure k) (V : Matrix a b ℂ)
    (hV : ∀ j, v j = ∑ i, V i j • u i)
    (hk : 0 < k) (hkN : k ≤ (nuclearFragment m ν side).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k (u i))
    (z : Fin 3 → ℂ) (d : ℕ) :
    bodyFrameComplexAxialGroundMatrix m ν side Z U z d v =
      Vᴴ * bodyFrameComplexAxialGroundMatrix m ν side Z U z d u * V := by
  refine Matrix.ext fun l r => ?_
  let Q := bodyFrameComplexAxialChargeMoment m ν side Z U z d (k := k)
  let W (f g : sobolevGraphClosure k) (s : Spins k) (p : Positions k) :=
    (conj (f.val (s, none) p) * g.val (s, none) p) * Q p
  let A (i j : a) (s : Spins k) := ∫ p, W (u i) (u j) s p
  have hEntry (s : Spins k) : (∫ p, W (v l) (v r) s p) =
      ∑ i, ∑ j, conj (V i l) * A i j s * V j r := by
    have hEq : (fun p => W (v l) (v r) s p) =ᵐ[volume]
        (fun p => ∑ i, ∑ j, conj (V i l) * W (u i) (u j) s p * V j r) := by
      filter_upwards [ground_basisCombination_spinValue_ae u (fun i => V i l) (v l) (hV l) s,
        ground_basisCombination_spinValue_ae u (fun j => V j r) (v r) (hV r) s] with p hl hr
      simp only [W, hl, hr, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hInt (i j : a) : Integrable (fun p => conj (V i l) * W (u i) (u j) s p * V j r) := by
      have h : Integrable (W (u i) (u j) s) := by
        simpa only [W, Q, one_mul] using integrable_ground_bodyFrameComplexAxialChargeMoment
          m ν side Z U hk hkN (u i) (u j) (hu i) (hu j) s 1 1 z d
      exact (h.const_mul _).mul_const _
    rw [integral_congr_ae hEq, integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hInt i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ fun j _ => hInt i j]
    simp only [A, integral_mul_const, integral_const_mul]
  change (∑ s, ∫ p, W (v l) (v r) s p) = _
  simp only [hEntry]
  calc
    _ = ∑ i, ∑ j, ∑ s, conj (V i l) * A i j s * V j r := Finset.sum_comm_cycle.symm
    _ = _ := by
      rw [Matrix.mul_assoc]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      change _ = ∑ i, conj (V i l) * ∑ j, (∑ s, A i j s) * V j r
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]

private theorem bodyFrameComplexAxialGroundMatrix_one_at_coordinate {k : ℕ} {a : Type*}
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (hk : 0 < k) (hkN : k ≤ (nuclearFragment m ν side).electrons) (u : a → sobolevGraphClosure k)
    (hu : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k (u j)) (i : Fin 3) :
    bodyFrameComplexAxialGroundMatrix m ν side Z U (fun j => ((Pi.single i (1 : ℝ) : Fin 3 → ℝ) j : ℂ)) 1 u =
      bodyFrameDipoleCartesianGroundMatrix m ν side Z U u i := by
  rw [bodyFrameComplexAxialGroundMatrix_one_eq_dipolePencil m ν side Z U hk hkN u hu,
    bodyFrameDipoleGroundPencil_real_eq_sum]
  simp [Pi.single_apply, ite_smul]

/-- The Cartesian dipole matrix is transported by the same congruence under
an actual change of fragment spinor family. -/
theorem bodyFrameDipoleCartesianGroundMatrix_basisCombination
    {k : ℕ} {a b : Type*} [Fintype a]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : a → sobolevGraphClosure k) (v : b → sobolevGraphClosure k) (V : Matrix a b ℂ)
    (hV : ∀ j, v j = ∑ i, V i j • u i)
    (hk : 0 < k) (hkN : k ≤ (nuclearFragment m ν side).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k (v j)) (i : Fin 3) :
    bodyFrameDipoleCartesianGroundMatrix m ν side Z U v i =
      Vᴴ * bodyFrameDipoleCartesianGroundMatrix m ν side Z U u i * V := by
  have h := bodyFrameComplexAxialGroundMatrix_basisCombination m ν side Z U u v V hV hk hkN hu
    (fun j => ((Pi.single i (1 : ℝ) : Fin 3 → ℝ) j : ℂ)) 1
  rw [bodyFrameComplexAxialGroundMatrix_one_at_coordinate m ν side Z U hk hkN v hv i,
    bodyFrameComplexAxialGroundMatrix_one_at_coordinate m ν side Z U hk hkN u hu i] at h
  exact h

/-- A compression whose range has trivial intersection with the ambient
common kernel excludes zero mixed means when every ambient zero-mean
density is supported in that kernel. -/
theorem no_zero_mixedMomentExpectation_of_zero_support_and_disjoint_range
    {a b ι : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (A : ι → Matrix a a ℂ) (D : ι → Matrix b b ℂ) (V : Matrix a b ℂ)
    (hV : Vᴴ * V = 1) (hD : ∀ i, D i = Vᴴ * A i * V)
    (hSupport : ∀ ρ : Matrix a a ℂ, ρ.PosSemidef → ρ.trace = 1 →
      mixedMomentExpectation A ρ = 0 → ∀ i, A i * ρ = 0)
    (hDisjoint : ∀ x : b → ℂ, (∀ i, A i *ᵥ (V *ᵥ x) = 0) → x = 0) :
    ¬ ∃ σ : Matrix b b ℂ, σ.PosSemidef ∧ σ.trace = 1 ∧ mixedMomentExpectation D σ = 0 := by
  rintro ⟨σ, hσ, hσTrace, hσZero⟩
  let ρ := V * σ * Vᴴ
  have hρ : ρ.PosSemidef := hσ.mul_mul_conjTranspose_same V
  have hρTrace : ρ.trace = 1 := by
    calc
      _ = (Vᴴ * (V * σ)).trace := Matrix.trace_mul_comm _ _
      _ = 1 := by rw [← Matrix.mul_assoc, hV, one_mul, hσTrace]
  have hρZero : mixedMomentExpectation A ρ = 0 := by
    funext i
    have hTrace : (A i * ρ).trace = (D i * σ).trace := by
      calc
        _ = ((A i * V * σ) * Vᴴ).trace := by simp only [ρ, Matrix.mul_assoc]
        _ = (Vᴴ * (A i * V * σ)).trace := Matrix.trace_mul_comm _ _
        _ = _ := by rw [hD]; simp only [Matrix.mul_assoc]
    change ((A i * ρ).trace).re = 0
    rw [hTrace]
    exact congrFun hσZero i
  have hZero (i : ι) : A i * (V * σ) = 0 := by
    calc
      _ = (A i * (V * σ)) * (Vᴴ * V) := by rw [hV, Matrix.mul_one]
      _ = (A i * ρ) * V := by simp only [ρ, Matrix.mul_assoc]
      _ = 0 := by rw [hSupport ρ hρ hρTrace hρZero i, Matrix.zero_mul]
  have hσEq : σ = 0 := by
    refine Matrix.ext fun j k => ?_
    let x (l : b) := σ l k
    have hx (i : ι) : A i *ᵥ (V *ᵥ x) = 0 := by
      funext l
      change (A i * (V * σ)) l k = 0
      rw [hZero i]
      rfl
    exact congrFun (hDisjoint x hx) j
  rw [hσEq, Matrix.trace_zero] at hσTrace
  exact zero_ne_one hσTrace

/-- The actual compressed dipole of a complementary ground family has a
positive definite direction once ambient zero-mean supports are known
to lie in the ambient common kernel. -/
theorem exists_posDef_bodyFrameDipoleGroundPencil_of_ambient_zeroDipole_support
    {k : ℕ} {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : a → sobolevGraphClosure k) (v : b → sobolevGraphClosure k) (V : Matrix a b ℂ)
    (hV : Vᴴ * V = 1) (hFamily : ∀ j, v j = ∑ i, V i j • u i)
    (hk : 0 < k) (hkN : k ≤ (nuclearFragment m ν side).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k (v j)) :
    let A := bodyFrameDipoleCartesianGroundMatrix m ν side Z U u
    (∀ ρ : Matrix a a ℂ, ρ.PosSemidef → ρ.trace = 1 → mixedMomentExpectation A ρ = 0 → ∀ i, A i * ρ = 0) →
    (∀ (x : b → ℂ) (y : a → ℂ), (∀ i, A i *ᵥ y = 0) → star y ⬝ᵥ (V *ᵥ x) = 0) →
    ∃ d : Fin 3 → ℝ, (bodyFrameDipoleGroundPencil m ν side Z U v (fun i => (d i : ℂ))).PosDef := by
  intro A hSupport hOrthogonal
  let D := bodyFrameDipoleCartesianGroundMatrix m ν side Z U v
  have hD (i : Fin 3) : D i = Vᴴ * A i * V :=
    bodyFrameDipoleCartesianGroundMatrix_basisCombination m ν side Z U u v V hFamily hk hkN hu hv i
  have hDisjoint (x : b → ℂ) (hx : ∀ i, A i *ᵥ (V *ᵥ x) = 0) : x = 0 := by
    have hy : V *ᵥ x = 0 := dotProduct_star_self_eq_zero.mp (hOrthogonal x (V *ᵥ x) hx)
    calc
      x = (1 : Matrix b b ℂ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = Vᴴ *ᵥ (V *ᵥ x) := by rw [Matrix.mulVec_mulVec, hV]
      _ = _ := by rw [hy, Matrix.mulVec_zero]
  exact exists_posDef_bodyFrameDipoleGroundPencil_of_no_zero_mixedDipole m ν side Z U v
    (no_zero_mixedMomentExpectation_of_zero_support_and_disjoint_range A D V hV hD hSupport hDisjoint)

set_option maxHeartbeats 2200000 in
/-- In the physical cubic cap step, exclusion of zero from the right mixed
dipole means supplies the required positive definite pencil direction. -/
theorem bodyFrameCapCubicMoment_slices_mem_physical_compressionNext_of_no_zero_mixedDipole
    {n : ℕ} {E a b : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U₁ U₂ : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card))
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNeutral₁ : S.card = (nuclearFragment m ν false).electrons)
    (hNeutral₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (W : Submodule ℂ E) (basis : Module.Basis a ℂ W) (slice : b → W)
    (hZero : ¬ ∃ ρ : Matrix b b ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      mixedMomentExpectation (bodyFrameDipoleCartesianGroundMatrix m ν true Z₂ U₂ v) ρ = 0)
    {C : Set UnitSpatialSphere} (hC : IsOpen C) (hNonempty : C.Nonempty) :
    let ξ (p : a × b) := basis.repr (slice p.2) p.1
    let L (z : Fin 3 → ℂ) (k : ℕ) := bodyFrameComplexAxialGroundMatrix m ν false Z₁ U₁ z k u
    let P (e : UnitSpatialSphere) := bodyFramePhysicalQuarticGroundMatrix m ν Z₁ Z₂ S U₁ U₂ u v e.val
    let M (i j l : Fin 3) := capGroundBasisMatrixLift W basis (bodyFrameSTFCubicGroundMatrix m ν false Z₁ U₁ u i j l)
    (∀ z ∈ complexNullCone, L z 1 = 0 ∧ L z 2 = 0) →
    (∀ e ∈ C, (P e).PosSemidef) → (∀ e ∈ C, (star ξ ⬝ᵥ (P e) *ᵥ ξ).re ≤ 0) →
    ∀ l, (slice l : E) ∈ capCompressionNext W (fun ijk : Fin 3 × Fin 3 × Fin 3 => M ijk.1 ijk.2.1 ijk.2.2) := by
  obtain ⟨d, hd⟩ := exists_posDef_bodyFrameDipoleGroundPencil_of_no_zero_mixedDipole
    m ν true Z₂ U₂ v hZero
  exact bodyFrameCapCubicMoment_slices_mem_physical_compressionNext m ν Z₁ Z₂ S U₁ U₂ u v
    h₁ h₂ hNeutral₁ hNeutral₂ hu hv W basis slice d hd hC hNonempty

end Isomerization
