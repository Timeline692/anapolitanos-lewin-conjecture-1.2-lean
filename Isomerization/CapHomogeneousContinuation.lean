import Isomerization.CapCompressedMomentSupport
import Isomerization.PuncturedSpatialSphere
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open Set MvPolynomial
open scoped Matrix ComplexOrder

noncomputable section
namespace Isomerization

private theorem complexPolynomial_eq_zero_of_real_open
    {ι : Type*} [Fintype ι] {p : MvPolynomial ι ℂ} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hNonempty : U.Nonempty)
    (hZero : ∀ x ∈ U, p.eval (fun i => (x i : ℂ)) = 0) : p = 0 := by
  obtain ⟨x, hx⟩ := hNonempty
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hU x hx
  let S (i : ι) := Complex.ofReal '' Ioo (x i - ε) (x i + ε)
  have hS (i : ι) : (S i).Infinite :=
    (Set.Ioo_infinite (by linarith : x i - ε < x i + ε)).image Complex.ofReal_injective.injOn
  apply MvPolynomial.funext_set S hS
  intro z hz
  choose y hy hyz using fun i => hz i (mem_univ i)
  have heq : z = fun i => (y i : ℂ) := (funext hyz).symm
  have hyU : y ∈ U := hBall ((dist_pi_lt_iff hε).2 fun i => by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith only [(hy i).1], by linarith only [(hy i).2]⟩)
  rw [heq, hZero y hyU, map_zero]

private theorem homogeneous_eval_scale {p : MvPolynomial (Fin 3) ℂ} {n : ℕ}
    (hp : p.IsHomogeneous n) (c : ℂ) (x : Fin 3 → ℂ) :
    p.eval (fun i => c * x i) = c ^ n * p.eval x := by
  have heval (y : Fin 3 → ℂ) : p.eval y =
      ∑ m ∈ p.support, (monomial m (p.coeff m)).eval y := by
    exact (congrArg (MvPolynomial.eval y) p.as_sum).trans (map_sum (MvPolynomial.eval y) _ _)
  rw [heval (fun i => c * x i), heval x, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hDeg : ∑ i, m i = n := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.mp hm)
  have hProd (y : Fin 3 → ℂ) :
      m.prod (fun i e => y i ^ e) = ∏ i : Fin 3, y i ^ m i :=
    Finsupp.prod_fintype m _ (fun _ => pow_zero _)
  simp only [eval_monomial]
  rw [hProd (fun i => c * x i), hProd x]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hDeg]
  ring

/-- A complex homogeneous polynomial is determined by its values on a
nonempty open set of real unit directions. This applies coordinatewise
to compressed matrix coefficients acting on a fixed vector. -/
theorem homogeneousComplexPolynomial_eq_zero_of_open_directions
    {p : MvPolynomial (Fin 3) ℂ} {n : ℕ} (hp : p.IsHomogeneous n)
    {C : Set UnitSpatialSphere} (hC : IsOpen C) (hNonempty : C.Nonempty)
    (hZero : ∀ u ∈ C, p.eval (fun i => (u.val i : ℂ)) = 0) : p = 0 := by
  let D := {x : Spatial | x ≠ 0}
  have hD : IsOpen D := isOpen_ne_fun continuous_id continuous_const
  let direction (x : D) : UnitSpatialSphere := ⟨‖x.val‖⁻¹ • x.val, by
    have hx : 0 < ‖x.val‖ := norm_pos_iff.mpr x.property
    simp only [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hx, inv_mul_cancel₀ hx.ne']⟩
  have hDir : Continuous direction := by
    have hNorm : Continuous (fun x : D => ‖x.val‖) := continuous_subtype_val.norm
    exact ((hNorm.inv₀ fun x => norm_ne_zero_iff.mpr x.property).smul
      continuous_subtype_val).subtype_mk _
  let V : Set Spatial := (Subtype.val : D → Spatial) '' (direction ⁻¹' C)
  have hV : IsOpen V := hD.isOpenMap_subtype_val _ (hC.preimage hDir)
  let U : Set (Fin 3 → ℝ) := (WithLp.toLp 2) ⁻¹' V
  have hU : IsOpen U := hV.preimage (PiLp.continuous_toLp 2 _)
  have hn : U.Nonempty := by
    obtain ⟨u, hu⟩ := hNonempty
    have hNorm : ‖u.val‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using u.property
    have hne : u.val ≠ 0 := fun h => zero_ne_one (by simpa only [h, norm_zero] using hNorm)
    let w : D := ⟨u.val, hne⟩
    have hw : direction w = u := by
      apply Subtype.ext
      change ‖u.val‖⁻¹ • u.val = u.val
      rw [hNorm, inv_one, one_smul]
    refine ⟨WithLp.ofLp u.val, w, ?_, WithLp.toLp_ofLp 2 u.val |>.symm⟩
    change direction w ∈ C
    rwa [hw]
  refine complexPolynomial_eq_zero_of_real_open hU hn fun x hx => ?_
  obtain ⟨w, hw, heq⟩ := hx
  have hRec : ‖w.val‖ • (direction w).val = w.val :=
    smul_inv_smul₀ (norm_ne_zero_iff.mpr w.property) w.val
  have hCoord : (fun i => (x i : ℂ)) =
      fun i => (‖w.val‖ : ℂ) * ((direction w).val i : ℂ) := by
    funext i
    have h := congrArg (fun z : Spatial => z i) (hRec.trans heq)
    change ‖w.val‖ * (direction w).val i = x i at h
    exact_mod_cast h.symm
  rw [hCoord, homogeneous_eval_scale hp, hZero _ hw, mul_zero]

/-- The polynomial action of a homogeneous matrix on a fixed vector is
determined on any open cap of unit real directions. -/
theorem homogeneousMatrix_mulVec_eq_zero_of_open_directions
    {a : Type*} [Fintype a] (K : Matrix a a (MvPolynomial (Fin 3) ℂ)) (n : ℕ)
    (hK : ∀ i j, (K i j).IsHomogeneous n)
    {C : Set UnitSpatialSphere} (hC : IsOpen C) (hNonempty : C.Nonempty)
    (v : a → ℂ)
    (hCap : ∀ u ∈ C, (K.map (MvPolynomial.eval fun i => (u.val i : ℂ))) *ᵥ v = 0) :
    ∀ z : Fin 3 → ℂ, (K.map (MvPolynomial.eval z)) *ᵥ v = 0 := by
  classical
  let P (i : a) := ∑ j, K i j * MvPolynomial.C (v j)
  have hHom (i : a) : (P i).IsHomogeneous n := by
    refine (homogeneousSubmodule (Fin 3) ℂ n).sum_mem fun j _ => ?_
    exact (mem_homogeneousSubmodule _ _).mpr (by
      simpa only [add_zero] using (hK i j).mul (isHomogeneous_C _ (v j)))
  have hEval (i : a) (z : Fin 3 → ℂ) :
      (P i).eval z = ((K.map (MvPolynomial.eval z)) *ᵥ v) i := by
    simp only [P, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, eval_C]
  have hP (i : a) : P i = 0 := by
    refine homogeneousComplexPolynomial_eq_zero_of_open_directions (hHom i) hC hNonempty ?_
    intro u hu
    simp only [hEval, hCap u hu, Pi.zero_apply]
  intro z
  funext i
  simp only [← hEval, hP, map_zero, Pi.zero_apply]

/-- Cap positivity and nonpositive expectation force the coefficient
to annihilate the given vector on every complex direction. -/
theorem cap_homogeneous_mulVec_eq_zero
    {a : Type*} [Fintype a] (K : Matrix a a (MvPolynomial (Fin 3) ℂ)) (n : ℕ)
    (hK : ∀ i j, (K i j).IsHomogeneous n)
    {C : Set UnitSpatialSphere} (hC : IsOpen C) (hNonempty : C.Nonempty)
    (v : a → ℂ)
    (hPos : ∀ u ∈ C, (K.map (MvPolynomial.eval fun i => (u.val i : ℂ))).PosSemidef)
    (hExp : ∀ u ∈ C, (star v ⬝ᵥ (K.map (MvPolynomial.eval fun i => (u.val i : ℂ))) *ᵥ v).re ≤ 0) :
    ∀ z : Fin 3 → ℂ, (K.map (MvPolynomial.eval z)) *ᵥ v = 0 :=
  homogeneousMatrix_mulVec_eq_zero_of_open_directions K n hK hC hNonempty v
    (fun u hu => cap_mulVec_eq_zero_of_re_expectation_zero _ v (hPos u hu)
      (le_antisymm (hExp u hu) ((hPos u hu).re_dotProduct_nonneg v)))

/-- A zero real trace pairing on the cap forces annihilation of the
positive reference matrix's range on all complex directions. -/
theorem cap_homogeneous_mul_eq_zero_of_re_trace_eq_zero
    {a : Type*} [Fintype a] (K : Matrix a a (MvPolynomial (Fin 3) ℂ)) (n : ℕ)
    (hK : ∀ i j, (K i j).IsHomogeneous n)
    {C : Set UnitSpatialSphere} (hC : IsOpen C) (hNonempty : C.Nonempty)
    (T : Matrix a a ℂ) (hT : T.PosSemidef)
    (hPos : ∀ u ∈ C, (K.map (MvPolynomial.eval fun i => (u.val i : ℂ))).PosSemidef)
    (hTrace : ∀ u ∈ C, ((K.map (MvPolynomial.eval fun i => (u.val i : ℂ))) * T).trace.re = 0) :
    ∀ z : Fin 3 → ℂ, (K.map (MvPolynomial.eval z)) * T = 0 := by
  have hCap (u) (hu : u ∈ C) := psd_mul_eq_zero_of_re_trace_mul_eq_zero
    _ T (hPos u hu) hT (hTrace u hu)
  intro z
  ext i j
  exact congrFun (homogeneousMatrix_mulVec_eq_zero_of_open_directions K n hK hC hNonempty
    (fun k => T k j)
    (fun u hu => funext fun k => congrFun (congrFun (hCap u hu) k) j) z) i

end Isomerization
