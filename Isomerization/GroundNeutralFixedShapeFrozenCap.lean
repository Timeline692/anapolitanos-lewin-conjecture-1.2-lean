import Isomerization.FrozenHarmonicExteriorCap
import Isomerization.GroundNeutralJointRayleighContinuity
import Isomerization.GroundNeutralBufferedEntry
import Isomerization.GroundNeutralHomogeneousProfile
import Isomerization.GroundOrientedBufferedTrial
import Isomerization.NeutralMolecularExpansion
import Isomerization.GroundMixedAxialReferenceSelection
import Isomerization.NeutralGroundDispersionPositive
import Isomerization.GroundDispersionUniformRotations
import Isomerization.TwoClusterRelativeBufferedDescent
import Isomerization.BoundedApproximateMinimax

open Filter MeasureTheory Metric Set
open scoped BigOperators InnerProductSpace Matrix Topology

noncomputable section
namespace Isomerization

set_option warningAsError true

open private rotateConfiguration_one rotateClosedForm_one
  from Isomerization.GroundMixedOctupoleQuadrupoleConnectivity in
open private isOpen_injective_nuclear_positions from Isomerization.BoundedApproximateMinimax in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 22500000 in
/-- Distant strict entries give a frozen cap in the canonical complete
bases of the selected neutral assignment and its supplied expansion. -/
theorem exists_groundNeutral_fixedShape_frozenCap_of_distant_entries_for_assignment
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (hν : Function.Surjective ν) (hn : 0 < m.electrons)
    (Z : ∀ a, Configuration (nuclearFragment m ν a))
    (hNuc₁ : 0 < (nuclearFragment m ν false).nuclei)
    (hNuc₂ : 0 < (nuclearFragment m ν true).nuclei)
    (hStrict : ∀ p : ElectronAllocation Bool m.electrons, p ≠ neutralFragmentAllocation m ν →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (nuclearFragment m ν a).electrons) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (p.val a))
    (σ : Fin m.electrons → Bool)
    (hσ : clusterAssignmentAllocation σ = neutralFragmentAllocation m ν)
    (h₁ : (electronicRegionIndices (some ∘ σ) false).card = (nuclearFragment m ν false).electrons)
    (h₂ : m.electrons - (electronicRegionIndices (some ∘ σ) false).card =
      (nuclearFragment m ν true).electrons) :
    let S := electronicRegionIndices (some ∘ σ) false
    let m₁ := nuclearFragment m ν false
    let m₂ := nuclearFragment m ν true
    let hb₁ := fragmentBindingCondition_of_le_charge m₁ (Z false) h₁.le
    let hb₂ := fragmentBindingCondition_of_le_charge m₂ (Z true) h₂.le
    let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ (Z false) S.card))
    let J := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ (Z true) (m.electrons - S.card)))
    let u (ij : I × J) := coulombGroundBasisFormOfBinding m₁ (Z false) hb₁ ij.1
    let v (ij : I × J) := coulombGroundBasisFormOfBinding m₂ (Z true) hb₂ ij.2
    ∀ (D : (Bool → Spatial) → {e : Spatial // ‖e‖ = 1} → EuclideanSpace ℂ (I × J) → ℂ)
      (C r₀ : ℝ),
      AssignmentNeutralDispersionModel m ν σ (Z false) (Z true) h₁.le h₂.le u v D →
      AssignmentNeutralExpansionBound m ν σ (Z false) (Z true) u v D
        (fun W _ _ => groundEnergy m W) C r₀ →
      ∀ (L : ℝ) (Y : Spatial → Configuration m), ContinuousOn Y {y | L < ‖y‖} →
        (∀ y, L < ‖y‖ → ∀ a, nuclearFragmentConfiguration m (Y y) ν a =
          translate (nuclearFragment m ν a) (twoClusterRelativeCentre y a) (Z a)) →
        ∀ (entrance : ℕ → Configuration m) (initial : ℕ → Spatial),
          Tendsto (fun j => ‖initial j‖) atTop atTop →
          let E := fragmentThreshold (nuclearFragment m ν) Z m.electrons
          (∀ j, JoinedIn {W | groundEnergy m W < E} (entrance j) (Y (initial j))) →
          ∃ (a : Configuration m) (z : EuclideanSpace ℂ (I × J)) (seq : ℕ → ℕ),
            groundEnergy m a < E ∧ ‖z‖ = 1 ∧ StrictMono seq ∧
            (∀ j, JoinedIn {W | groundEnergy m W < E} a (entrance (seq j))) ∧
            ∃ δ > 0, ∃ T ≥ max L 1, ∃ U : Set UnitSpatialSphere,
              IsOpen U ∧ IsPathConnected U ∧ ∀ r > T, ∀ e : UnitSpatialSphere, e ∈ U →
                (let d : {x : Spatial // ‖x‖ = 1} :=
                  ⟨e.val, mem_sphere_zero_iff_norm.mp e.property⟩
                 assignmentNeutralRayleighValue m ν (Z false) (Z true) S u v e.val r
                   (D (fun _ => 0) d) z + C * r⁻¹ ^ 7 ≤ -(δ / r ^ (6 : ℕ))) ∧
                JoinedIn {W | groundEnergy m W < E} a (Y (r • e.val)) := by
  intro S m₁ m₂ hb₁ hb₂ I J u v D C r₀ hD hBound L Y hY hShape entrance initial hInitial E hOriginalJoin
  classical
  obtain ⟨κ, hκ, kStart, entry, hFar, hGain, hMargin⟩ :=
    exists_twoCluster_relative_buffered_sequence m ν hν hn Z L Y hShape E initial hInitial
      (fun j => (hOriginalJoin j).target_mem)
  let originalIndex (j : ℕ) := kStart + j
  have hIndex : StrictMono originalIndex := fun _ _ h => Nat.add_lt_add_left h kStart
  have hJoin (j : ℕ) : JoinedIn {W | groundEnergy m W < E}
      (entrance (originalIndex j)) (Y (entry j)) :=
    (hOriginalJoin (originalIndex j)).trans (hGain j)
  let W := EuclideanSpace ℂ (I × J)
  let K := {z : W // ‖z‖ = 1}
  let H := FermionAmbientL2 m.electrons
  let Dir := {e : Spatial // ‖e‖ = 1}
  let c₀ : Bool → Spatial := fun _ => 0
  letI : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  have hSphere : {z : W | ‖z‖ = 1} = sphere (0 : W) 1 := by ext; exact mem_sphere_zero_iff_norm.symm
  have hCompactK : IsCompact {z : W | ‖z‖ = 1} := by rw [hSphere]; exact isCompact_sphere _ _
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hCompactK
  have hn₁ : 0 < S.card := h₁.symm ▸ nuclearFragment_electrons_pos_of_nuclei_pos m ν false hNuc₁
  have hn₂ : 0 < m.electrons - S.card := h₂.symm ▸ nuclearFragment_electrons_pos_of_nuclei_pos m ν true hNuc₂
  have hu (l : I × J) : IsClosedFragmentGroundMinimizer m₁ (Z false) S.card (u l) :=
    isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₁ (Z false) hb₁ l.1
  have hv (l : I × J) : IsClosedFragmentGroundMinimizer m₂ (Z true) (m.electrons - S.card) (v l) :=
    isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₂ (Z true) hb₂ l.2
  have hCoords : AssignmentZeroCentreGroundCoordinates m ν σ (Z false) (Z true) h₁.le h₂.le u v :=
    exists_assignmentGroundBasisCoordinates σ m₁ (Z false) m₂ (Z true) c₀ hb₁ hb₂
      (fragmentBindingCondition_of_le_charge m₁ _ h₁.le) (fragmentBindingCondition_of_le_charge m₂ _ h₂.le)
  obtain ⟨i₀⟩ := nonempty_coulombGroundBasisIndices_of_binding m₁ (Z false) hb₁
  obtain ⟨j₀⟩ := nonempty_coulombGroundBasisIndices_of_binding m₂ (Z true) hb₂
  let z₀ : W := EuclideanSpace.single (i₀, j₀) 1
  have hz₀ : ‖z₀‖ = 1 := (EuclideanSpace.norm_single (i₀, j₀) (1 : ℂ)).trans norm_one
  let e₀ : Dir := ⟨dipoleDirectionAxis 0, norm_dipoleDirectionAxis 0⟩
  have hDirSphere : {e : Spatial | ‖e‖ = 1} = sphere (0 : Spatial) 1 := by ext; exact mem_sphere_zero_iff_norm.symm
  have hCompactDir : IsCompact {e : Spatial | ‖e‖ = 1} := by rw [hDirSphere]; exact isCompact_sphere _ _
  letI : CompactSpace Dir := isCompact_iff_compactSpace.mp hCompactDir
  letI : Nonempty (Dir × K) := ⟨e₀, ⟨z₀, hz₀⟩⟩
  have hDcont := hD.continuous_direction_coefficients c₀
  have hDC : Continuous (fun s : Dir × K => (D c₀ s.1 s.2.val).re) :=
    Complex.continuous_re.comp (hDcont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨b, hb, hLower⟩ := Spectral.positive_lower_bound_on_compact (isCompact_univ : IsCompact (univ : Set (Dir × K)))
    Set.univ_nonempty hDC.continuousOn (fun p _ => hD.pos_of_nonzero hCoords hn₁ hn₂ c₀ p.1 p.2.val
      (norm_ne_zero_iff.mp (by rw [p.2.property]; exact one_ne_zero)))
  obtain ⟨A, B, hA, hVal⟩ := hD.exists_harmonicDispersionCoefficients
  let P (z : K) := bodyFrameGroundExteriorPermanent m ν (Z false) (Z true) S 1 1 u v z.val
  let Q (z : K) := dipoleDirectionQuadratic (A z.val) (B z.val)
  let Zfield (z : K) := exteriorQuadraticDispersionField (Q z)
  let β := min (κ / 2) (b / 2)
  have hβ : 0 < β := lt_min (half_pos hκ) (half_pos hb)
  have hβκ : β < κ := (min_le_left _ _).trans_lt (half_lt_self hκ)
  have hβb : 30 * β < 18 * b := by
    have hβ' : β ≤ b / 2 := min_le_right _ _
    linarith only [hβ', hb]
  let R := max L (max r₀ (2 * C / (κ - β) + 1))
  have hRL : L ≤ R := le_max_left _ _
  have hR₀ : r₀ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR : 1 ≤ R := hBound.2.1.trans hR₀
  have hUnitLower (z : K) (e : UnitSpatialSphere) : b ≤ ‖Q z e.val‖ ^ (2 : ℕ) := by
    let e' : Dir := ⟨e.val, mem_sphere_zero_iff_norm.mp e.property⟩
    have h := hLower (e', z) (mem_univ _)
    simpa only [hVal, Complex.ofReal_re, Q] using h
  have hHom (z : K) (x : Spatial) (t : ℝ) (_ : 0 < t) : Q z (t • x) = t ^ (2 : ℕ) • Q z x :=
    dipoleDirectionQuadratic_smul (A z.val) (B z.val) x t
  let Trial (zy : K × Spatial) := bufferedExteriorTrial (P zy.1) (Zfield zy.1) C 0 zy.2
  have hRay (z : K) (c : Bool → Spatial) (e : Dir) {r : ℝ} (hr : 0 < r) :
      assignmentNeutralRayleighValue m ν (Z false) (Z true) S u v e.val r (D c e) z.val + C * r⁻¹ ^ 7 =
        Trial (z, r • e.val) := by
    have hNorm : ‖r • e.val‖ = r := by rw [norm_smul, e.property, mul_one, Real.norm_of_nonneg hr.le]
    have hx : r • e.val ≠ 0 := norm_pos_iff.mp (hNorm.symm ▸ hr)
    have hUnit : r⁻¹ • (r • e.val) = e.val := by
      rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    have hDisp : (D c e z.val).re = r ^ (6 : ℕ) * ‖Zfield z (r • e.val)‖ ^ 2 := by
      have h := exteriorQuadraticDispersionField_scaled_norm_sq (Q z) (hHom z) hx
      rw [hNorm, hUnit] at h
      simpa only [hVal, Complex.ofReal_re, Zfield, exteriorQuadraticDispersionField, e.property,
        one_zpow, one_smul, Q] using h.symm
    simpa only [rotateConfiguration_one, rotateClosedForm_one] using
      assignmentNeutralRayleigh_with_error_eq_bufferedExteriorTrial m ν (Z false) (Z true) S 1 1 u v z.val
        hn₁ hn₂ h₁.le h₂.le hu hv (Zfield z) e.property hr C (D c e) hDisp
  let dir (y : Spatial) : Dir := if h : y ≠ 0 then dispersionSeparationDirection y h else e₀
  have hDir (y : Spatial) (hy : 0 < ‖y‖) : (dir y).val = ‖y‖⁻¹ • y := by
    simp only [dir, dif_pos (norm_pos_iff.mp hy), dispersionSeparationDirection]
  have hRec (y : Spatial) (hy : 0 < ‖y‖) : ‖y‖ • (dir y).val = y := by
    rw [hDir y hy, smul_inv_smul₀ hy.ne']
  have hThreshold := fragmentThreshold_eq_neutral_referenceEnergy m ν Z σ hσ hStrict
  have hEq : E = fullProductGroundEnergy m₁ (Z false) m₂ (Z true) S := hThreshold
  have hUpper (p : K × Spatial) (hp : R < ‖p.2‖) : groundEnergy m (Y p.2) - E ≤ Trial p := by
    have hrPos : 0 < ‖p.2‖ := zero_lt_one.trans (hR.trans_lt hp)
    let c := twoClusterRelativeCentre p.2
    have hC : c true - c false = ‖p.2‖ • (dir p.2).val := by
      rw [hRec p.2 hrPos]
      simp [c, twoClusterRelativeCentre]
    have hSh := hShape p.2 (hRL.trans_lt hp)
    have h := hBound.fixed_unit_rayleigh_upper hD hn₁ hn₂ hu hv (Y p.2) c (dir p.2) ‖p.2‖
      (hR₀.trans hp.le) hC (hSh false) (hSh true) p.1.val p.1.property
    rw [hRay _ c _ hrPos, hRec p.2 hrPos] at h
    simpa only [hEq] using h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hFar.eventually (Ioi_mem_atTop R))
  let shift (l : ℕ) := N + l
  have hShift : StrictMono shift := fun _ _ h => Nat.add_lt_add_left h N
  have hFar' (l : ℕ) : R < ‖entry (shift l)‖ := hN (shift l) (Nat.le_add_right N l)
  have hUnit (l : ℕ) : ∃ z : K, Trial (z, entry (shift l)) + β / ‖entry (shift l)‖ ^ (6 : ℕ) < 0 := by
    let y := entry (shift l)
    let c := twoClusterRelativeCentre y
    have hy : R < ‖y‖ := hFar' l
    have hyPos : 0 < ‖y‖ := zero_lt_one.trans (hR.trans_lt hy)
    have hSep : c true - c false = ‖y‖ • (dir y).val := by
      rw [hRec y hyPos]
      simp [c, twoClusterRelativeCentre]
    have hSh := hShape y (hRL.trans_lt hy)
    obtain ⟨z, hz, _, hzTrial⟩ := hBound.exists_unit_buffered_entry_of_energy_margin hD hn₁ hn₂ hu hv
      (Y y) c (dir y) ‖y‖ ((le_max_right L _).trans hy.le) hβκ hSep (hSh false) (hSh true) z₀ hz₀
      (by simpa only [hEq] using hMargin (shift l))
    change (assignmentNeutralRayleighValue m ν (Z false) (Z true) S u v (dir y).val ‖y‖
      (D c (dir y)) z + C * ‖y‖⁻¹ ^ 7) + β / ‖y‖ ^ (6 : ℕ) < 0 at hzTrial
    rw [hRay (⟨z, hz⟩ : K) c (dir y) hyPos, hRec y hyPos] at hzTrial
    exact ⟨⟨z, hz⟩, hzTrial⟩
  choose state hEntry using hUnit
  let base := Y (entry (shift 0))
  let cBase := twoClusterRelativeCentre (entry (shift 0))
  have hBase := hShape (entry (shift 0)) (hRL.trans_lt (hFar' 0))
  let Acoeff (j : Fin 4) (p : Dir × W) : ℝ :=
    neutralRayleighCoefficient m ν (Z false) (Z true) S u v p.1.val p.2 (D c₀ p.1 p.2) j
  have hACont (j) : Continuous (Acoeff j) := by
    have hM := continuous_bodyFrameMultipoleMatrixCoefficient_real_diagonal_joint
      m base ν σ (Z false) (Z true) cBase (hBase false) (hBase true) hn₁ hn₂ h₁.le h₂.le u v hu hv j.succ.succ
    refine hM.sub ?_
    by_cases hj : j = 3
    · simpa only [hj, if_true] using Complex.continuous_re.comp hDcont
    · simpa only [hj, if_false] using (continuous_const : Continuous (fun _ : Dir × W => (0 : ℝ)))
  have hTrialCont : ContinuousOn Trial {p : K × Spatial | R < ‖p.2‖} := by
    let domain := {p : K × Spatial | R < ‖p.2‖}
    have hPos (p : K × Spatial) (hp : p ∈ domain) : 0 < ‖p.2‖ :=
      zero_lt_one.trans (hR.trans_lt hp)
    have hDirCont : ContinuousOn (fun p : K × Spatial => dir p.2) domain := by
      rw [continuousOn_iff_continuous_restrict]
      have hYc : Continuous (fun p : domain => p.val.2) := continuous_snd.comp continuous_subtype_val
      have hNormInv := hYc.norm.inv₀ (fun p => (hPos p.val p.property).ne')
      refine ((hNormInv.smul hYc).subtype_mk (fun p => ?_)).congr ?_
      · simpa only [hDir p.val.2 (hPos p.val p.property)] using (dir p.val.2).property
      · intro p
        exact Subtype.ext (hDir p.val.2 (hPos p.val p.property)).symm
    have hPair : ContinuousOn (fun p : K × Spatial => (dir p.2, p.1.val)) domain :=
      hDirCont.prodMk (continuous_subtype_val.comp continuous_fst).continuousOn
    have hNorm : ContinuousOn (fun p : K × Spatial => ‖p.2‖) domain :=
      (continuous_norm.comp continuous_snd).continuousOn
    have hFormula (p : K × Spatial) (hp : p ∈ domain) :
        Trial p = (∑ j : Fin 4, Acoeff j (dir p.2, p.1.val) / ‖p.2‖ ^ (j.val + 3)) + C / ‖p.2‖ ^ 7 := by
      have h := hRay p.1 c₀ (dir p.2) (hPos p hp)
      rw [hRec p.2 (hPos p hp)] at h
      rw [← h]
      exact assignmentNeutralRayleigh_with_error_eq_inverse_power_series m ν (Z false) (Z true) S u v
        (dir p.2).val ‖p.2‖ C p.1.val (D c₀ (dir p.2) p.1.val)
    refine ((continuousOn_finset_sum _ (fun j _ => ((hACont j).continuousOn.comp hPair (fun _ _ => mem_univ _)).div
      (hNorm.pow _) (fun p hp => pow_ne_zero _ (hPos p hp).ne'))).add
      (continuousOn_const.div (hNorm.pow _) (fun p hp => pow_ne_zero _ (hPos p hp).ne'))).congr hFormula
  have hProfile (z : K) :
      ∃ (F : UnitSpatialSphere → ℝ) (C₁ : ℝ) (k : ℕ),
        Continuous F ∧ 1 ≤ k ∧ k ≤ 6 ∧
        (k = 6 ∨ ∃ (p₀ : MvPolynomial (Fin 3) ℝ) (n : ℕ), p₀ ≠ 0 ∧ p₀.IsHomogeneous n ∧
          ∀ e : UnitSpatialSphere, F e = p₀.eval (fun i => e.val i)) ∧
        ∀ r, R + 1 ≤ r → ∀ e : UnitSpatialSphere, |r ^ k * Trial (z, r • e.val) - F e| ≤ C₁ / r := by
    let f (e : UnitSpatialSphere) := D c₀ ⟨e.val, mem_sphere_zero_iff_norm.mp e.property⟩ z.val
    have hf : Continuous (fun e => (f e).re) :=
      Complex.continuous_re.comp (hDcont.comp ((continuous_subtype_val.subtype_mk _).prodMk continuous_const))
    obtain ⟨F, C₁, k, hF, hk₁, hk₂, hKind, hApprox⟩ :=
      exists_rotatedNeutralRayleigh_homogeneous_profile m ν (Z false) (Z true) S 1 1 u v hn₁ hn₂ h₁.le h₂.le hu hv z.val f C hf
    refine ⟨F, C₁, k, hF, hk₁, hk₂, hKind, fun r hr e => ?_⟩
    have hr₁ : 1 ≤ r := (hR.trans (le_add_of_nonneg_right zero_le_one)).trans hr
    let e' : Dir := ⟨e.val, mem_sphere_zero_iff_norm.mp e.property⟩
    rw [← hRay z c₀ e' (zero_lt_one.trans_le hr₁)]
    simpa only [rotateConfiguration_one, rotateClosedForm_one] using hApprox r hr₁ e
  letI : LocPathConnectedSpace (Configuration m) := (isOpen_injective_nuclear_positions m).locPathConnectedSpace
  obtain ⟨a, ha, z, seq, hSeq, _, hJoined, δ, hδ, T, hT, U, hU, hConn, hCap⟩ :=
    exists_frozen_harmonic_capCylinder_of_distant_entries
      (fun p : K × Spatial => Y p.2) (groundEnergy_continuous m) E P Q C β b R
      hβ hβb (fun z => contDiffOn_bodyFrameGroundExteriorPermanent m ν (Z false) (Z true) S 1 1 u v z.val)
      (fun z _ hx => trace_bodyFrameGroundExteriorPermanent_zero m ν (Z false) (Z true) S 1 1 u v z.val
        hn₁ hn₂ h₁.le h₂.le hu hv hx)
      (fun z => (contDiff_dipoleDirectionQuadratic (A z.val) (B z.val)).contDiffOn) hHom
      (fun z x _ => laplacian_dipoleDirectionQuadratic_ambient (A z.val) (B z.val) (hA z.val) x)
      hUnitLower (hY.comp continuous_snd.continuousOn (fun _ hp => hRL.trans_lt hp))
      state (entrance ∘ originalIndex ∘ shift) (entry ∘ shift) (hFar.comp hShift.tendsto_atTop)
      (fun j => hJoin (shift j)) hTrialCont hUpper hProfile hEntry
  have hTL : max L 1 ≤ T :=
    (max_le_max_right _ (hRL.trans (le_add_of_nonneg_right zero_le_one))).trans hT
  refine ⟨a, z.val, originalIndex ∘ shift ∘ seq, ha, z.property, hIndex.comp (hShift.comp hSeq), hJoined,
    δ, hδ, T, hTL, U, hU, hConn, fun r hr e he => ?_⟩
  have hrPos : 0 < r := zero_lt_one.trans ((le_max_right L 1).trans_lt (hTL.trans_lt hr))
  let e' : Dir := ⟨e.val, mem_sphere_zero_iff_norm.mp e.property⟩
  exact ⟨(hRay z c₀ e' hrPos).trans_le (hCap r hr e he).1, (hCap r hr e he).2⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22500000 in
/-- Distant strict entries give a physical component and one normalized
ground-product vector whose exact seventh-order Rayleigh envelope binds
on an exterior cap. -/
theorem exists_groundNeutral_fixedShape_frozenCap_of_distant_entries
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (hν : Function.Surjective ν) (hn : 0 < m.electrons)
    (Z : ∀ a, Configuration (nuclearFragment m ν a))
    (hNuc₁ : 0 < (nuclearFragment m ν false).nuclei)
    (hNuc₂ : 0 < (nuclearFragment m ν true).nuclei)
    (hStrict : ∀ p : ElectronAllocation Bool m.electrons, p ≠ neutralFragmentAllocation m ν →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (nuclearFragment m ν a).electrons) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (p.val a))
    (L : ℝ) (Y : Spatial → Configuration m) (hY : ContinuousOn Y {y | L < ‖y‖})
    (hShape : ∀ y, L < ‖y‖ → ∀ a, nuclearFragmentConfiguration m (Y y) ν a =
      translate (nuclearFragment m ν a) (twoClusterRelativeCentre y a) (Z a))
    (entrance : ℕ → Configuration m) (initial : ℕ → Spatial)
    (hInitial : Tendsto (fun j => ‖initial j‖) atTop atTop) :
    let E := fragmentThreshold (nuclearFragment m ν) Z m.electrons
    (∀ j, JoinedIn {W | groundEnergy m W < E} (entrance j) (Y (initial j))) →
    ∃ σ : Fin m.electrons → Bool, clusterAssignmentAllocation σ = neutralFragmentAllocation m ν ∧
      let S := electronicRegionIndices (some ∘ σ) false
      let m₁ := nuclearFragment m ν false
      let m₂ := nuclearFragment m ν true
      ∃ (h₁ : S.card = m₁.electrons) (h₂ : m.electrons - S.card = m₂.electrons),
        let hb₁ := fragmentBindingCondition_of_le_charge m₁ (Z false) h₁.le
        let hb₂ := fragmentBindingCondition_of_le_charge m₂ (Z true) h₂.le
        let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ (Z false) S.card))
        let J := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ (Z true) (m.electrons - S.card)))
        let u (ij : I × J) := coulombGroundBasisFormOfBinding m₁ (Z false) hb₁ ij.1
        let v (ij : I × J) := coulombGroundBasisFormOfBinding m₂ (Z true) hb₂ ij.2
        ∃ (dispersion : (Bool → Spatial) → {e : Spatial // ‖e‖ = 1} → EuclideanSpace ℂ (I × J) → ℂ)
          (C r₀ : ℝ),
          AssignmentNeutralDispersionModel m ν σ (Z false) (Z true) h₁.le h₂.le u v dispersion ∧
          AssignmentNeutralExpansionBound m ν σ (Z false) (Z true) u v dispersion
            (fun W _ _ => groundEnergy m W) C r₀ ∧
          ∃ (a : Configuration m) (z : EuclideanSpace ℂ (I × J)) (seq : ℕ → ℕ),
            groundEnergy m a < E ∧ ‖z‖ = 1 ∧ StrictMono seq ∧
            (∀ j, JoinedIn {W | groundEnergy m W < E} a (entrance (seq j))) ∧
            ∃ δ > 0, ∃ T ≥ max L 1, ∃ U : Set UnitSpatialSphere,
              IsOpen U ∧ IsPathConnected U ∧ ∀ r > T, ∀ e : UnitSpatialSphere, e ∈ U →
                (let d : {x : Spatial // ‖x‖ = 1} :=
                  ⟨e.val, mem_sphere_zero_iff_norm.mp e.property⟩
                 assignmentNeutralRayleighValue m ν (Z false) (Z true) S u v e.val r
                   (dispersion (fun _ => 0) d) z + C * r⁻¹ ^ 7 ≤ -(δ / r ^ (6 : ℕ))) ∧
                JoinedIn {W | groundEnergy m W < E} a (Y (r • e.val)) := by
  intro E hOriginalJoin
  obtain ⟨σ, hσ, h₁, h₂, D, hD, C, r₀, hBound⟩ :=
    exists_neutralMolecular_sixthOrder_expansion m ν Z hNuc₁ hNuc₂ hStrict
  exact ⟨σ, hσ, h₁, h₂, D, C, r₀, hD, hBound,
    exists_groundNeutral_fixedShape_frozenCap_of_distant_entries_for_assignment
      m ν hν hn Z hNuc₁ hNuc₂ hStrict σ hσ h₁ h₂ D C r₀ hD hBound L Y hY hShape entrance initial hInitial
      hOriginalJoin⟩

end Isomerization
