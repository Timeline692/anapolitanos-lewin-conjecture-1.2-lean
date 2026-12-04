import Isomerization.NeutralSmoothContactEnsemble
import Isomerization.OccupationSupportedProduct

open Filter MeasureTheory Set
open scoped ContDiff

set_option warningAsError true
noncomputable section
namespace Isomerization

/-- Transport membership in a translated canonical ground span across an
exact equality of electron counts. -/
theorem castFermionAmbientL2_mem_translatedGroundSpan {n n' : ℕ} (h : n = n')
    (m : Molecule) (Z : Configuration m) (c : Spatial)
    (hb : FragmentBindingCondition m Z n) (hb' : FragmentBindingCondition m Z n')
    (u : FermionAmbientL2 n)
    (hu : u ∈ Submodule.span ℂ (Set.range (fun i => (translateFermionL2 n c
      (formEmbedding n (coulombGroundBasisFormOfBinding m Z hb i))).val))) :
    castFermionAmbientL2 h u ∈ Submodule.span ℂ (Set.range (fun i => (translateFermionL2 n' c
      (formEmbedding n' (coulombGroundBasisFormOfBinding m Z hb' i))).val)) := by
  cases h
  exact hu

set_option maxHeartbeats 4900000 in
/-- A literal correlated raw product has the corresponding exact ambient
tensor realization. Its left factor need only have fine-cell antisymmetry,
so no whole-old-pair fermionic property is assumed here. -/
theorem smoothSpinorAmbientL2_clusterProduct_eq_ambientProduct {n : ℕ} (S : Finset (Fin n))
    (u : Spinor S.card) (v : Spinor (n - S.card))
    (hu : ∀ s, ContDiff ℝ ∞ (u s) ∧ HasCompactSupport (u s))
    (hv : ∀ t, ContDiff ℝ ∞ (v t) ∧ HasCompactSupport (v t)) :
    smoothSpinorAmbientL2 (clusterProduct S u v) (clusterProduct_smooth_compact S hu hv) =
      spinorAmbientProduct S (smoothSpinorAmbientL2 u hu) (smoothSpinorAmbientL2 v hv) := by
  let U := smoothSpinorAmbientL2 u hu
  let V := smoothSpinorAmbientL2 v hv
  let F := electronicClusterFinSplit S
  have hF := (measurePreserving_electronicClusterFinSplit S).quasiMeasurePreserving
  have hLeft := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Positions S.card)))
    (ν := (volume : Measure (Positions (n - S.card))))).comp hF
  have hRight := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Positions S.card)))
    (ν := (volume : Measure (Positions (n - S.card))))).comp hF
  apply PiLp.ext
  intro s
  apply Lp.ext
  let t := electronicClusterSpinSplit S s
  filter_upwards [smoothSpinorAmbientL2_ae _ (clusterProduct_smooth_compact S hu hv) s,
    spinorAmbientProduct_ae S U V s,
    hLeft.ae (smoothSpinorAmbientL2_ae u hu t.1),
    hRight.ae (smoothSpinorAmbientL2_ae v hv t.2)] with x hx hP hU hV
  rw [hx, hP]
  change u t.1 (F x).1 * v t.2 (F x).2 = U t.1 (F x).1 * V t.2 (F x).2
  exact congrArg₂ (· * ·) hU.symm hV.symm

end Isomerization
