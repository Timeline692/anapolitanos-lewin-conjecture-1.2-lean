import Isomerization.AngularEigenvalueStrictComparison
import Isomerization.AngularWronskianConstancy
import Isomerization.AngularSO3ZeroMeasure
import Isomerization.SpatialSO3Topology

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization.SpatialSO3

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Frames" => SpatialSO3 × SpatialSO3

local instance : IsTopologicalGroup SpatialSO3 where
  continuous_mul := continuous_multiplication
  continuous_inv := continuous_inverse

set_option maxHeartbeats 1500000 in
/-- On the positive entrance component of an analytic angular eigenfunction,
a reference at least as high in the spectrum has a strict negative point,
unless the eigenvalues agree and the two physical coefficients are globally
negative multiples. -/
theorem exists_joinedIn_commonNegative_or_negativeProportional
    [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3]
    (ν : Measure Frames) [IsFiniteMeasure ν] [ν.IsMulLeftInvariant] [ν.IsOpenPosMeasure]
    {u p : Frames → ℝ} {eigenvalueU eigenvalueP : ℝ} (hOrder : eigenvalueU ≤ eigenvalueP)
    (hu : AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight eigenvalueU u)
    (hp : AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight eigenvalueP p)
    (hNodal : ∀ᵐ W ∂ν, p W ≠ 0)
    (U P : M × M → ℝ) (hU : AnalyticOnNhd ℝ U univ) (hP : AnalyticOnNhd ℝ P univ)
    (hUeq : ∀ W : Frames, u W = U (W.1.val, W.2.val))
    (hPeq : ∀ W : Frames, p W = P (W.1.val, W.2.val))
    (a : Frames) (ha : 0 < u a) :
    (∃ W : Frames, JoinedIn {x | 0 < u x} a W ∧ p W < 0) ∨
      (eigenvalueU = eigenvalueP ∧ ∃ c : ℝ, c < 0 ∧ ∀ W : Frames, -u W = c * p W) := by
  classical
  letI : SecondCountableTopology SpatialSO3 := secondCountableTopology_spatialSO3
  by_cases hCommon : ∃ W : Frames, JoinedIn {x | 0 < u x} a W ∧ p W < 0
  · exact Or.inl hCommon
  · right
    let C := pathComponentIn {x | 0 < u x} a
    have hC : IsOpen C := (isOpen_lt continuous_const hu.continuous_f).pathComponentIn a
    have haC : a ∈ C := mem_pathComponentIn_self ha
    have hNonneg (x : Frames) (hx : x ∈ C) : 0 ≤ p x :=
      le_of_not_gt fun hNeg => hCommon ⟨x, hx, hNeg⟩
    obtain ⟨hReverse, hWr⟩ := haar_nodal_eigenvalueComparison_of_nonnegative_ae_nonzero ν
      quadrupoleAngularFlow quadrupoleAngularWeight (fun k => (quadrupoleAngularWeight_pos k).le)
      continuous_quadrupoleAngularFlow quadrupoleAngularFlow_zero quadrupoleAngularFlow_add
      hu hp hNodal a ha hNonneg
    have hEqual : eigenvalueP = eigenvalueU := le_antisymm hReverse hOrder
    refine ⟨hEqual.symm, ?_⟩
    letI : (ae (ν.restrict C)).NeBot := ae_neBot.2
      (mt Measure.restrict_eq_zero.mp (hC.measure_pos ν ⟨a, haC⟩).ne')
    obtain ⟨x, hx, hpx⟩ := ((ae_restrict_mem hC.measurableSet).and (hNodal.filter_mono ae_restrict_le)).exists
    have hux : 0 < u x :=
      (show x ∈ {W : Frames | 0 < u W} from pathComponentIn_subset hx)
    have hpPos : 0 < p x := lt_of_le_of_ne (hNonneg x hx) hpx.symm
    have hWr' : ∀ᵐ W ∂ν.restrict (C ∩ {W | 0 < p W}), ∀ k,
        hu.d₁ k W * p W - u W * hp.d₁ k W = 0 := by
      have hRestrict : ν.restrict (C ∩ {W | 0 < p W}) ≤ ν.restrict C :=
        Measure.restrict_mono_set ν inter_subset_left
      exact ((hWr hEqual).filter_mono (ae_mono hRestrict)).mono
        fun _ h k => h k (quadrupoleAngularWeight_pos k)
    exact negativeProportional_on_frames_of_angular_wronskian_ae ν hC hu hp U P hU hP hUeq hPeq
      x hx hux hpPos hWr'

/-- When global negative proportionality has been excluded, the higher-or-
equal reference has a strict negative point connected to the entrance. -/
theorem exists_joinedIn_commonNegative_of_not_negativeProportional
    [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3]
    (ν : Measure Frames) [IsFiniteMeasure ν] [ν.IsMulLeftInvariant] [ν.IsOpenPosMeasure]
    {u p : Frames → ℝ} {eigenvalueU eigenvalueP : ℝ} (hOrder : eigenvalueU ≤ eigenvalueP)
    (hu : AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight eigenvalueU u)
    (hp : AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight eigenvalueP p)
    (hNodal : ∀ᵐ W ∂ν, p W ≠ 0)
    (U P : M × M → ℝ) (hU : AnalyticOnNhd ℝ U univ) (hP : AnalyticOnNhd ℝ P univ)
    (hUeq : ∀ W : Frames, u W = U (W.1.val, W.2.val))
    (hPeq : ∀ W : Frames, p W = P (W.1.val, W.2.val))
    (a : Frames) (ha : 0 < u a)
    (hNot : ¬ ∃ c : ℝ, c < 0 ∧ ∀ W : Frames, -u W = c * p W) :
    ∃ W : Frames, JoinedIn {x | 0 < u x} a W ∧ p W < 0 :=
  (exists_joinedIn_commonNegative_or_negativeProportional ν hOrder hu hp hNodal U P hU hP hUeq hPeq
    a ha).resolve_right (fun h => hNot h.2)

end Isomerization.SpatialSO3
