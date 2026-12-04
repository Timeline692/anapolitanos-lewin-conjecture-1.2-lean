import Isomerization.NeutralThreeFragmentReferenceContact
import Isomerization.ThreeFragmentFixedPairLayout

open Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 5000000 in
/-- A readiness condition on the old pair can be established at a
provisional placement before choosing the spectator's final initial site. -/
theorem exists_threeFragment_reference_readiness_of_ray
    (m : Molecule) (ν : Fin m.nuclei → ι) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hCover : ∀ a : ι, a = i ∨ a = j ∨ a = k)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (R E F : ℝ)
    (Witness : ℝ → Configuration (nuclearSubset m ν {i, j}) → Prop)
    (hReady : ∀ (Y : Configuration m) (c : ι → Spatial),
      (Y, c) ∈ fixedShapeCentreLayouts m ν Q → R ≤ dist (c i) (c j) → groundEnergy m Y < E →
      groundEnergy (nuclearSubset m ν {i, j}) (nuclearSubsetConfiguration m Y ν {i, j}) < F →
      ∃ L : ℝ, 0 ≤ L ∧ Witness L (nuclearSubsetConfiguration m Y ν {i, j})) :
    ∃ B : ℝ, 0 < B ∧ ∀ d ≥ B, R ≤ d → ∀ (e : {e : Spatial // ‖e‖ = 1}) (T : ℝ),
      ∀ Contact : Configuration m → (ι → Spatial) → Prop,
      (∀ (Y : Configuration m) (c : ι → Spatial),
        (Y, c) ∈ fixedShapeCentreLayouts m ν Q → c j - c i = d • e.val →
        T ≤ dist (c i) (c k) → T ≤ dist (c j) (c k) →
        groundEnergy m Y < E ∧
        groundEnergy (nuclearSubset m ν {i, j}) (nuclearSubsetConfiguration m Y ν {i, j}) < F ∧
        Contact Y c) →
      ∃ (P : Configuration (nuclearSubset m ν {i, j})) (L B₀ : ℝ),
        0 ≤ L ∧ L ≤ B₀ ∧ T ≤ B₀ ∧ Witness L P ∧ groundEnergy (nuclearSubset m ν {i, j}) P < F ∧
        ∀ D ≥ B₀, ∃ (Y : Configuration m) (c : ι → Spatial),
          (Y, c) ∈ fixedShapeCentreLayouts m ν Q ∧ c i = 0 ∧ c j - c i = d • e.val ∧
          ‖c k‖ = D ∧ dist (c i) (c k) = D ∧ dist (c j) (c k) = d + D ∧
          nuclearSubsetConfiguration m Y ν {i, j} = P ∧ groundEnergy m Y < E ∧ Contact Y c := by
  obtain ⟨B, hB, hLayout⟩ :=
    exists_labelled_fixedShape_three_reference_layout_fixed_projection m ν Q hij hik hjk hCover
  refine ⟨B, hB, ?_⟩
  intro d hd hRd e T Contact hRay
  have hd₀ : 0 ≤ d := hB.le.trans hd
  obtain ⟨P, hP⟩ := hLayout d hd e
  let D₀ := max B T
  obtain ⟨Y₀, c₀, hY₀, _, hDir₀, _, hIK₀, hJK₀, hP₀⟩ := hP D₀ (le_max_left _ _)
  have hFar₀ : T ≤ D₀ := le_max_right _ _
  have hFarJK₀ : T ≤ d + D₀ := hFar₀.trans (le_add_of_nonneg_left hd₀)
  obtain ⟨hE₀, hF₀, _⟩ := hRay Y₀ c₀ hY₀ hDir₀ (hFar₀.trans_eq hIK₀.symm) (hFarJK₀.trans_eq hJK₀.symm)
  have hDist₀ : dist (c₀ i) (c₀ j) = d := by
    rw [dist_comm, dist_eq_norm, hDir₀, norm_smul, Real.norm_of_nonneg hd₀, e.property, mul_one]
  obtain ⟨L, hL, hWitness⟩ := hReady Y₀ c₀ hY₀ (hRd.trans_eq hDist₀.symm) hE₀ hF₀
  let B₀ := max D₀ L
  refine ⟨P, L, B₀, hL, le_max_right _ _, hFar₀.trans (le_max_left _ _),
    hP₀ ▸ hWitness, hP₀ ▸ hF₀, ?_⟩
  intro D hD
  have hD₀ : D₀ ≤ D := (le_max_left _ _).trans hD
  obtain ⟨Y, c, hY, hi, hDir, hNorm, hIK, hJK, hProject⟩ := hP D ((le_max_left _ _).trans hD₀)
  have hFar := hFar₀.trans hD₀
  obtain ⟨hE, _, hContact⟩ := hRay Y c hY hDir (hFar.trans_eq hIK.symm)
    ((hFar.trans (le_add_of_nonneg_left hd₀)).trans_eq hJK.symm)
  exact ⟨Y, c, hY, hi, hDir, hNorm, hIK, hJK, hProject, hE, hContact⟩

/-- Geometry and strict true-energy path of the first spectator contact. -/
def NeutralThreeFragmentFirstContact
    (m : Molecule) (ν : Fin m.nuclei → ι) (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (i j k : ι) (z H : ℝ) (Y : Configuration m) (c : ι → Spatial) : Prop :=
  ∃ (b : ι) (v : Spatial) (W : Configuration m),
    let d := ionicMovedCentres c k v
    (b = i ∨ b = j) ∧ (W, d) ∈ fixedShapeCentreLayouts m ν Q ∧
    (∀ l, W.val l = Y.val l + if ν l = k then v else 0) ∧
    nuclearSubsetConfiguration m W ν {i, j} = nuclearSubsetConfiguration m Y ν {i, j} ∧
    dist (d i) (d j) = z ^ (16 : ℕ) ∧ dist (d k) (d b) = z ∧
    (∀ a ≠ k, z ≤ dist (d k) (d a)) ∧ (∀ l, dist (W.val l) (d (ν l)) ≤ z / 32) ∧
    JoinedIn {X : Configuration m | groundEnergy m X < H} Y W

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
/-- In the actual neutral reference layout, establish any old-pair
readiness condition supplied at strict inputs, then place the spectator as
far out as that condition requires and approach its first contact. -/
theorem exists_neutralThreeFragment_reference_initial_readiness [Nontrivial ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hCover : ∀ a : ι, a = i ∨ a = j ∨ a = k)
    (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (hOpt : (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons) (R : ℝ)
    (Witness : ℝ → Configuration (nuclearSubset m ν {i, j}) → Prop) :
    let M := nuclearSubset m ν {i, j}
    let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
    let F := fragmentGroundEnergy (nuclearFragment m ν i) (Q i) (nuclearFragment m ν i).electrons +
      fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (nuclearFragment m ν j).electrons
    (∀ (Y : Configuration m) (c : ι → Spatial),
      (Y, c) ∈ fixedShapeCentreLayouts m ν Q → R ≤ dist (c i) (c j) → groundEnergy m Y < E →
      groundEnergy M (nuclearSubsetConfiguration m Y ν {i, j}) < F →
      ∃ L : ℝ, 0 ≤ L ∧ Witness L (nuclearSubsetConfiguration m Y ν {i, j})) →
    ∃ δ Z : ℝ, 0 < δ ∧ 1 ≤ Z ∧ ∀ z ≥ Z,
      ∃ (e : {e : Spatial // ‖e‖ = 1}) (P : Configuration M) (L B₀ : ℝ),
        0 ≤ L ∧ L ≤ B₀ ∧ Witness L P ∧ groundEnergy M P < F ∧
        ∀ D ≥ B₀, ∃ (Y : Configuration m) (c : ι → Spatial),
          (Y, c) ∈ fixedShapeCentreLayouts m ν Q ∧ c i = 0 ∧ c j - c i = z ^ (16 : ℕ) • e.val ∧
          ‖c k‖ = D ∧ dist (c i) (c k) = D ∧ dist (c j) (c k) = z ^ (16 : ℕ) + D ∧
          nuclearSubsetConfiguration m Y ν {i, j} = P ∧ groundEnergy m Y < E ∧
          NeutralThreeFragmentFirstContact m ν Q i j k z (E - δ / z ^ (96 : ℕ)) Y c := by
  intro M E F hReady
  obtain ⟨B, _, hStage⟩ := exists_threeFragment_reference_readiness_of_ray m ν hij hik hjk hCover Q R E F Witness hReady
  obtain ⟨δ, Z₀, A, hδ, hZ₀, _, hRef⟩ :=
    exists_neutralThreeFragment_reference_first_contact m ν hν hij hik hjk hCover Q hOpt
  let Z := max Z₀ (max B R)
  refine ⟨δ, Z, hδ, hZ₀.trans (le_max_left _ _), ?_⟩
  intro z hz
  have hz₀ : Z₀ ≤ z := (le_max_left _ _).trans hz
  have hzOne : 1 ≤ z := hZ₀.trans hz₀
  have hzPos : 0 < z := zero_lt_one.trans_le hzOne
  have hScale : z ≤ z ^ (16 : ℕ) := by
    simpa only [pow_one] using (pow_le_pow_right₀ hzOne (by decide : (1 : ℕ) ≤ 16))
  have hB : B ≤ z ^ (16 : ℕ) := (le_max_left B R).trans ((le_max_right Z₀ _).trans (hz.trans hScale))
  have hR : R ≤ z ^ (16 : ℕ) := (le_max_right B R).trans ((le_max_right Z₀ _).trans (hz.trans hScale))
  obtain ⟨e, hFirst⟩ := hRef z hz₀
  let H := E - δ / z ^ (96 : ℕ)
  let C := NeutralThreeFragmentFirstContact m ν Q i j k z H
  obtain ⟨P, L, B₀, hL, hB₀, _, hWitness, hOld, hStage'⟩ := hStage (z ^ (16 : ℕ)) hB hR e
    (A * z ^ (96 : ℕ)) C (by
      intro Y c hY hRay hFarI hFarJ
      obtain ⟨b, v, W, hb, hW, hMove, hCore, hPair, hContact, hSep, hNuc, hPath, _,
        ψ, _, hψ, _, _, _, hψE, _⟩ := hFirst Y c hY hRay hFarI hFarJ
      have hYEnergy : groundEnergy m Y < H := hPath.source_mem
      have hPenergy := (fragmentGroundEnergy_le_trial M (nuclearSubsetConfiguration m W ν {i, j}) hψ).trans_lt hψE
      rw [fragmentGroundEnergy_neutral, hCore] at hPenergy
      exact ⟨hYEnergy.trans_le (sub_le_self _ (by positivity)),
        hPenergy.trans_le (sub_le_self _ (by positivity)),
        b, v, W, hb, hW, hMove, hCore, hPair, hContact, hSep, hNuc, hPath⟩)
  exact ⟨e, P, L, B₀, hL, hB₀, hWitness, hOld, hStage'⟩

end Isomerization
