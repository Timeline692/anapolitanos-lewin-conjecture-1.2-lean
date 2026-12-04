import Isomerization.DissociationUpper
import Isomerization.MultiClusterLower

open Filter Set
open scoped Topology

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- With bounded internal nuclear radii, one fixed localization radius makes
the exterior Coulomb and IMS errors jointly smaller than any tolerance. -/
theorem exists_clusterLocalization_radius (n Z : ℕ) {B C ε : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ B < R ∧
      (n : ℝ) * ((Z : ℝ) * (R - B)⁻¹) + (n : ℝ) * (C / R ^ 2) ≤ ε := by
  let D : ℝ := (n : ℝ) * Z + (n : ℝ) * C
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let r : ℝ := D / ε + 1
  let R : ℝ := B + r
  have hr1 : 1 ≤ r := by dsimp only [r]; linarith [div_nonneg hD hε.le]
  have hr : 0 < r := zero_lt_one.trans_le hr1
  have hrR : r ≤ R := by dsimp only [R]; linarith
  have hR : 0 < R := hr.trans_le hrR
  have hBR : B < R := by dsimp only [R]; linarith
  have hr2 : r ≤ R ^ 2 := hrR.trans (le_self_pow₀ (hr1.trans hrR) (by decide))
  have hsub : R - B = r := by dsimp only [R]; ring
  have hbound : C / R ^ 2 ≤ C / r := div_le_div_of_nonneg_left hC hr hr2
  refine ⟨R, hR, hBR, ?_⟩
  calc
    _ ≤ (n : ℝ) * ((Z : ℝ) * r⁻¹) + (n : ℝ) * (C / r) := by
      rw [hsub]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg n)) _
    _ = D / r := by dsimp only [D]; ring
    _ ≤ ε := by
      apply (div_le_iff₀ hr).mpr
      have he : ε * r = D + ε := by dsimp only [r]; field_simp
      linarith

/-- At fixed occupation the physical energy converges to the isolated
allocation threshold as all the fragment centers separate, uniformly over
compact families of internal geometries. -/
theorem dist_fragmentGroundEnergy_fragmentThreshold_le_on_compact
    (m : Molecule) (ν : Fin m.nuclei → ι) (n : ℕ)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ a, nuclearFragmentConfiguration m Y ν a =
        translate (nuclearFragment m ν a) (c a) (Q a)) →
      (Pairwise fun a b => L ≤ dist (c a) (c b)) →
      dist (fragmentGroundEnergy m Y n) (fragmentThreshold (nuclearFragment m ν) Q n) ≤ ε := by
  obtain ⟨L₁, hL₁, hupper⟩ := fragmentGroundEnergy_le_clusterThreshold_on_compact m ν n hK hε
  obtain ⟨B, hB, hQbound⟩ := exists_uniform_nuclear_radius_on_compact (nuclearFragment m ν) hK
  obtain ⟨C, hC, hlower⟩ := fragmentGroundEnergy_ge_clusterThreshold m ν n
  obtain ⟨R, hR, hBR, herr⟩ := exists_clusterLocalization_radius n m.electrons hB hC hε
  refine ⟨max L₁ (4 * R), hL₁.trans_le (le_max_left _ _), ?_⟩
  intro Q hQ Y c hY hsep
  have h1 := hupper Q hQ Y c hY (fun a b hab => (le_max_left _ _).trans (hsep hab))
  have h2 := hlower Y c hR hBR (fun a b hab => (le_max_right _ _).trans (hsep hab))
    (fun j => Metric.mem_closedBall.mp (nuclei_mem_translated_cluster_balls m ν Q Y c (hQbound Q hQ) hY j))
  have hT : fragmentThreshold (nuclearFragment m ν) (nuclearFragmentConfiguration m Y ν) n =
      fragmentThreshold (nuclearFragment m ν) Q n := by
    rw [funext hY, fragmentThreshold_translate]
  rw [hT] at h2
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith only [h1, h2, herr]

/-- Along a separating sequence with convergent internal geometries, the
physical energy converges to the isolated threshold at the limiting shapes. -/
theorem tendsto_fragmentGroundEnergy_of_cluster_separation
    (m : Molecule) (ν : Fin m.nuclei → ι) (n : ℕ)
    {Q : ℕ → ∀ a, Configuration (nuclearFragment m ν a)}
    {Qlim : ∀ a, Configuration (nuclearFragment m ν a)}
    {Y : ℕ → Configuration m} {c : ℕ → ι → Spatial}
    (hQlim : Tendsto Q atTop (𝓝 Qlim))
    (hY : ∀ᶠ j in atTop, ∀ a, nuclearFragmentConfiguration m (Y j) ν a =
      translate (nuclearFragment m ν a) (c j a) (Q j a))
    (hsep : ∀ L : ℝ, ∀ᶠ j in atTop, Pairwise fun a b => L ≤ dist (c j a) (c j b)) :
    Tendsto (fun j => fragmentGroundEnergy m (Y j) n) atTop
      (𝓝 (fragmentThreshold (nuclearFragment m ν) Qlim n)) := by
  have hT : Tendsto (fun j => fragmentThreshold (nuclearFragment m ν) (Q j) n) atTop
      (𝓝 (fragmentThreshold (nuclearFragment m ν) Qlim n)) :=
    (fragmentThreshold_continuous (nuclearFragment m ν) n).continuousAt.tendsto.comp hQlim
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨L, _, hL⟩ :=
    dist_fragmentGroundEnergy_fragmentThreshold_le_on_compact m ν n hQlim.isCompact_insert_range hhalf
  filter_upwards [hY, hsep L, Metric.tendsto_nhds.mp hT _ hhalf] with j hjY hjSep hjT
  have hjQ : Q j ∈ insert Qlim (range Q) := mem_insert_of_mem _ (mem_range_self j)
  exact (dist_triangle _ (fragmentThreshold (nuclearFragment m ν) (Q j) n) _).trans_lt
    (by linarith only [hL (Q j) hjQ (Y j) (c j) hjY hjSep, hjT])

/-- The adjacent occupation gap of the full molecule is uniformly positive
in separating configurations with internal geometries in a compact family. -/
theorem fragmentGroundEnergy_uniform_gap_of_cluster_separation
    (m : Molecule) (ν : Fin m.nuclei → ι) {k : ℕ} (hk : k < m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ L δ : ℝ, 0 < L ∧ 0 < δ ∧ ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ a, nuclearFragmentConfiguration m Y ν a =
        translate (nuclearFragment m ν a) (c a) (Q a)) →
      (Pairwise fun a b => L ≤ dist (c a) (c b)) →
      δ ≤ fragmentGroundEnergy m Y k - fragmentGroundEnergy m Y (k + 1) := by
  have hq : k < ∑ a, (nuclearFragment m ν a).electrons := by
    rwa [sum_nuclearFragment_electrons m ν]
  obtain ⟨g, hg, hgap⟩ := fragmentThreshold_uniform_gap (nuclearFragment m ν) hK hne hq
  have hε : 0 < g / 4 := div_pos hg (by norm_num)
  obtain ⟨L₁, hL₁, h₁⟩ :=
    dist_fragmentGroundEnergy_fragmentThreshold_le_on_compact m ν k hK hε
  obtain ⟨L₂, _, h₂⟩ :=
    dist_fragmentGroundEnergy_fragmentThreshold_le_on_compact m ν (k + 1) hK hε
  refine ⟨max L₁ L₂, g / 2, hL₁.trans_le (le_max_left _ _), half_pos hg, ?_⟩
  intro Q hQ Y c hY hsep
  have he₁ := h₁ Q hQ Y c hY (fun a b hab => (le_max_left _ _).trans (hsep hab))
  have he₂ := h₂ Q hQ Y c hY (fun a b hab => (le_max_right _ _).trans (hsep hab))
  rw [Real.dist_eq, abs_le] at he₁ he₂
  linarith only [he₁.1, he₂.2, hgap Q hQ]

end Isomerization
