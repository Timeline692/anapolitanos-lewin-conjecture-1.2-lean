import Isomerization.TwoClusterPhysicalShellEntry
import Isomerization.TwoClusterRelativeCompactLayout

open Set

noncomputable section
namespace Isomerization

set_option maxHeartbeats 4900000 in
/-- An actual fixed-shape layout at or beyond the shell can be brought
to the shell in the original closed energy sublevel. This uses the
arbitrarily distant binding witnesses only when the component is unbounded. -/
theorem uniform_twoCluster_groundEnergy_shell_entry_for_layouts_on_compact
    (m : Molecule) (ν : Fin m.nuclei → Bool) (hν : Function.Surjective ν) (hn : 0 < m.electrons)
    (c : ℝ) {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty)
    (hBinding : ∀ Q ∈ K, ∀ (_base : Configuration m) (B : ℝ),
      ∃ (W : Configuration m) (centres : Bool → Spatial), B ≤ dist (centres true) (centres false) ∧
        (∀ a, nuclearFragmentConfiguration m W ν a =
          translate (nuclearFragment m ν a) (centres a) (Q a)) ∧
        groundEnergy m W < fragmentThreshold (nuclearFragment m ν) Q m.electrons) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T ≥ T₀, ∀ Q ∈ K, ∀ (Y : Configuration m) (centres : Bool → Spatial),
      T ≤ dist (centres false) (centres true) →
      (∀ a, nuclearFragmentConfiguration m Y ν a =
        translate (nuclearFragment m ν a) (centres a) (Q a)) →
      groundEnergy m Y ≤ c →
      ∃ (W : Configuration m) (centres' : Bool → Spatial),
        dist (centres' false) (centres' true) ∈ Icc T (2 * T) ∧
        (∀ a, nuclearFragmentConfiguration m W ν a =
          translate (nuclearFragment m ν a) (centres' a) (Q a)) ∧
        groundEnergy m W ≤ c ∧ JoinedIn {Z | groundEnergy m Z ≤ c} Y W := by
  obtain ⟨R, hR, hEntry⟩ :=
    uniform_twoCluster_groundEnergy_shell_entry_of_binding_on_compact m ν hν hn hK hne
  obtain ⟨L, _, hCharts⟩ := exists_uniform_twoClusterRelativeLayout_on_compact m ν hK
  let S := max R L
  refine ⟨S, hR.trans (le_max_left _ _), ?_⟩
  intro T hT Q hQ Y centres hSep hShape hLevel
  by_cases hShell : dist (centres false) (centres true) ≤ 2 * T
  · exact ⟨Y, centres, ⟨hSep, hShell⟩, hShape, hLevel, JoinedIn.refl (by exact hLevel)⟩
  obtain ⟨F, hFCont, hF⟩ := hCharts Q hQ Y
  let ρ := 3 * T / 2
  let x := centres true - centres false
  have hxNorm : ‖x‖ = dist (centres false) (centres true) := by rw [dist_comm, dist_eq_norm]
  have hTpos : 0 < T := zero_lt_one.trans_le (hR.trans ((le_max_left _ _).trans hT))
  have hρT : T < ρ := by dsimp only [ρ]; linarith only [hTpos]
  have hρ : S < ρ := hT.trans_lt hρT
  have hxρ : ρ < ‖x‖ := by
    rw [hxNorm]
    dsimp only [ρ]
    linarith only [lt_of_not_ge hShell, hTpos]
  have hxL : L < ‖x‖ := (le_max_right _ _ : L ≤ S).trans_lt (hρ.trans hxρ)
  have hY := eq_translate_of_twoClusterRelativeLayout m ν Q Y (F x) centres rfl hShape (hF x hxL)
  have hFx : groundEnergy m (F x) ≤ c := by
    simpa only [hY, groundEnergy_translate] using hLevel
  obtain ⟨z, hz, hzE, _, hJoin⟩ := hEntry Q hQ F hFCont hF (hBinding Q hQ Y)
    (s := S) (le_max_left _ _) (le_max_right _ _) hρ x hxρ hFx
  let W := translate m (centres false) (F z)
  let centres' (a : Bool) := twoClusterRelativeCentre z a + centres false
  have hSep' : dist (centres' false) (centres' true) = ρ := by
    change dist (twoClusterRelativeCentre z false + centres false)
      (twoClusterRelativeCentre z true + centres false) = ρ
    rw [dist_eq_norm, add_sub_add_right_eq_sub, ← dist_eq_norm,
      dist_twoClusterRelativeCentre z Bool.false_ne_true, hz]
  have hW (a : Bool) : nuclearFragmentConfiguration m W ν a =
      translate (nuclearFragment m ν a) (centres' a) (Q a) := by
    apply Subtype.ext
    funext j
    change (F z).val (nuclearFragmentEmbedding m ν a j) + centres false =
      (Q a).val j + (twoClusterRelativeCentre z a + centres false)
    rw [← nuclearFragmentConfiguration_apply, hF z ((le_max_right _ _ : L ≤ S).trans_lt (hρ.trans_eq hz.symm))]
    exact add_assoc _ _ _
  have hJoined : JoinedIn {V | groundEnergy m V ≤ c} Y W := by
    rw [hY]
    exact (hJoin.map (continuous_translate continuous_const continuous_id)).mono
      (fun V ⟨U, hU, hEq⟩ => by
        change groundEnergy m V ≤ c
        rw [← hEq]
        change groundEnergy m (translate m (centres false) U) ≤ c
        rw [groundEnergy_translate]
        exact hU)
  refine ⟨W, centres', ?_, hW, ?_, hJoined⟩
  · rw [hSep']
    exact ⟨hρT.le, by dsimp only [ρ]; linarith only [hTpos]⟩
  · simpa only [W, groundEnergy_translate] using hzE.le

end Isomerization
