import Isomerization.DissociationLimit
import Isomerization.GroundFragmentTranslationSixthOrderExit
import Isomerization.GroundLabelledShellEntry

open Set Metric

noncomputable section
namespace Isomerization

/-- A uniform local energy drop at bounded separations and a far lower
bound force each strict sublevel component to reach the shell. -/
theorem exists_joinedIn_shell_of_inverseSixth_drop_of_far_access
    {X : Type*} [TopologicalSpace X] (G : Set X) (E r : X → ℝ)
    (hr : Continuous r) {T h D δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hLower : ∃ L, ∀ x ∈ G, L ≤ E x)
    (hFarLower : ∀ ε > 0, ∃ B, ∀ x ∈ G, B ≤ r x → D - ε ≤ E x)
    (hDrop : ∀ x ∈ G, 2 * T ≤ r x → E x < h →
      ∃ z, JoinedIn (G ∩ {y | E y < h}) x z ∧ E z ≤ E x - δ / (r x) ^ (6 : ℕ))
    (hFarAccess : h ≤ D ∨ ∃ B, ∀ y ∈ G, B ≤ r y → E y < h →
      ∃ z, JoinedIn (G ∩ {y | E y < h}) y z ∧ E z < D)
    {x : X} (hx : x ∈ G) (hxE : E x < h) (hxR : T ≤ r x) :
    ∃ z, JoinedIn (G ∩ {y | E y < h}) x z ∧ r z ∈ Icc T (2 * T) := by
  let U := G ∩ {y | E y < h}
  let C := pathComponentIn U x
  let F := E '' C
  have hxU : x ∈ U := ⟨hx, hxE⟩
  have hxC : x ∈ C := mem_pathComponentIn_self hxU
  have hF : F.Nonempty := ⟨_, x, hxC, rfl⟩
  have hBdd : BddBelow F := by
    obtain ⟨L, hL⟩ := hLower
    exact ⟨L, fun _ ⟨y, hy, hyE⟩ => hyE ▸ hL y (pathComponentIn_subset hy).1⟩
  have hs : sInf F < h := (csInf_le hBdd (mem_image_of_mem E hxC)).trans_lt hxE
  have hNear : ∃ y ∈ C, r y ≤ 2 * T := by
    by_contra! hAvoid
    have hRadius (B : ℝ) (hB : 0 < B) (y : X) (hy : y ∈ C)
        (hyE : E y < sInf F + δ / B ^ (6 : ℕ)) : B < r y := by
      by_contra! hyB
      have hyU : y ∈ U := pathComponentIn_subset hy
      have hyr : 0 < r y := (by linarith only [hT] : 0 < 2 * T).trans (hAvoid y hy)
      obtain ⟨z, hz, hzE⟩ := hDrop y hyU.1 (hAvoid y hy).le hyU.2
      have hzC : z ∈ C := (show JoinedIn U x y from hy).trans hz
      have hzLower : sInf F ≤ E z := csInf_le hBdd (mem_image_of_mem E hzC)
      have hDropLower : δ / B ^ (6 : ℕ) ≤ δ / r y ^ (6 : ℕ) :=
        div_le_div_of_nonneg_left hδ.le (pow_pos hyr _) (pow_le_pow_left₀ hyr.le hyB _)
      linarith only [hzE, hzLower, hDropLower, hyE]
    have hsD : sInf F < D := by
      rcases hFarAccess with hh | ⟨B, hConnect⟩
      · exact hs.trans_le hh
      let B' := max 1 B
      have hB' : 0 < B' := zero_lt_one.trans_le (le_max_left _ _)
      obtain ⟨_, ⟨y, hy, rfl⟩, hyE⟩ := exists_lt_of_csInf_lt hF
        (show sInf F < sInf F + δ / B' ^ (6 : ℕ) from
          lt_add_of_pos_right _ (div_pos hδ (pow_pos hB' _)))
      have hyU : y ∈ U := pathComponentIn_subset hy
      obtain ⟨z, hz, hzE⟩ := hConnect y hyU.1
        ((le_max_right _ _).trans (hRadius B' hB' y hy hyE).le) hyU.2
      have hzC : z ∈ C := (show JoinedIn U x y from hy).trans hz
      exact (csInf_le hBdd (mem_image_of_mem E hzC)).trans_lt hzE
    let ε := (D - sInf F) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith only [hsD]
    obtain ⟨B, hB⟩ := hFarLower ε hε
    let B' := max (2 * T + 1) B
    have hB' : 0 < B' := (by linarith only [hT] : 0 < 2 * T + 1).trans_le (le_max_left _ _)
    let η := min ε (δ / B' ^ (6 : ℕ))
    have hη : 0 < η := lt_min hε (div_pos hδ (pow_pos hB' _))
    obtain ⟨_, ⟨y, hy, rfl⟩, hyE⟩ := exists_lt_of_csInf_lt hF
      (show sInf F < sInf F + η from lt_add_of_pos_right _ hη)
    have hyU : y ∈ U := pathComponentIn_subset hy
    have hηδ : η ≤ δ / B' ^ (6 : ℕ) := min_le_right _ _
    have hBig := hRadius B' hB' y hy (hyE.trans_le (add_le_add_left hηδ _))
    have hE := hB y hyU.1 ((le_max_right _ _).trans hBig.le)
    have hηε : η ≤ ε := min_le_left _ _
    dsimp only [ε] at hE hηε
    linarith only [hE, hηε, hyE]
  obtain ⟨y, hy, hyR⟩ := hNear
  by_cases hyT : T ≤ r y
  · exact ⟨y, hy, hyT, hyR⟩
  have hConn : IsPathConnected (r '' C) :=
    (isPathConnected_pathComponentIn hxU).image' hr.continuousOn
  obtain ⟨z, hz, hzR⟩ := hConn.isConnected.isPreconnected.ordConnected.out
    (mem_image_of_mem r hy) (mem_image_of_mem r hxC) ⟨le_of_not_ge hyT, hxR⟩
  refine ⟨z, hz, ?_⟩
  rw [hzR]
  exact ⟨le_rfl, by linarith only [hT]⟩

/-- Shell entry relying only on the lower bound at large separations. -/
theorem exists_joinedIn_shell_of_inverseSixth_drop
    {X : Type*} [TopologicalSpace X] (G : Set X) (E r : X → ℝ)
    (hr : Continuous r) {T h δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hLower : ∃ L, ∀ x ∈ G, L ≤ E x)
    (hFarLower : ∀ ε > 0, ∃ B, ∀ x ∈ G, B ≤ r x → h - ε ≤ E x)
    (hDrop : ∀ x ∈ G, 2 * T ≤ r x → E x < h →
      ∃ z, JoinedIn (G ∩ {y | E y < h}) x z ∧ E z ≤ E x - δ / (r x) ^ (6 : ℕ))
    {x : X} (hx : x ∈ G) (hxE : E x < h) (hxR : T ≤ r x) :
    ∃ z, JoinedIn (G ∩ {y | E y < h}) x z ∧ r z ∈ Icc T (2 * T) :=
  exists_joinedIn_shell_of_inverseSixth_drop_of_far_access G E r hr hT hδ hLower hFarLower
    hDrop (Or.inl le_rfl) hx hxE hxR

/-- Labelled configurations with these fixed fragment shapes and explicit centres. -/
def fixedShapeCentreLayouts {ι : Type*} (m : Molecule) (ν : Fin m.nuclei → ι)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) :
    Set (Configuration m × (ι → Spatial)) :=
  {x | ∀ a, nuclearFragmentConfiguration m x.1 ν a =
    translate (nuclearFragment m ν a) (x.2 a) (Q a)}

/-- An initial configuration at or below the dissociation threshold can
enter a shell while preserving the labelled fragment shapes. The terminal
configuration has strict energy below the initial ceiling. -/
theorem uniform_multiCluster_groundEnergy_shell_entry_of_far_access_on_compact
    {ι : Type*} [Fintype ι] [Nontrivial ι] [LinearOrder ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν)
    (hn : 0 < m.electrons) {K : Set (∀ a, Configuration (nuclearFragment m ν a))}
    (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T ≥ T₀, ∀ Q ∈ K,
      ∀ (Y : Configuration m) (c : ι → Spatial),
      2 * T ≤ labelledCentreSeparation c →
      (∀ a, nuclearFragmentConfiguration m Y ν a =
        translate (nuclearFragment m ν a) (c a) (Q a)) →
      ∀ h : ℝ, groundEnergy m Y ≤ h →
        (h ≤ fragmentThreshold (nuclearFragment m ν) Q m.electrons ∨
          ∃ B, ∀ u ∈ fixedShapeCentreLayouts m ν Q,
            B ≤ labelledCentreSeparation u.2 → groundEnergy m u.1 < h →
            ∃ v, JoinedIn (fixedShapeCentreLayouts m ν Q ∩
                {w | groundEnergy m w.1 < h}) u v ∧
              groundEnergy m v.1 < fragmentThreshold (nuclearFragment m ν) Q m.electrons) →
      ∃ (W : Configuration m) (c' : ι → Spatial),
        labelledCentreSeparation c' ∈ Icc T (2 * T) ∧
        (∀ a, nuclearFragmentConfiguration m W ν a =
          translate (nuclearFragment m ν a) (c' a) (Q a)) ∧
        groundEnergy m W < h ∧ JoinedIn {Z | groundEnergy m Z ≤ h} Y W := by
  obtain ⟨R, κ, hR, hκ, hExit⟩ :=
    uniform_groundEnergy_sixthOrder_translation_from_entrance_on_compact m ν hν hn hK hne
  refine ⟨R, hR, ?_⟩
  intro T hTR Q hQ Y c hFar hShape h hY hFarAccess
  have hT : 0 < T := by linarith only [hTR, hR]
  let X := Configuration m × (ι → Spatial)
  let G : Set X := fixedShapeCentreLayouts m ν Q
  let E (x : X) := groundEnergy m x.1
  let r (x : X) := labelledCentreSeparation x.2
  let ρ : ℝ := 1 / 16
  let δ := κ * ρ ^ (2 : ℕ)
  have hρ : 0 < ρ := by norm_num [ρ]
  have hδ : 0 < δ := mul_pos hκ (pow_pos hρ _)
  have hLocal : ∀ x ∈ G, R ≤ r x → ∃ z,
      JoinedIn (G ∩ {w | E w ≤ E x}) x z ∧
        E z < E x - δ / r x ^ (6 : ℕ) ∧ r x / 2 ≤ r z := by
    intro x hx hxR
    have hr : 0 < r x := by linarith only [hR, hxR]
    obtain ⟨hSep, y, hy, hEnergy, displacement, configuration, hDisplacement, hLayout, _, hStrict⟩ :=
      hExit (r x) hxR ρ hρ le_rfl Q hQ x.1 x.2 hx
        (fun _ _ hab => labelledCentreSeparation_le_dist x.2 hab)
        (labelledCentreSeparation_attained x.2)
    let z : X := (fragmentTranslatedConfiguration x.1 ν hSep y,
      fun a => x.2 a + fragmentBlockDisplacement y a)
    let p : Path x z :=
      { toFun := fun t => (configuration t, fun a =>
          x.2 a + fragmentBlockDisplacement (displacement t) a)
        continuous_toFun := configuration.continuous.prodMk
          (continuous_pi fun a => continuous_const.add
            ((continuous_fragmentBlockDisplacement a).comp displacement.continuous))
        source' := by
          have hZero (a : ι) : fragmentBlockDisplacement (0 : FragmentDisplacements ι) a = 0 := by
            ext j
            rfl
          refine Prod.ext configuration.source ?_
          funext a
          simp only [displacement.source, hZero, add_zero]
        target' := by
          refine Prod.ext configuration.target ?_
          funext a
          simp only [displacement.target, z] }
    have hpG (t : unitInterval) : p t ∈ G := by
      have hBall : displacement t ∈ ball (0 : FragmentDisplacements ι) (2 * ρ * r x) := by
        rw [mem_ball, dist_zero_right]
        exact (hDisplacement t).trans_lt (by nlinarith only [mul_pos hρ hr])
      intro a
      change nuclearFragmentConfiguration m (configuration t) ν a =
        translate (nuclearFragment m ν a)
          (x.2 a + fragmentBlockDisplacement (displacement t) a) (Q a)
      rw [hLayout t]
      exact nuclearFragmentConfiguration_fragmentTranslatedConfiguration x.1 ν x.2 Q hx hSep hBall a
    have hpE (t : unitInterval) : E (p t) ≤ E x := by
      rcases eq_or_lt_of_le t.property.1 with ht | ht
      · have ht0 : t = 0 := Subtype.ext ht.symm
        rw [ht0, p.source]
      · exact (hStrict t ht).le
    have hShift (a : ι) : dist (z.2 a) (x.2 a) ≤ ρ * r x := by
      rw [dist_eq_norm]
      change ‖x.2 a + fragmentBlockDisplacement y a - x.2 a‖ ≤ _
      rw [add_sub_cancel_left]
      exact (norm_fragmentBlockDisplacement_le y a).trans_eq hy
    obtain ⟨a, b, hab, hMin⟩ := labelledCentreSeparation_attained z.2
    have hTri := dist_triangle (x.2 a) (z.2 a) (x.2 b)
    have hTri' := dist_triangle (z.2 a) (z.2 b) (x.2 b)
    rw [dist_comm (x.2 a) (z.2 a)] at hTri
    have habMin := labelledCentreSeparation_le_dist x.2 hab
    change r x ≤ _ at habMin
    change _ = r z at hMin
    have hHalf : r x / 2 ≤ r z := by
      have h := hShift a
      have h' := hShift b
      norm_num [ρ] at h h'
      linarith only [hTri, hTri', hMin, habMin, h, h', hr]
    exact ⟨z, ⟨p, fun t => ⟨hpG t, hpE t⟩⟩, hEnergy, hHalf⟩
  let x : X := (Y, c)
  have hx : x ∈ G := hShape
  have hxR : R ≤ r x := by change R ≤ labelledCentreSeparation c; linarith only [hFar, hTR, hT]
  obtain ⟨y, hxy, hyE, hyR⟩ := hLocal x hx hxR
  have hyG : y ∈ G := hxy.target_mem.1
  have hyT : T ≤ r y := by change 2 * T ≤ r x at hFar; linarith only [hFar, hyR]
  have hyStrict : E y < h := by
    have hδdiv : 0 ≤ δ / r x ^ (6 : ℕ) := div_nonneg hδ.le (pow_nonneg (by linarith only [hR, hxR]) _)
    change E x ≤ h at hY
    linarith only [hyE, hY, hδdiv]
  have hPath : JoinedIn (G ∩ {w | E w ≤ h}) x y :=
    hxy.mono (fun _ hw => ⟨hw.1, hw.2.trans hY⟩)
  have hLower : ∃ L, ∀ x ∈ G, L ≤ E x := by
    obtain ⟨C, _, hC⟩ := fragmentGroundEnergy_uniform_lower m
    refine ⟨-C * (m.electrons : ℝ) * (m.electrons : ℝ), fun x _ => ?_⟩
    have hBound := hC x.1 m.electrons
    rw [fragmentGroundEnergy_neutral] at hBound
    exact (by linarith only [nuclearRepulsion_nonneg m x.1] :
      -C * (m.electrons : ℝ) * (m.electrons : ℝ) ≤ _).trans hBound
  have hFarLower : ∀ ε > 0, ∃ B, ∀ x ∈ G, B ≤ r x →
      fragmentThreshold (nuclearFragment m ν) Q m.electrons - ε ≤ E x := by
    intro ε hε
    obtain ⟨B, _, hB⟩ := dist_fragmentGroundEnergy_fragmentThreshold_le_on_compact
      m ν m.electrons hK hε
    refine ⟨B, fun x hx hxB => ?_⟩
    have hClose := hB Q hQ x.1 x.2 hx (fun _ _ hab =>
      hxB.trans (labelledCentreSeparation_le_dist x.2 hab))
    rw [fragmentGroundEnergy_neutral, Real.dist_eq] at hClose
    change _ ≤ groundEnergy m x.1
    linarith only [(abs_le.mp hClose).1]
  have hDrop : ∀ x ∈ G, 2 * T ≤ r x → E x < h →
      ∃ z, JoinedIn (G ∩ {y | E y < h}) x z ∧ E z ≤ E x - δ / (r x) ^ (6 : ℕ) := by
    intro x hx hxT hxE
    obtain ⟨z, hz, hzE, _⟩ := hLocal x hx (by linarith only [hTR, hT, hxT])
    exact ⟨z, hz.mono (fun _ hw => ⟨hw.1, hw.2.trans_lt hxE⟩), hzE.le⟩
  obtain ⟨z, hyz, hzR⟩ := exists_joinedIn_shell_of_inverseSixth_drop_of_far_access G E r
    (continuous_labelledCentreSeparation.comp continuous_snd) hT hδ hLower hFarLower hDrop
      hFarAccess hyG hyStrict hyT
  have hxz : JoinedIn (G ∩ {w | E w ≤ h}) x z := hPath.trans
    (hyz.mono (fun w hw => ⟨hw.1, show E w ≤ h from LT.lt.le hw.2⟩))
  exact ⟨z.1, z.2, hzR, hyz.target_mem.1, hyz.target_mem.2,
    (hxz.map continuous_fst).mono (fun _ ⟨_, hw, hwZ⟩ => hwZ ▸ hw.2)⟩

/-- A fixed shape at or below its dissociation threshold can enter the shell
without any further assumption on the layouts at large separation. -/
theorem uniform_multiCluster_groundEnergy_shell_entry_on_compact
    {ι : Type*} [Fintype ι] [Nontrivial ι] [LinearOrder ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν)
    (hn : 0 < m.electrons) {K : Set (∀ a, Configuration (nuclearFragment m ν a))}
    (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T ≥ T₀, ∀ Q ∈ K,
      ∀ (Y : Configuration m) (c : ι → Spatial),
      2 * T ≤ labelledCentreSeparation c →
      (∀ a, nuclearFragmentConfiguration m Y ν a =
        translate (nuclearFragment m ν a) (c a) (Q a)) →
      ∀ h : ℝ, groundEnergy m Y ≤ h →
        h ≤ fragmentThreshold (nuclearFragment m ν) Q m.electrons →
      ∃ (W : Configuration m) (c' : ι → Spatial),
        labelledCentreSeparation c' ∈ Icc T (2 * T) ∧
        (∀ a, nuclearFragmentConfiguration m W ν a =
          translate (nuclearFragment m ν a) (c' a) (Q a)) ∧
        groundEnergy m W < h ∧ JoinedIn {Z | groundEnergy m Z ≤ h} Y W := by
  obtain ⟨R, hR, hShell⟩ :=
    uniform_multiCluster_groundEnergy_shell_entry_of_far_access_on_compact m ν hν hn hK hne
  exact ⟨R, hR, fun T hT Q hQ Y c hc hShape h hY hh =>
    hShell T hT Q hQ Y c hc hShape h hY (Or.inl hh)⟩

end Isomerization
