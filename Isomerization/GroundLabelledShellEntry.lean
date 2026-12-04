import Isomerization.CoulombContinuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice

open Set

noncomputable section
namespace Isomerization

/-- A component that admits halving above the outer shell radius must
meet the open shell. The path need not have bounded diameter in advance. -/
theorem exists_joinedIn_open_shell_of_radius_halving
    {X : Type*} [TopologicalSpace X] {U : Set X} {r : X → ℝ}
    (hr : ContinuousOn r U) {T : ℝ} (hT : 0 < T) {x : X}
    (hx : x ∈ U) (hFar : 2 * T ≤ r x)
    (hHalf : ∀ y ∈ U, 2 * T ≤ r y → ∃ z, JoinedIn U y z ∧ r z ≤ r y / 2) :
    ∃ y, JoinedIn U x y ∧ r y ∈ Ioo T (2 * T) := by
  let C := pathComponentIn U x
  let F := r '' C
  have hxC : x ∈ C := mem_pathComponentIn_self hx
  have hF : F.Nonempty := ⟨r x, ⟨x, hxC, rfl⟩⟩
  have hNear : ∃ y ∈ C, r y < 2 * T := by
    by_contra! hLarge
    have hlo : 2 * T ∈ lowerBounds F := by
      rintro _ ⟨y, hy, rfl⟩
      exact hLarge y hy
    have hb : 2 * T ≤ sInf F := le_csInf hF hlo
    have hbPos : 0 < sInf F := lt_of_lt_of_le (by positivity) hb
    obtain ⟨_, ⟨y, hy, rfl⟩, hyNear⟩ :=
      exists_lt_of_csInf_lt hF (show sInf F < 3 * sInf F / 2 by linarith only [hbPos])
    obtain ⟨z, hz, hzR⟩ := hHalf y (pathComponentIn_subset hy) (hLarge y hy)
    have hzC : z ∈ C := (show JoinedIn U x y from hy).trans hz
    have hzLow : sInf F ≤ r z := csInf_le ⟨2 * T, hlo⟩ ⟨z, hzC, rfl⟩
    linarith only [hzLow, hzR, hyNear, hbPos]
  obtain ⟨y, hy, hyNear⟩ := hNear
  let ρ := (max T (r y) + 2 * T) / 2
  have hρtop : ρ < 2 * T := by
    have h := max_lt (show T < 2 * T by linarith only [hT]) hyNear
    dsimp only [ρ]
    linarith only [h]
  have hρinner : T < ρ := by
    have h := le_max_left T (r y)
    dsimp only [ρ]
    linarith only [h, hT]
  have hρy : r y ≤ ρ := by
    have h := le_max_right T (r y)
    dsimp only [ρ]
    linarith only [h, hyNear]
  have hConn : IsPathConnected F :=
    (isPathConnected_pathComponentIn hx).image' (hr.mono pathComponentIn_subset)
  have hρF : ρ ∈ F := hConn.isConnected.isPreconnected.ordConnected.out
    ⟨y, hy, rfl⟩ ⟨x, hxC, rfl⟩ ⟨hρy, hρtop.le.trans hFar⟩
  obtain ⟨z, hz, hzρ⟩ := hρF
  exact ⟨z, hz, hzρ ▸ ⟨hρinner, hρtop⟩⟩

private def centrePairs (A : Type*) [Fintype A] : Finset (A × A) := by
  classical
  exact Finset.univ.filter fun p => p.1 ≠ p.2

private theorem mem_centrePairs {A : Type*} [Fintype A] (p : A × A) :
    p ∈ centrePairs A ↔ p.1 ≠ p.2 := by
  classical
  simp [centrePairs]

private theorem centrePairs_nonempty (A : Type*) [Fintype A] [Nontrivial A] :
    (centrePairs A).Nonempty := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  exact ⟨(a, b), (mem_centrePairs (a, b)).mpr hab⟩

/-- The attained minimum of the distances between distinct labelled centres. -/
def labelledCentreSeparation {A : Type*} [Fintype A] [Nontrivial A] (c : A → Spatial) : ℝ :=
  (centrePairs A).inf' (centrePairs_nonempty A) fun p => dist (c p.1) (c p.2)

theorem continuous_labelledCentreSeparation {A : Type*} [Fintype A] [Nontrivial A] :
    Continuous (labelledCentreSeparation (A := A)) :=
  Continuous.finset_inf'_apply (centrePairs_nonempty A) fun p _ =>
    (continuous_apply p.1).dist (continuous_apply p.2)

theorem labelledCentreSeparation_le_dist {A : Type*} [Fintype A] [Nontrivial A]
    (c : A → Spatial) {a b : A} (hab : a ≠ b) :
    labelledCentreSeparation c ≤ dist (c a) (c b) :=
  Finset.inf'_le _ ((mem_centrePairs (a, b)).mpr hab)

theorem labelledCentreSeparation_attained {A : Type*} [Fintype A] [Nontrivial A]
    (c : A → Spatial) : ∃ a b, a ≠ b ∧ dist (c a) (c b) = labelledCentreSeparation c := by
  obtain ⟨⟨a, b⟩, hab, hEq⟩ := (centrePairs A).exists_mem_eq_inf' (centrePairs_nonempty A)
    (fun p => dist (c p.1) (c p.2))
  exact ⟨a, b, (mem_centrePairs (a, b)).mp hab, hEq.symm⟩

/-- Fixed labelled nuclear offsets and a strict energy bound are kept on
the path into the shell. The hypothesis is a one-step physical halving
property for this offset family, at the same energy threshold. -/
theorem exists_groundEnergy_fixedShape_entrance_in_shell_of_halving
    {A : Type*} [Fintype A] [Nontrivial A] (m : Molecule) (ν : Fin m.nuclei → A)
    (mark : A → Fin m.nuclei) (q : Positions m.nuclei) (D : ℝ)
    {T : ℝ} (hT : 0 < T) (Y : Configuration m) :
    let r (W : Configuration m) := labelledCentreSeparation (fun a => W.val (mark a))
    let U := {W : Configuration m | groundEnergy m W < D ∧ ∀ i, W.val i = q i + W.val (mark (ν i))}
    Y ∈ U → 2 * T ≤ r Y →
    (∀ W ∈ U, 2 * T ≤ r W → ∃ Z, JoinedIn U W Z ∧ r Z ≤ r W / 2) →
    ∃ Z, JoinedIn U Y Z ∧ r Z ∈ Ioo T (2 * T) := by
  intro r U hY hFar hHalf
  have hMark : Continuous (fun (W : Configuration m) (a : A) => W.val (mark a)) :=
    continuous_pi fun a => (continuous_apply (mark a)).comp continuous_subtype_val
  exact exists_joinedIn_open_shell_of_radius_halving
    (continuous_labelledCentreSeparation.comp hMark).continuousOn hT hY hFar hHalf

end Isomerization
