import Isomerization.MultiClusterCountedSpectatorTransport
import Isomerization.OppositeNeutralReferenceRay

noncomputable section
namespace Isomerization

variable {ι : Type*} [DecidableEq ι]

/-- At the end of the opposite-charge insertion, every pair other than
the new attractive pair retains a separation at least the lesser of the
old core separation and the spectator clearance. -/
theorem oppositeNeutral_inserted_layout_separation
    (c : ι → Spatial) {a b : ι} (hab : a ≠ b) (hCore : c a ≠ c b)
    (k : SpectatorOutsidePairIndex a b)
    (target : SpectatorOutsidePairIndex a b → Spatial)
    {H s : ℝ} (hH : 0 < H) (hs : 0 ≤ s) (hPair : dist (c a) (c b) ≤ H)
    (hTargetCore : ∀ j, 3 * H ≤ dist (target j) (c a))
    (hTargetPair : Pairwise fun i j => 2 * H ≤ dist (target i) (target j))
    (hTargetFar : ∀ j ≠ k, H ≤ dist (oppositeNeutralReferenceRay (c a) (c b) s) (target j)) :
    let C := spectatorCentreLayout c a b target
    let d := ionicMovedCentres C k.val (oppositeNeutralReferenceRay (c a) (c b) s - C k.val)
    ∀ i j : ι, i ≠ j → ¬ (i = a ∧ j = k.val) → ¬ (i = k.val ∧ j = a) →
      min H (dist (c a) (c b)) ≤ dist (d i) (d j) := by
  intro C d
  let D := min H (dist (c a) (c b))
  have hD₁ : D ≤ H := min_le_left _ _
  have hD₂ : D ≤ dist (c a) (c b) := min_le_right _ _
  have hFixed (j : ι) (hjk : j ≠ k.val) : d j = C j := by
    simp only [d, ionicMovedCentres, if_neg hjk, add_zero]
  have hMove : d k.val = oppositeNeutralReferenceRay (c a) (c b) s := by
    change C k.val + (if k.val = k.val then oppositeNeutralReferenceRay (c a) (c b) s - C k.val else 0) = _
    rw [if_pos rfl, add_comm, sub_add_cancel]
  have hA : d a = c a :=
    (hFixed a k.property.1.symm).trans (spectatorCentreLayout_left _ _ _ _)
  have hB : d b = c b :=
    (hFixed b k.property.2.symm).trans (spectatorCentreLayout_right _ _ _ _ hab)
  have hExt (j : SpectatorOutsidePairIndex a b) (hjk : j ≠ k) : d j.val = target j :=
    (hFixed j.val (fun he => hjk (Subtype.ext he))).trans (spectatorCentreLayout_spectator _ _ _ _ _)
  have hKA (j : ι) (hja : j ≠ a) (hjk : j ≠ k.val) : D ≤ dist (d k.val) (d j) := by
    by_cases hjb : j = b
    · subst j
      rw [hMove, hB, dist_oppositeNeutralReferenceRay_companion hCore hs]
      linarith only [hD₂, hs]
    let j' : SpectatorOutsidePairIndex a b := ⟨j, hja, hjb⟩
    have hjk' : j' ≠ k := fun he => hjk (congrArg Subtype.val he)
    rw [hMove, show d j = target j' from hExt j' hjk']
    exact hD₁.trans (hTargetFar j' hjk')
  have hOutsideCore (j : SpectatorOutsidePairIndex a b) (hjk : j ≠ k) :
      H ≤ dist (d a) (d j.val) ∧ H ≤ dist (d b) (d j.val) := by
    rw [hA, hB, hExt j hjk]
    have hAbs := hTargetCore j
    have hTri := dist_triangle (target j) (c b) (c a)
    rw [dist_comm (target j) (c b), dist_comm (c b) (c a)] at hTri
    exact ⟨by rw [dist_comm]; linarith only [hAbs, hH],
      by linarith only [hAbs, hTri, hPair, hH]⟩
  intro i j hij hNo₁ hNo₂
  by_cases hik : i = k.val
  · subst i
    exact hKA j (fun he => hNo₂ ⟨rfl, he⟩) hij.symm
  by_cases hjk : j = k.val
  · subst j
    rw [dist_comm (d i) (d k.val)]
    exact hKA i (fun he => hNo₁ ⟨he, rfl⟩) hik
  by_cases hia : i = a
  · subst i
    by_cases hjb : j = b
    · subst j
      simpa only [hA, hB] using hD₂
    let j' : SpectatorOutsidePairIndex a b := ⟨j, hij.symm, hjb⟩
    exact hD₁.trans (hOutsideCore j' (fun he => hjk (congrArg Subtype.val he))).1
  by_cases hja : j = a
  · subst j
    rw [dist_comm (d i) (d a)]
    by_cases hib : i = b
    · subst i
      simpa only [hA, hB] using hD₂
    let i' : SpectatorOutsidePairIndex a b := ⟨i, hia, hib⟩
    exact hD₁.trans (hOutsideCore i' (fun he => hik (congrArg Subtype.val he))).1
  by_cases hib : i = b
  · subst i
    let j' : SpectatorOutsidePairIndex a b := ⟨j, hja, hij.symm⟩
    exact hD₁.trans (hOutsideCore j' (fun he => hjk (congrArg Subtype.val he))).2
  by_cases hjb : j = b
  · subst j
    rw [dist_comm (d i) (d b)]
    let i' : SpectatorOutsidePairIndex a b := ⟨i, hia, hib⟩
    exact hD₁.trans (hOutsideCore i' (fun he => hik (congrArg Subtype.val he))).2
  let i' : SpectatorOutsidePairIndex a b := ⟨i, hia, hib⟩
  let j' : SpectatorOutsidePairIndex a b := ⟨j, hja, hjb⟩
  have hi' : d i = target i' := hExt i' (fun he => hik (congrArg Subtype.val he))
  have hj' : d j = target j' := hExt j' (fun he => hjk (congrArg Subtype.val he))
  rw [hi', hj']
  exact hD₁.trans ((by linarith only [hH] : H ≤ 2 * H).trans
    (hTargetPair (fun he => hij (congrArg Subtype.val he))))

end Isomerization
