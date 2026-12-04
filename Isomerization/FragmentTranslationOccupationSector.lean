import Isomerization.ClusterOccupationGeometry
import Isomerization.ClusterDirichletDomain
import Isomerization.FragmentTranslationFormEquiv

open Function Metric Set
open scoped BigOperators ContDiff

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- For a radius inside the rigid translation core, assignment-cell
membership is exactly preserved by translating the labelled centres. -/
theorem fragmentTranslationPositions_mem_clusterAssignmentCell_iff
    {r s : ℝ} (hr : 0 < r) (hs : s ≤ r / 8) (c y : ι → Spatial)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (hF : Injective (fragmentTranslationMap r c y)) (σ : Fin n → ι) (x : Positions n) :
    fragmentTranslationPositions r c y x ∈ clusterAssignmentCell s (c + y) σ ↔
      x ∈ clusterAssignmentCell s c σ := by
  change (∀ i, dist (fragmentTranslationMap r c y (x i)) (c (σ i) + y (σ i)) < s) ↔
    (∀ i, dist (x i) (c (σ i)) < s)
  constructor
  · intro hx i
    let z := fragmentTranslationMap r c y (x i)
    let w := z - y (σ i)
    have hw : dist w (c (σ i)) < s := by
      rw [← dist_add_right w (c (σ i)) (y (σ i))]
      simpa only [w, sub_add_cancel] using hx i
    have hEq : fragmentTranslationMap r c y w = z := by
      rw [fragmentTranslationMap_eq_on_core r hr c y hSep (σ i) w (hw.le.trans hs)]
      exact sub_add_cancel z (y (σ i))
    exact hF hEq ▸ hw
  · intro hx i
    rw [fragmentTranslationMap_eq_on_core r hr c y hSep (σ i) (x i) ((hx i).le.trans hs),
      dist_add_right]
    exact hx i

/-- The translated open assignment cell is the exact image of the
reference cell under the actual electronic coordinate map. -/
theorem fragmentTranslationPositions_image_clusterAssignmentCell
    {r s : ℝ} (hr : 0 < r) (hs : s ≤ r / 8) (c y : ι → Spatial)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (hF : Bijective (fragmentTranslationMap r c y)) (σ : Fin n → ι) :
    fragmentTranslationPositions r c y '' clusterAssignmentCell s c σ =
      clusterAssignmentCell s (c + y) σ := by
  have hPre : fragmentTranslationPositions r c y ⁻¹' clusterAssignmentCell s (c + y) σ =
      clusterAssignmentCell s c σ :=
    Set.ext fun x => fragmentTranslationPositions_mem_clusterAssignmentCell_iff hr hs c y hSep hF.1 σ x
  rw [← hPre, Set.image_preimage_eq _ (fragmentTranslationPositions_bijective r c y hF).2]

/-- Electron occupation counts do not change when all assignment cells
are moved by the same invertible fragment translation. -/
theorem fragmentTranslationPositions_mem_clusterOccupationSector_iff
    {r s : ℝ} (hr : 0 < r) (hs : s ≤ r / 8) (c y : ι → Spatial)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (hF : Injective (fragmentTranslationMap r c y)) (q : ElectronAllocation ι n) (x : Positions n) :
    fragmentTranslationPositions r c y x ∈ clusterOccupationSector s (c + y) q ↔
      x ∈ clusterOccupationSector s c q := by
  simp only [mem_clusterOccupationSector,
    fragmentTranslationPositions_mem_clusterAssignmentCell_iff hr hs c y hSep hF]

/-- The actual coordinate map sends the complete fixed-occupation
Dirichlet sector onto the sector for the displaced centres. -/
theorem fragmentTranslationPositions_image_clusterOccupationSector
    {r s : ℝ} (hr : 0 < r) (hs : s ≤ r / 8) (c y : ι → Spatial)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (hF : Bijective (fragmentTranslationMap r c y)) (q : ElectronAllocation ι n) :
    fragmentTranslationPositions r c y '' clusterOccupationSector s c q =
      clusterOccupationSector s (c + y) q := by
  have hPre : fragmentTranslationPositions r c y ⁻¹' clusterOccupationSector s (c + y) q =
      clusterOccupationSector s c q :=
    Set.ext fun x => fragmentTranslationPositions_mem_clusterOccupationSector_iff hr hs c y hSep hF.1 q x
  rw [← hPre, Set.image_preimage_eq _ (fragmentTranslationPositions_bijective r c y hF).2]

/-- Every occupied coordinate is rigid in the open reference sector,
so the full electronic Jacobian there is one. -/
theorem fragmentTranslationJacobian_eq_one_on_clusterOccupationSector
    {r s : ℝ} (hr : 0 < r) (hs : s ≤ r / 8) (c y : ι → Spatial)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (q : ElectronAllocation ι n) {x : Positions n} (hx : x ∈ clusterOccupationSector s c q) :
    fragmentTranslationJacobian r c y x = 1 := by
  obtain ⟨σ, _, hσ⟩ := (mem_clusterOccupationSector s c q x).mp hx
  unfold fragmentTranslationJacobian
  calc
    _ = ∏ _ : Fin n, (1 : ℝ) := Finset.prod_congr rfl fun i _ =>
      fragmentTranslationMap_jacobian_eq_one_on_core r hr c y hSep (σ i) (x i) ((hσ i).trans_le hs)
    _ = _ := Finset.prod_const_one

/-- Smooth supported fermionic trial states are carried exactly between
the laboratory and reference occupation sectors by the weighted pullback. -/
theorem fragmentTranslationFormCore_mem_clusterOccupationSector_iff
    {r s : ℝ} (hr : 0 < r) (hs : s ≤ r / 8) (c y : ι → Spatial)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (H : Spatial ≃ₜ Spatial) (hH : (H : Spatial → Spatial) = fragmentTranslationMap r c y)
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z)
    (q : ElectronAllocation ι n) (ψ : FermionFormCore n) :
    fragmentTranslationFormCore r c y H hH hJ ψ ∈ fermionCoreSupportedIn (clusterOccupationSector s c q) ↔
      ψ ∈ fermionCoreSupportedIn (clusterOccupationSector s (c + y) q) := by
  have hF : Bijective (fragmentTranslationMap r c y) := hH ▸ H.bijective
  have hValue (σ : Spins n) (x : Positions n) :
      (fragmentTranslationFormCore r c y H hH hJ ψ).val σ x ≠ 0 ↔
        ψ.val σ (fragmentTranslationPositions r c y x) ≠ 0 := by
    change Real.sqrt (fragmentTranslationJacobian r c y x) •
      ψ.val σ (fragmentTranslationPositions r c y x) ≠ 0 ↔ _
    exact smul_ne_zero_iff_right (Real.sqrt_pos.mpr (fragmentTranslationJacobian_pos r c y hJ x)).ne'
  constructor
  · intro hψ σ x hx
    obtain ⟨z, rfl⟩ := (fragmentTranslationPositions_bijective r c y hF).2 x
    exact (fragmentTranslationPositions_mem_clusterOccupationSector_iff hr hs c y hSep hF.1 q z).2
      (hψ σ z ((hValue σ z).2 hx))
  · intro hψ σ x hx
    exact (fragmentTranslationPositions_mem_clusterOccupationSector_iff hr hs c y hSep hF.1 q x).1
      (hψ σ (fragmentTranslationPositions r c y x) ((hValue σ x).1 hx))

/-- The continuous form-domain pullback maps the closed laboratory
Dirichlet domain exactly onto the closed reference Dirichlet domain. -/
theorem fragmentTranslationFormEquiv_image_closedDirichletOccupationSector
    {r s : ℝ} (hr : 0 < r) (hs : s ≤ r / 8) (c y : ι → Spatial)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (H : Spatial ≃ₜ Spatial) (hH : (H : Spatial → Spatial) = fragmentTranslationMap r c y)
    (hInvSmooth : ContDiff ℝ ∞ (H.symm : Spatial → Spatial))
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z)
    (L : sobolevGraphClosure n ≃L[ℂ] sobolevGraphClosure n)
    (hCore : ∀ ψ, L (formCoreToClosure n ψ) =
      formCoreToClosure n (fragmentTranslationFormCore r c y H hH hJ ψ))
    (q : ElectronAllocation ι n) :
    L '' (closedDirichletFormDomain (clusterOccupationSector s (c + y) q) : Set (sobolevGraphClosure n)) =
      (closedDirichletFormDomain (clusterOccupationSector s c q) : Set (sobolevGraphClosure n)) := by
  let A := clusterOccupationSector s c q
  let B := clusterOccupationSector s (c + y) q
  let T := fragmentTranslationFormCore (n := n) r c y H hH hJ
  let S (D : Set (Positions n)) := formCoreToClosure n '' (fermionCoreSupportedIn D : Set (FermionFormCore n))
  have hSupports (ψ : FermionFormCore n) : T ψ ∈ fermionCoreSupportedIn A ↔ ψ ∈ fermionCoreSupportedIn B :=
    fragmentTranslationFormCore_mem_clusterOccupationSector_iff hr hs c y hSep H hH hJ q ψ
  have hImage : L '' S B = S A := by
    ext w
    constructor
    · rintro ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
      exact ⟨T ψ, (hSupports ψ).2 hψ, (hCore ψ).symm⟩
    · rintro ⟨ψ, hψ, rfl⟩
      obtain ⟨φ, hφ⟩ := fragmentTranslationFormCore_surjective (n := n) r c y H hH hInvSmooth hJ ψ
      exact ⟨formCoreToClosure n φ, ⟨φ, (hSupports φ).1 (hφ.symm ▸ hψ), rfl⟩,
        (hCore φ).trans (congrArg (formCoreToClosure n) hφ)⟩
  rw [closedDirichletFormDomain_carrier, closedDirichletFormDomain_carrier]
  change L.toHomeomorph '' closure (S B) = closure (S A)
  rw [L.toHomeomorph.image_closure]
  exact congrArg closure hImage

end Isomerization
