import Isomerization.AssignmentNeutralExpansion
import Isomerization.DecoupledDipoleTranslation

open scoped InnerProductSpace

noncomputable section
namespace Isomerization

set_option maxHeartbeats 8000000 in
/-- The dispersion term used by the physical expansion is exactly the
reduced-inverse pairing at the untranslated reference shapes. -/
theorem AssignmentNeutralDispersionModel.eq_at_zero_centers {n : ℕ} {ι : Type*} [Fintype ι]
    {m : Molecule} {ν : Fin m.nuclei → Bool} {σ : Fin n → Bool}
    {Z₁ : Configuration (nuclearFragment m ν false)} {Z₂ : Configuration (nuclearFragment m ν true)}
    {h₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons}
    {h₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons}
    {u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card}
    {v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card)}
    {D : (Bool → Spatial) → {e : Spatial // ‖e‖ = 1} → PiLp 2 (fun _ : ι => ℂ) → ℂ}
    (hD : AssignmentNeutralDispersionModel m ν σ Z₁ Z₂ h₁ h₂ u v D)
    (c : Bool → Spatial) (e : {e : Spatial // ‖e‖ = 1}) (z : PiLp 2 (fun _ : ι => ℂ)) :
    D c e z = D (fun _ => 0) e z := by
  classical
  let S := electronicRegionIndices (some ∘ σ) false
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let hZ₁ := fragmentBindingCondition_of_le_charge m₁ Z₁ h₁
  let hZ₂ := fragmentBindingCondition_of_le_charge m₂ Z₂ h₂
  let J := fullProductAmbientEmbedding S
  obtain ⟨W₀, _, hW₀, _, _⟩ := hD (fun _ => 0) e
  have hWzero : AssignmentReferenceDipoleSource S 0 e.val (fragmentShapeDipole m ν false Z₁)
      (fragmentShapeDipole m ν true Z₂) u v W₀ := by
    intro a s
    simpa only [ite_self, Pi.zero_apply] using hW₀ a s
  obtain ⟨g₀, hg₀, hReferenceGap⟩ :=
    exists_boundDecoupledTwoFragmentEnergy_ge_productGroundDefect m₁ Z₁ m₂ Z₂ S hZ₁ hZ₂
  obtain ⟨U₀, hU₀, _, _⟩ := exists_fullDecoupledAmbientReducedInverse_of_gap m₁ Z₁ m₂ Z₂ S hZ₁ hZ₂ hg₀ hReferenceGap
  obtain ⟨g, hg, hGap⟩ := exists_boundDecoupledFragmentProductGap_translate_uniform m₁ Z₁ m₂ Z₂ S hZ₁ hZ₂
  have hPairing (a : Bool → Spatial) : D a e z = inner ℂ (W₀ z) (J (U₀ (W₀ z)).val) := by
    let Y₁ := translate m₁ (a false) Z₁
    let Y₂ := translate m₂ (a true) Z₂
    let hY₁ := fragmentBindingCondition_of_le_charge m₁ Y₁ h₁
    let hY₂ := fragmentBindingCondition_of_le_charge m₂ Y₂ h₂
    let p := productTranslationVector S (a false) (a true)
    obtain ⟨W, U, hW, hU, hDa⟩ := hD a e
    have hTw : translateAmbientSpinor p (W₀ z) = W z := by
      apply translateAmbientSpinor_groundDipoleSource S (0 : Positions n) p e.val
        (fragmentShapeDipole m ν false Z₁) (fragmentShapeDipole m ν true Z₂)
        Finset.univ (fun i => z i) u v (W₀ z) (W z) (hWzero z)
      simpa only [zero_add] using hW z
    have hE : fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S = fullProductGroundEnergy m₁ Z₁ m₂ Z₂ S := by
      simp only [fullProductGroundEnergy, Y₁, Y₂, fragmentGroundEnergy_translate]
    have hPair := (fullDecoupledWeakInverse_translate m₁ Z₁ m₂ Z₂ S (a false) (a true)
      hZ₁ hZ₂ hY₁ hY₂ hg₀ hg hReferenceGap (hGap _ _ hY₁ hY₂) U₀ U
      (fun f w => hU₀ f w.val) (fun f w => hE.symm ▸ hU f w.val)).2 (W₀ z) (W₀ z)
    calc
      D a e z = inner ℂ (W z) (J (U (W z)).val) := hDa z
      _ = inner ℂ (W₀ z) (J (U₀ (W₀ z)).val) := by
        change inner ℂ (translateAmbientSpinor p (W₀ z)) (J (U (translateAmbientSpinor p (W₀ z))).val) = _ at hPair
        simpa only [hTw] using hPair
  exact (hPairing c).trans (hPairing (fun _ => 0)).symm

/-- Center independence gives an expansion with the same coefficient for
every placement of the reference fragments. -/
theorem AssignmentNeutralExpansionBound.zero_centers {n : ℕ} {ι : Type*} [Fintype ι]
    {m : Molecule} {ν : Fin m.nuclei → Bool} {σ : Fin n → Bool}
    {Z₁ : Configuration (nuclearFragment m ν false)} {Z₂ : Configuration (nuclearFragment m ν true)}
    {h₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons}
    {h₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons}
    {u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card}
    {v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card)}
    {D : (Bool → Spatial) → {e : Spatial // ‖e‖ = 1} → PiLp 2 (fun _ : ι => ℂ) → ℂ}
    {energy : Configuration m → (Bool → Spatial) → ℝ → ℝ} {C r₀ : ℝ}
    (hD : AssignmentNeutralDispersionModel m ν σ Z₁ Z₂ h₁ h₂ u v D)
    (hBound : AssignmentNeutralExpansionBound m ν σ Z₁ Z₂ u v D energy C r₀) :
    AssignmentNeutralExpansionBound m ν σ Z₁ Z₂ u v (fun _ => D (fun _ => 0)) energy C r₀ := by
  have hEq : D = fun _ => D (fun _ => 0) := funext (fun c =>
    funext (fun e => funext (hD.eq_at_zero_centers c e)))
  exact hEq ▸ hBound

end Isomerization
