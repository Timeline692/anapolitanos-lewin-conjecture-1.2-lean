import Isomerization.NeutralDispersionRayleigh

open MeasureTheory Filter
open scoped BigOperators InnerProductSpace

noncomputable section
namespace Isomerization

set_option maxHeartbeats 6500000 in
/-- Once the actual dipole multiplier sends each nonzero ground vector
outside the ground span, the genuine reduced-inverse dispersion is
positive on every nonzero coefficient vector. -/
theorem AssignmentNeutralDispersionModel.pos_of_dipole_noninvariance
    {n : ℕ} {ι : Type*} [Fintype ι]
    {m : Molecule} {ν : Fin m.nuclei → Bool} {σ : Fin n → Bool}
    {Z₁ : Configuration (nuclearFragment m ν false)} {Z₂ : Configuration (nuclearFragment m ν true)}
    {h₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons}
    {h₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons}
    {u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card}
    {v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card)}
    {D : (Bool → Spatial) → {e : Spatial // ‖e‖ = 1} → PiLp 2 (fun _ : ι => ℂ) → ℂ}
    (hD : AssignmentNeutralDispersionModel m ν σ Z₁ Z₂ h₁ h₂ u v D)
    (hCoords : AssignmentZeroCentreGroundCoordinates m ν σ Z₁ Z₂ h₁ h₂ u v)
    (hn₁ : 0 < (electronicRegionIndices (some ∘ σ) false).card)
    (hn₂ : 0 < n - (electronicRegionIndices (some ∘ σ) false).card)
    (c : Bool → Spatial) (e : {e : Spatial // ‖e‖ = 1}) (z : PiLp 2 (fun _ : ι => ℂ)) (hz : z ≠ 0) :
    let S := electronicRegionIndices (some ∘ σ) false
    let m₁ := nuclearFragment m ν false
    let m₂ := nuclearFragment m ν true
    let Y₁ := translate m₁ 0 Z₁
    let Y₂ := translate m₂ 0 Z₂
    let hb₁ := fragmentBindingCondition_of_le_charge m₁ Y₁ h₁
    let hb₂ := fragmentBindingCondition_of_le_charge m₂ Y₂ h₂
    let K := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let W := productDipoleMultiplier S e.val (fragmentShapeDipole m ν false Z₁)
      (fragmentShapeDipole m ν true Z₂)
    (∀ (q : K) (f : FermionAmbientL2 n), q ≠ 0 →
      (∀ s, (f s : Positions n → ℂ) =ᵐ[volume] fun x => W x • q.val s x) → f ∉ K) →
    0 < (D c e z).re := by
  intro S m₁ m₂ Y₁ Y₂ hb₁ hb₂ K φ hOutside
  let P := fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let J := fullProductAmbientEmbedding S
  let d₁ := fragmentShapeDipole m ν false Z₁
  let d₂ := fragmentShapeDipole m ν true Z₂
  obtain ⟨a, ha⟩ := hCoords
  let q : K := a z
  have hq : q ≠ 0 := by
    intro h
    exact hz (a.injective (h.trans (map_zero a).symm))
  obtain ⟨f, hf, hfMultiplier⟩ :=
    exists_physical_productDipole_source m₁ Y₁ m₂ Y₂ S hn₁ hn₂ h₁ h₂ hb₁ hb₂ e.val d₁ d₂ q
  have hfOutside : f ∉ K := hOutside q f hq hfMultiplier
  have hProjected : f - P f ≠ 0 := by
    intro h
    have hOriginal : f = P f := sub_eq_zero.mp h
    apply hfOutside
    have hIn : P f ∈ K := by
      letI : FiniteDimensional ℂ (fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂) :=
        finiteDimensional_fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
      letI : CompleteSpace (fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂) :=
        FiniteDimensional.complete ℂ (fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂)
      change fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂ f ∈ K
      rw [fullProductAmbientGroundProjection_eq_starProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂]
      exact (fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂).starProjection_apply_mem f
    exact hOriginal ▸ hIn
  rw [hD.eq_at_zero_centers c e z]
  obtain ⟨W, U, hW, hU, hPair⟩ := hD (fun _ => 0) e
  have hWF : W z = f := by
    apply PiLp.ext
    intro s
    apply Lp.ext
    have hG := assignmentGroundProductSum_ae σ (fun _ => 0) Finset.univ (fun i => z i) u v s
    have hqFormula : q.val = assignmentGroundProductSum σ (fun _ => 0) Finset.univ (fun i => z i) u v :=
      ha z
    rw [← hqFormula] at hG
    filter_upwards [hW z s, hfMultiplier s, hG] with x h₁x h₂x h₃x
    rw [h₁x, h₂x, h₃x]
    have hZero : x - (fun _ : Fin n => (0 : Spatial)) = x := sub_zero x
    simp only [groundDipoleSourceSpinor, productDipoleMultiplier, ite_self, hZero, d₁, d₂]
    rfl
  have hEnergy : fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S = fullProductGroundEnergy m₁ Z₁ m₂ Z₂ S := by
    simp only [Y₁, Y₂, fullProductGroundEnergy, fragmentGroundEnergy_translate]
  have hWeak (w : fullProductFormDomain S) :
      fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S (fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S)
        w (U f).val = inner ℂ (J w) (f - P f) := by
    rw [hEnergy]
    exact hU f w
  rw [hPair z, hWF]
  exact fullDecoupledReducedWeakSolution_pairing_pos_of_complement m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    f hf (U f) hWeak hProjected

end Isomerization
