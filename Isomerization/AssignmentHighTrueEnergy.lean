import Isomerization.HighBlockConfigurationBridge
import Isomerization.AssignmentSourceWitness
import Isomerization.AssignmentHighEnergyPerturbation

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

noncomputable section
namespace Isomerization

set_option maxHeartbeats 1000000 in
/-- The physical high inverse and its correction at the true occupation energy
for one assignment and all unit coefficient vectors in the low span. -/
def AssignmentHighSchurAtTrueEnergy
    {n : ℕ} {ι : Type*} [Fintype ι] (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true)) (σ : Fin n → Bool)
    (hZ₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons)
    (hZ₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons)
    (u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card)
    (v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card))
    (K : ℝ) (c : Bool → Spatial) (Y : Configuration m) (e : Spatial) (r : ℝ)
    (hr : 10 * sourceScale m ν Z₁ Z₂ ≤ r) (he : ‖e‖ = 1) (hsep : c true - c false = r • e)
    (hY₁ : nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) Z₁)
    (hY₂ : nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂) : Prop :=
  let q := clusterAssignmentAllocation σ
  let S := electronicRegionIndices (some ∘ σ) false
  let R := 8 * (r / 10)
  let ρ := r / 10
  let H := FermionAmbientL2 n
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let Y₁ := translate m₁ (c false) Z₁
  let Y₂ := translate m₂ (c true) Z₂
  let hb₁ := fragmentBindingCondition_of_le_charge m₁ Y₁ hZ₁
  let hb₂ := fragmentBindingCondition_of_le_charge m₂ Y₂ hZ₂
  let cpos : Positions n := fun i => if i ∈ S then c false else c true
  let T := ambientScaledProductBallCutoff cpos R
  let K₀ := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  letI : FiniteDimensional ℂ K₀ := finiteDimensional_fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let P := cutoffRangeProjection K₀ T
  let Q := HighCellDomain S ρ c σ P
  let J := HighCellCoupling S ρ c σ P
  let J₀ := fullProductAmbientEmbedding S
  let Q₀ := fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
  let G := closedDirichletGroundEnergy m Y (clusterOccupationSector ρ c q)
  let hd := half_pos_of_sourceScale_le m ν Z₁ Z₂ hr
  let hGeo := clusterAssignment_tenth_geometry c e (by linarith only [hd]) he hsep
  let hNear := fun j => (dist_le_sourceScale m Y ν Z₁ Z₂ c hY₁ hY₂ j).trans
    (sourceScale_le_tenth m ν Z₁ Z₂ hr)
  let V := ambientAssignmentCrossOperator m Y ν hd c q hGeo.2.2.1 hNear
  ∃ U₀ : H →L[ℂ] Q₀, ∃ U : H →L[ℂ] Q,
    (∀ t (w : fullProductFormDomain S), fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E w (U₀ t).val =
      inner ℂ (J₀ w) (t - fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂ t)) ∧
    (∀ f (w : Q), HighCellInteracting m Y hGeo.1 c q hGeo.2.2.2.1 σ rfl S rfl G w.val (U f).val =
      inner ℂ (J w) f) ∧
    ∀ z : PiLp 2 (fun _ : ι => ℂ), ‖z‖ = 1 →
      let Uground := assignmentGroundProductSum σ c Finset.univ (fun i => z i) u v
      let x := V (T Uground)
      ∃ p : fullProductFormDomain S, ∃ b w : H,
        J₀ p = Uground ∧
        (∀ w' : fullProductFormDomain S, fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E w'
          ((fullProductScaledGroundBallFormCutoff S (c false) (c true) (cutoffRadius_pos m ν Z₁ Z₂ hr)) p) =
            inner ℂ (J₀ w') b) ∧
        (∀ s, (w s : Positions n → ℂ) =ᵐ[volume] groundDipoleSourceSpinor S cpos e
          (fragmentShapeDipole m ν false Z₁) (fragmentShapeDipole m ν true Z₂)
          Finset.univ (fun i => z i) u v s) ∧
        ‖inner ℂ (b + x) ((J.comp U) (b + x)) -
          (r⁻¹ ^ 6 : ℝ) • inner ℂ w (J₀ (U₀ w).val)‖ ≤ K * r⁻¹ ^ 7

/-- The inverse-seventh Schur constant depends only on the supplied numerical
bounds for the physical source, the energy shift and the complementary inverse. -/
def assignmentHighSchurErrorConst (As Bs M I g C : ℝ) : ℝ :=
  (As + Bs + M) * (I / (((g / 2) / 2) * (g / 2))) * (As + Bs + M) +
    (As + Bs) * (g / 2)⁻¹ * (As + Bs + M) + M * (g / 2)⁻¹ * (As + Bs) + C / (4 / 5)

theorem assignmentHighSchurErrorConst_nonneg (As Bs M I g C : ℝ)
    (hAs : 0 ≤ As) (hBs : 0 ≤ Bs) (hM : 0 ≤ M) (hI : 0 ≤ I) (hg : 0 < g) (hC : 0 ≤ C) :
    0 ≤ assignmentHighSchurErrorConst As Bs M I g C := by
  unfold assignmentHighSchurErrorConst
  positivity

set_option maxHeartbeats 4000000 in
/-- The high Schur comparison uses one numerical error constant for any
orientation with the same bounds for the matched physical sources. -/
theorem assignmentHighSchur_trueEnergy_of_sourcePackage
    {n : ℕ} {ι : Type*} [Fintype ι] (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true)) (σ : Fin n → Bool)
    (hocc₁ : (electronicRegionIndices (some ∘ σ) false).card = (nuclearFragment m ν false).electrons)
    (hocc₂ : n - (electronicRegionIndices (some ∘ σ) false).card = (nuclearFragment m ν true).electrons)
    (u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card)
    (v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card))
    {C A M g R₀ I As Bs : ℝ} (hC : 0 ≤ C) (hg : 0 < g)
    (hBundle : HighBlockBundleC (nuclearFragment m ν false) Z₁ (nuclearFragment m ν true) Z₂
      (electronicRegionIndices (some ∘ σ) false) hocc₁.le hocc₂.le
      (fragmentShapeDipole m ν false Z₁) (fragmentShapeDipole m ν true Z₂) u v C A M g R₀)
    (hPackage : AssignmentSourcePackageAt m ν Z₁ Z₂ σ u v M As Bs) :
    ∀ (c : Bool → Spatial) (Y : Configuration m) (e : Spatial) (r : ℝ),
      (hr : 10 * sourceScale m ν Z₁ Z₂ ≤ r) → R₀ ≤ 8 * (r / 10) →
      (he : ‖e‖ = 1) → (hsep : c true - c false = r • e) →
      (hY₁ : nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) Z₁) →
      (hY₂ : nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂) →
      let q := clusterAssignmentAllocation σ
      let δ := clusterCrossNormBound m n (r / 2) + |closedDirichletGroundEnergy m Y
        (clusterOccupationSector (r / 10) c q) - clusterOccupationThreshold m Y ν q|
      δ ≤ g / 4 → δ ≤ I * r⁻¹ →
      AssignmentHighSchurAtTrueEnergy m ν Z₁ Z₂ σ hocc₁.le hocc₂.le u v (assignmentHighSchurErrorConst As Bs M I g C) c Y e r hr he hsep hY₁ hY₂ := by
  classical
  let τ : ℝ := 4 / 5
  intro c Y e r hr hR he hsep hY₁ hY₂ _ δ hSmall hRate
  unfold AssignmentHighSchurAtTrueEnergy
  intro q S R ρ H m₁ m₂ Y₁ Y₂ hb₁ hb₂ cpos T K₀ P Q J J₀ Q₀ E G hd hGeo hNear V
  letI : FiniteDimensional ℂ K₀ := finiteDimensional_fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  have hr₁ : (1 : ℝ) ≤ r := by linarith only [hr, half_le_sourceScale m ν Z₁ Z₂]
  have hE : clusterOccupationThreshold m Y ν q = E :=
    (clusterOccupationThreshold_assignment_eq_fullProductGroundEnergy m Y ν σ).trans
      (congrArg₂ (fun F₁ F₂ => fullProductGroundEnergy m₁ F₁ m₂ F₂ S) hY₁ hY₂)
  have hShift : E + (G - E) = G := (add_comm E _).trans (sub_add_cancel G E)
  have hSmall' : clusterCrossNormBound m n (r / 2) + |G - E| ≤ g / 4 :=
    (congrArg (fun E' => clusterCrossNormBound m n (r / 2) + |G - E'| ≤ g / 4) hE).mp hSmall
  have hRate' : clusterCrossNormBound m n (r / 2) + |G - E| ≤ I * r⁻¹ :=
    (congrArg (fun E' => clusterCrossNormBound m n (r / 2) + |G - E'| ≤ I * r⁻¹) hE).mp hRate
  have hCutoff : ambientScaledProductBallCutoff (fun i => c (σ i)) R = T :=
    congrArg (fun p => ambientScaledProductBallCutoff p R) (cutoffCentre_eq σ c).symm
  let α := {z : PiLp 2 (fun _ : ι => ℂ) // ‖z‖ = 1}
  have hData := highBlockBundleC_at_configuration m Y ν hBundle σ c rfl hR
    (show R / 8 ≤ ρ by dsimp [R, ρ]; ring_nf; rfl) hY₁ hY₂
  unfold HighBlockAtConfiguration at hData
  dsimp only at hData
  refine hData.elim (fun U₀ hU₀ => hU₀.elim (fun UR hUR => ?_))
  have hFamily (a : α) := hUR.2.2.2.2 e he.le a.val a.property
  let w : α → H := fun a => Classical.choose (hFamily a)
  have hw (a : α) := Classical.choose_spec (hFamily a)
  have hSource (a : α) := hPackage c Y e r hr he hsep hY₁ hY₂ a.val a.property (w a) (hw a).1 (hw a).2.1
  let p : α → fullProductFormDomain S := fun a => Classical.choose (hSource a)
  let b : α → H := fun a => Classical.choose (Classical.choose_spec (hSource a))
  have hs (a : α) := Classical.choose_spec (Classical.choose_spec (hSource a))
  let x : α → H := fun a => V (T (assignmentGroundProductSum σ c Finset.univ (fun i => a.val i) u v))
  let zModel : α → ℂ := fun a => inner ℂ (w a) (J₀ (U₀ (w a)).val)
  have hx' : ∀ a, ‖x a - ((r⁻¹ ^ 3 : ℝ) : ℂ) • T (w a)‖ ≤ Bs * r⁻¹ ^ 4 := by
    intro a
    let Uground := assignmentGroundProductSum σ c Finset.univ (fun i => a.val i) u v
    exact (congrArg (fun L : H →L[ℂ] H => ‖V (L Uground) - ((r⁻¹ ^ 3 : ℝ) : ℂ) • L (w a)‖ ≤
      Bs * r⁻¹ ^ 4) hCutoff).mp (hs a).2.2.2.1
  have hN' : ∀ a, ‖T (w a)‖ ≤ M := by
    intro a
    exact (congrArg (fun L : H →L[ℂ] H => ‖L (w a)‖ ≤ M) hCutoff).mp (hs a).2.2.2.2
  have hSchur := @exists_highBlockSchur_dipole_error n α m Y ν ρ (r / 2) hGeo.1 hd c q hGeo.2.2.1 hGeo.2.2.2.1
    hNear σ rfl S rfl P T (cutoffRangeProjection_inner_left_eq_right K₀ T) b x w zModel E (G - E)
    g r R τ I As Bs C M hg hr₁ (show 0 < τ by norm_num [τ]) hGeo.2.2.2.2
    hSmall' hRate' hC UR hUR.2.2.1 hUR.2.1 hUR.2.2.2.1 hN' (fun a => (hs a).2.2.1) hx'
    (fun a => (hw a).2.2.2)
  refine hSchur.elim (fun U hU => ⟨U₀, U, hUR.1, ?_, ?_⟩)
  · exact (congrArg (fun E' => ∀ f (w : Q),
      HighCellInteracting m Y hGeo.1 c q hGeo.2.2.2.1 σ rfl S rfl E' w.val (U f).val =
        inner ℂ (J w) f) hShift).mp hU.1
  · intro z hz
    let a : α := ⟨z, hz⟩
    exact ⟨p a, b a, w a, (hs a).1, (hs a).2.1, (hw a).1, hU.2 a⟩

set_option maxHeartbeats 4000000 in
/-- At the actual occupation ground energy, the physical high Schur correction
has the sixth-order dipole coefficient with a uniform seventh-order error.
The kinetic weak residual and the physical Coulomb source use the same cutoff.
The constants are chosen before the centres, direction and separation. -/
theorem exists_assignmentHighSchur_trueEnergy_of_perturbation
    {n : ℕ} {ι : Type*} [Fintype ι] (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true)) (σ : Fin n → Bool)
    (hn₁ : 0 < (electronicRegionIndices (some ∘ σ) false).card)
    (hn₂ : 0 < n - (electronicRegionIndices (some ∘ σ) false).card)
    (hocc₁ : (electronicRegionIndices (some ∘ σ) false).card = (nuclearFragment m ν false).electrons)
    (hocc₂ : n - (electronicRegionIndices (some ∘ σ) false).card = (nuclearFragment m ν true).electrons)
    (u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card)
    (v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card))
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁
      (electronicRegionIndices (some ∘ σ) false).card (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂
      (n - (electronicRegionIndices (some ∘ σ) false).card) (v i))
    {C A M g R₀ I : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hg : 0 < g) (hI : 0 ≤ I)
    (hBundle : HighBlockBundleC (nuclearFragment m ν false) Z₁ (nuclearFragment m ν true) Z₂
      (electronicRegionIndices (some ∘ σ) false) hocc₁.le hocc₂.le
      (fragmentShapeDipole m ν false Z₁) (fragmentShapeDipole m ν true Z₂) u v C A M g R₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (c : Bool → Spatial) (Y : Configuration m) (e : Spatial) (r : ℝ),
      (hr : 10 * sourceScale m ν Z₁ Z₂ ≤ r) → R₀ ≤ 8 * (r / 10) →
      (he : ‖e‖ = 1) → (hsep : c true - c false = r • e) →
      (hY₁ : nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) Z₁) →
      (hY₂ : nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂) →
      let q := clusterAssignmentAllocation σ
      let δ := clusterCrossNormBound m n (r / 2) + |closedDirichletGroundEnergy m Y
        (clusterOccupationSector (r / 10) c q) - clusterOccupationThreshold m Y ν q|
      δ ≤ g / 4 → δ ≤ I * r⁻¹ →
      AssignmentHighSchurAtTrueEnergy m ν Z₁ Z₂ σ hocc₁.le hocc₂.le u v K c Y e r hr he hsep hY₁ hY₂ := by
  classical
  have hAll := @exists_assignmentSourcePackage_at n ι _ m ν Z₁ Z₂ σ hn₁ hn₂ hocc₁ hocc₂ u v hu hv M
  refine hAll.elim (fun As hA => hA.elim (fun Bs hPack => ?_))
  have hAs := hPack.1
  have hBs := hPack.2.1
  have hPackage := hPack.2.2
  refine ⟨assignmentHighSchurErrorConst As Bs M I g C,
    assignmentHighSchurErrorConst_nonneg As Bs M I g C hAs hBs hM hI hg hC, ?_⟩
  exact assignmentHighSchur_trueEnergy_of_sourcePackage m ν Z₁ Z₂ σ hocc₁ hocc₂
    u v hC hg hBundle hPackage

set_option maxHeartbeats 1400000 in
/-- The seventh-order error is uniform beyond a separation chosen before the
translations and unit coefficient vector. The true energy shift follows from
the normalized product trial. -/
theorem exists_assignmentHighSchur_trueEnergy
    {n : ℕ} {ι : Type*} [Fintype ι] (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true)) (σ : Fin n → Bool)
    (hn₁ : 0 < (electronicRegionIndices (some ∘ σ) false).card)
    (hn₂ : 0 < n - (electronicRegionIndices (some ∘ σ) false).card)
    (hocc₁ : (electronicRegionIndices (some ∘ σ) false).card = (nuclearFragment m ν false).electrons)
    (hocc₂ : n - (electronicRegionIndices (some ∘ σ) false).card = (nuclearFragment m ν true).electrons)
    (u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card)
    (v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card))
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁
      (electronicRegionIndices (some ∘ σ) false).card (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂
      (n - (electronicRegionIndices (some ∘ σ) false).card) (v i))
    {C A M g R₀ : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hg : 0 < g)
    (hBundle : HighBlockBundleC (nuclearFragment m ν false) Z₁ (nuclearFragment m ν true) Z₂
      (electronicRegionIndices (some ∘ σ) false) hocc₁.le hocc₂.le
      (fragmentShapeDipole m ν false Z₁) (fragmentShapeDipole m ν true Z₂) u v C A M g R₀) :
    ∃ K r₀ : ℝ, 0 ≤ K ∧ ∃ hr₀ : 10 * sourceScale m ν Z₁ Z₂ ≤ r₀,
      ∀ (c : Bool → Spatial) (Y : Configuration m) (e : Spatial) (r : ℝ),
      (hr : r₀ ≤ r) → (he : ‖e‖ = 1) → (hsep : c true - c false = r • e) →
      (hY₁ : nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) Z₁) →
      (hY₂ : nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂) →
      AssignmentHighSchurAtTrueEnergy m ν Z₁ Z₂ σ hocc₁.le hocc₂.le u v K c Y e r (hr₀.trans hr) he hsep hY₁ hY₂ := by
  have hRate := exists_assignmentHighEnergyPerturbation m ν σ Z₁ Z₂ hn₁ hn₂ hocc₁.le hocc₂.le hg
  refine hRate.elim (fun I hI => hI.elim (fun r₁ hBounds => ?_))
  have hSchur := exists_assignmentHighSchur_trueEnergy_of_perturbation m ν Z₁ Z₂ σ hn₁ hn₂ hocc₁ hocc₂
    u v hu hv hC hM hg hBounds.1 hBundle
  refine hSchur.elim (fun K hK => ?_)
  let r₀ := max (10 * sourceScale m ν Z₁ Z₂) (max r₁ ((5 / 4 : ℝ) * R₀))
  have hr₀ : 10 * sourceScale m ν Z₁ Z₂ ≤ r₀ := le_max_left _ _
  refine ⟨K, r₀, hK.1, hr₀, ?_⟩
  intro c Y e r hr he hsep hY₁ hY₂
  have hScale := hr₀.trans hr
  have hr₁ : r₁ ≤ r₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hR₀ : (5 / 4 : ℝ) * R₀ ≤ r₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hR : R₀ ≤ 8 * (r / 10) := by linarith only [hR₀.trans hr]
  have hNear j := (dist_le_sourceScale m Y ν Z₁ Z₂ c hY₁ hY₂ j).trans
    (sourceScale_le_tenth m ν Z₁ Z₂ hScale)
  have hδ := hBounds.2 c Y e r (hr₁.trans hr) he hsep hNear hY₁ hY₂
  exact hK.2 c Y e r hScale hR he hsep hY₁ hY₂ hδ.1 hδ.2

end Isomerization
