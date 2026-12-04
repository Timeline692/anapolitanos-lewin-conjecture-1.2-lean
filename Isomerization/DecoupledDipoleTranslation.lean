import Isomerization.GroundDipoleModelCoherence
import Isomerization.GroundDipoleSourceTail
import Isomerization.GroundCutoffRangeProjection
import Isomerization.FullProductRigidGap

open MeasureTheory Filter
open scoped BigOperators ComplexConjugate ContDiff InnerProductSpace

noncomputable section
namespace Isomerization

variable {n : ℕ}

private theorem measurePreserving_translateElectronPositions (d : Positions n) :
    MeasurePreserving (fun x : Positions n => x - d) volume volume := by
  simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-d)

private def positionTranslationComponent (d : Positions n) : SpinorL2 n →ₗᵢ[ℂ] SpinorL2 n :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_translateElectronPositions d)

private theorem positionTranslationComponent_ae (d : Positions n) (u : SpinorL2 n) :
    (positionTranslationComponent d u : Positions n → ℂ) =ᵐ[volume] fun x => u (x - d) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_translateElectronPositions d)

private theorem positionTranslationComponent_neg (d : Positions n) (u : SpinorL2 n) :
    positionTranslationComponent (-d) (positionTranslationComponent d u) = u := by
  apply Lp.ext
  filter_upwards [positionTranslationComponent_ae (-d) (positionTranslationComponent d u),
    (measurePreserving_translateElectronPositions (-d)).quasiMeasurePreserving.ae
      (positionTranslationComponent_ae d u)] with x hx hy
  change positionTranslationComponent (-d) (positionTranslationComponent d u) x =
    positionTranslationComponent d u (x - -d) at hx
  change positionTranslationComponent d u (x - -d) = u (x - -d - d) at hy
  rw [hx, hy, sub_neg_eq_add, add_sub_cancel_right]

private def positionTranslationComponentEquiv (d : Positions n) : SpinorL2 n ≃ₗᵢ[ℂ] SpinorL2 n :=
  LinearIsometryEquiv.ofSurjective (positionTranslationComponent d) fun u =>
    ⟨positionTranslationComponent (-d) u, by
      simpa only [neg_neg] using positionTranslationComponent_neg (-d) u⟩

/-- Pullback by (x mapsto x-d), independently in every electron coordinate. -/
def translateAmbientSpinor (d : Positions n) : FermionAmbientL2 n ≃ₗᵢ[ℂ] FermionAmbientL2 n :=
  LinearIsometryEquiv.piLpCongrRight 2 fun _ : Spins n => positionTranslationComponentEquiv d

theorem translateAmbientSpinor_ae (d : Positions n) (u : FermionAmbientL2 n) (s : Spins n) :
    (translateAmbientSpinor d u s : Positions n → ℂ) =ᵐ[volume] fun x => u s (x - d) :=
  positionTranslationComponent_ae d (u s)

/-- The exact uncut double-dipole source is transported by physical
electron translation when the two centres are translated. -/
theorem translateAmbientSpinor_groundDipoleSource {ι : Type*}
    (S : Finset (Fin n)) (c d : Positions n) (e d₁ d₂ : Spatial)
    (I : Finset ι) (z : ι → ℂ) (u : ι → sobolevGraphClosure S.card)
    (v : ι → sobolevGraphClosure (n - S.card)) (w w' : FermionAmbientL2 n)
    (hw : ∀ s, (w s : Positions n → ℂ) =ᵐ[volume] groundDipoleSourceSpinor S c e d₁ d₂ I z u v s)
    (hw' : ∀ s, (w' s : Positions n → ℂ) =ᵐ[volume] groundDipoleSourceSpinor S (c + d) e d₁ d₂ I z u v s) :
    translateAmbientSpinor d w = w' := by
  apply fermionAmbientL2_eq_of_same_spinor_ae (ψ := groundDipoleSourceSpinor S (c + d) e d₁ d₂ I z u v)
  · intro s
    filter_upwards [translateAmbientSpinor_ae d w s,
      (measurePreserving_translateElectronPositions d).quasiMeasurePreserving.ae (hw s)] with x hx hy
    change translateAmbientSpinor d w s x = w s (x - d) at hx
    change w s (x - d) = groundDipoleSourceSpinor S c e d₁ d₂ I z u v s (x - d) at hy
    rw [hx, hy, groundDipoleSourceSpinor, groundDipoleSourceSpinor]
    rw [sub_sub, add_comm d c]
  · exact hw'

/-- The displacement of the electrons assigned to each fragment. -/
def productTranslationVector (S : Finset (Fin n)) (c₁ c₂ : Spatial) : Positions n :=
  fun i => if i ∈ S then c₁ else c₂

private theorem productTranslationVector_neg (S : Finset (Fin n)) (c₁ c₂ : Spatial) :
    productTranslationVector S (-c₁) (-c₂) = -productTranslationVector S c₁ c₂ := by
  funext i
  by_cases h : i ∈ S <;> simp [productTranslationVector, h]

private def translateProductCore (S : Finset (Fin n)) (c₁ c₂ : Spatial)
    (ψ : FullProductFormCore S) : FullProductFormCore S := by
  let d := productTranslationVector S c₁ c₂
  refine ⟨fun s x => ψ.val s (x - d), ?_, fun s => ?_⟩
  · intro p hp s x
    have he : (x ∘ p) - d = (x - d) ∘ p := by
      funext i
      change x (p i) - d i = x (p i) - d (p i)
      simp only [d, productTranslationVector, hp]
    change ψ.val (s ∘ p) ((x ∘ p) - d) = ((p.sign : ℤ) : ℂ) * ψ.val s (x - d)
    rw [he]
    exact ψ.property.1 p hp s (x - d)
  · exact ⟨(ψ.property.2 s).1.comp (contDiff_id.sub contDiff_const),
      (ψ.property.2 s).2.comp_homeomorph (Homeomorph.addRight (-d))⟩

private def translateProductJet (d : Positions n) : SobolevJet n ≃ₗᵢ[ℂ] SobolevJet n :=
  LinearIsometryEquiv.piLpCongrRight 2 fun _ : JetIndex n => positionTranslationComponentEquiv d

private theorem translateProductJet_neg (d : Positions n) (u : SobolevJet n) :
    translateProductJet (-d) (translateProductJet d u) = u := by
  apply PiLp.ext
  intro a
  exact positionTranslationComponent_neg d (u a)

private theorem translateProductJet_core (S : Finset (Fin n)) (c₁ c₂ : Spatial) (ψ : FullProductFormCore S) :
    translateProductJet (productTranslationVector S c₁ c₂) (fullProductCoreGraph S ψ) =
      fullProductCoreGraph S (translateProductCore S c₁ c₂ ψ) := by
  let d := productTranslationVector S c₁ c₂
  apply PiLp.ext
  rintro ⟨s, _ | ⟨i, j⟩⟩
  · change positionTranslationComponent d (fullProductCoreGraph S ψ (s, none)) = _
    apply Lp.ext
    exact ((positionTranslationComponent_ae d (fullProductCoreGraph S ψ (s, none))).trans
      ((measurePreserving_translateElectronPositions d).quasiMeasurePreserving.ae
        (fullProductCoreGraph_massEntry S ψ s))).trans
      (fullProductCoreGraph_massEntry S (translateProductCore S c₁ c₂ ψ) s).symm
  · change positionTranslationComponent d (fullProductCoreGraph S ψ (s, some (i, j))) = _
    apply Lp.ext
    filter_upwards [positionTranslationComponent_ae d (fullProductCoreGraph S ψ (s, some (i, j))),
      (measurePreserving_translateElectronPositions d).quasiMeasurePreserving.ae
        (fullProductCoreGraph_derivativeEntry S ψ s i j),
      fullProductCoreGraph_derivativeEntry S (translateProductCore S c₁ c₂ ψ) s i j] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    change fderiv ℝ (ψ.val s) (x - d) (coordinateDirection i j) =
      fderiv ℝ (fun y => ψ.val s (y - d)) x (coordinateDirection i j)
    simp only [sub_eq_add_neg, fderiv_comp_add_right]

private theorem translateProductJet_mem (S : Finset (Fin n)) (c₁ c₂ : Spatial)
    (u : fullProductFormDomain S) :
    translateProductJet (productTranslationVector S c₁ c₂) u.val ∈ fullProductFormDomain S := by
  refine (fullProductCoreToClosure_denseRange S).induction_on
    (p := fun v => translateProductJet (productTranslationVector S c₁ c₂) v.val ∈ fullProductFormDomain S)
    u ?_ ?_
  · exact (Submodule.isClosed_topologicalClosure _).preimage
      ((translateProductJet (productTranslationVector S c₁ c₂)).continuous.comp continuous_subtype_val)
  · intro ψ
    rw [fullProductCoreToClosure_val, translateProductJet_core]
    exact (fullProductCoreToClosure S (translateProductCore S c₁ c₂ ψ)).property

private def translateFullProductFormIsometry (S : Finset (Fin n)) (c₁ c₂ : Spatial) :
    fullProductFormDomain S →ₗᵢ[ℂ] fullProductFormDomain S where
  toFun u := ⟨translateProductJet (productTranslationVector S c₁ c₂) u.val, translateProductJet_mem S c₁ c₂ u⟩
  map_add' u v := Subtype.ext (map_add (translateProductJet _) u.val v.val)
  map_smul' k u := Subtype.ext (map_smul (translateProductJet _) k u.val)
  norm_map' u := (translateProductJet _).norm_map u.val

/-- The independent translations act isometrically and onto on the full
decoupled graph, preserving the partial fermionic symmetry. -/
def translateFullProductForm (S : Finset (Fin n)) (c₁ c₂ : Spatial) :
    fullProductFormDomain S ≃ₗᵢ[ℂ] fullProductFormDomain S :=
  LinearIsometryEquiv.ofSurjective (translateFullProductFormIsometry S c₁ c₂) fun u =>
    ⟨translateFullProductFormIsometry S (-c₁) (-c₂) u, Subtype.ext (by
      change translateProductJet (productTranslationVector S c₁ c₂)
        (translateProductJet (productTranslationVector S (-c₁) (-c₂)) u.val) = u.val
      rw [productTranslationVector_neg]
      simpa only [neg_neg] using translateProductJet_neg (-productTranslationVector S c₁ c₂) u.val)⟩

private theorem translateFullProductForm_core (S : Finset (Fin n)) (c₁ c₂ : Spatial) (ψ : FullProductFormCore S) :
    translateFullProductForm S c₁ c₂ (fullProductCoreToClosure S ψ) =
      fullProductCoreToClosure S (translateProductCore S c₁ c₂ ψ) :=
  Subtype.ext (translateProductJet_core S c₁ c₂ ψ)

theorem fullProductAmbientEmbedding_translateFullProductForm (S : Finset (Fin n)) (c₁ c₂ : Spatial)
    (u : fullProductFormDomain S) :
    fullProductAmbientEmbedding S (translateFullProductForm S c₁ c₂ u) =
      translateAmbientSpinor (productTranslationVector S c₁ c₂) (fullProductAmbientEmbedding S u) := by
  apply PiLp.ext
  intro s
  rfl

private theorem restrictedElectronicPotential_translate (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) (c : Spatial) (d x : Positions n) (hd : ∀ i ∈ S, d i = c) :
    restrictedElectronicPotential m (translate m c Y) S x =
      restrictedElectronicPotential m Y S (x - d) := by
  unfold restrictedElectronicPotential
  congr 1
  · refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    simp only [Pi.sub_apply, hd i hi, hd j hj]
    rw [show invDistance (x i - c) (x j - c) = invDistance (x i) (x j) by
      simpa only [sub_add_cancel] using (invDistance_translate (x i - c) (x j - c) c).symm]
  · refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
    change (m.charge j : ℝ) * invDistance (x i) (Y.val j + c) =
      (m.charge j : ℝ) * invDistance (x i - d i) (Y.val j)
    rw [hd i hi]
    exact congrArg (fun z : ℝ => (m.charge j : ℝ) * z) (by
      simpa only [sub_add_cancel] using invDistance_translate (x i - c) (Y.val j) c)

private theorem nuclearRepulsion_translate_product (m : Molecule) (Y : Configuration m) (c : Spatial) :
    nuclearRepulsion m (translate m c Y) = nuclearRepulsion m Y := by
  simp only [nuclearRepulsion, repulsionSum, translate, invDistance_translate]

private theorem fullDecoupledPotentialPair_translate_product
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    (S : Finset (Fin n)) (c₁ c₂ : Spatial) (u v : fullProductFormDomain S) :
    fullDecoupledPotentialPair m₁ (translate m₁ c₁ Y₁) m₂ (translate m₂ c₂ Y₂) S
      (translateFullProductForm S c₁ c₂ u) (translateFullProductForm S c₁ c₂ v) =
        fullDecoupledPotentialPair m₁ Y₁ m₂ Y₂ S u v := by
  let T := translateFullProductForm S c₁ c₂
  let F := fullDecoupledPotentialPair m₁ (translate m₁ c₁ Y₁) m₂ (translate m₂ c₂ Y₂) S
  let G := fullDecoupledPotentialPair m₁ Y₁ m₂ Y₂ S
  have hF : Continuous fun z : fullProductFormDomain S × fullProductFormDomain S =>
      F (T z.1) (T z.2) :=
    (F.continuous.comp (T.continuous.comp continuous_fst)).clm_apply (T.continuous.comp continuous_snd)
  have hG : Continuous fun z : fullProductFormDomain S × fullProductFormDomain S => G z.1 z.2 :=
    (G.continuous.comp continuous_fst).clm_apply continuous_snd
  change F (T u) (T v) = G u v
  refine (fullProductCoreToClosure_denseRange S).induction_on₂ (isClosed_eq hF hG) ?_ u v
  intro φ ψ
  dsimp only [T, F, G]
  simp only [translateFullProductForm_core, fullDecoupledPotentialPair_core]
  unfold decoupledPotentialPair
  refine Finset.sum_congr rfl fun s _ => ?_
  let d := productTranslationVector S c₁ c₂
  calc
    _ = ∫ x : Positions n, decoupledPotentialPairDensity m₁ Y₁ m₂ Y₂ S φ.val ψ.val s (x - d) := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      unfold decoupledPotentialPairDensity decoupledElectronicPotential
      rw [restrictedElectronicPotential_translate m₁ Y₁ S c₁ d x
          (fun i hi => by simp only [d, productTranslationVector, if_pos hi]),
        restrictedElectronicPotential_translate m₂ Y₂ Sᶜ c₂ d x
          (fun i hi => by simp only [d, productTranslationVector, if_neg (Finset.mem_compl.mp hi)])]
      rfl
    _ = _ := by
      simpa only [sub_eq_add_neg] using
        integral_add_right_eq_self (decoupledPotentialPairDensity m₁ Y₁ m₂ Y₂ S φ.val ψ.val s) (-d)

/-- Exact covariance of the uncut decoupled weak form under independent
translations of the two fragments and their assigned electrons. -/
theorem fullDecoupledAtEnergyPair_translate_product
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    (S : Finset (Fin n)) (c₁ c₂ : Spatial) (E : ℝ) (u v : fullProductFormDomain S) :
    fullDecoupledAtEnergyPair m₁ (translate m₁ c₁ Y₁) m₂ (translate m₂ c₂ Y₂) S E
      (translateFullProductForm S c₁ c₂ u) (translateFullProductForm S c₁ c₂ v) =
        fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E u v := by
  have hM : fullProductMassPair S (translateFullProductForm S c₁ c₂ u) (translateFullProductForm S c₁ c₂ v) =
      fullProductMassPair S u v := by
    change inner ℂ (fullProductAmbientEmbedding S (translateFullProductForm S c₁ c₂ u))
      (fullProductAmbientEmbedding S (translateFullProductForm S c₁ c₂ v)) =
        inner ℂ (fullProductAmbientEmbedding S u) (fullProductAmbientEmbedding S v)
    simp only [fullProductAmbientEmbedding_translateFullProductForm, LinearIsometryEquiv.inner_map_map]
  simp only [fullDecoupledAtEnergyPair_apply, LinearIsometryEquiv.inner_map_map, hM,
    nuclearRepulsion_translate_product, fullDecoupledPotentialPair_translate_product]

section GroundKernel

variable (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
  (S : Finset (Fin n)) (hb₁ : FragmentBindingCondition m₁ Y₁ S.card)
  (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))

local notation "K" => fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
local notation "Q" => fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂
local notation "E" => fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
local notation "F" => fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E
local notation "P" => fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
local notation "J" => fullProductAmbientEmbedding S

private theorem fullProductGroundComplement_iff_ambient (u : fullProductFormDomain S) :
    u ∈ Q ↔ J u ∈ Kᗮ := by
  let T := spinorL2ClusterSplit S
  have hMap : Submodule.map T.toLinearMap K = twoFragmentGroundTensorSubspaceOfBinding m₁ Y₁ m₂ Y₂ S hb₁ hb₂ :=
    ambientTensorSpan_map_clusterSplit S _ _
  change T (J u) ∈ (twoFragmentGroundTensorSubspaceOfBinding m₁ Y₁ m₂ Y₂ S hb₁ hb₂)ᗮ ↔ _
  rw [← hMap, Submodule.mem_orthogonal, Submodule.mem_orthogonal]
  constructor
  · intro h p hp
    rw [← T.inner_map_map]
    exact h (T p) ⟨p, hp, rfl⟩
  · rintro h _ ⟨p, hp, rfl⟩
    change inner ℂ (T p) (T (J u)) = 0
    rw [T.inner_map_map]
    exact h p hp

private theorem fullProductAmbientGroundProjection_mem (x : FermionAmbientL2 n) : P x ∈ K := by
  letI := finiteDimensional_fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  letI : CompleteSpace K := FiniteDimensional.complete ℂ K
  change Submodule.starProjection K x ∈ K
  exact Submodule.starProjection_apply_mem K x

private theorem sub_fullProductAmbientGroundProjection_mem (x : FermionAmbientL2 n) :
    x - P x ∈ Kᗮ := by
  letI := finiteDimensional_fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  letI : CompleteSpace K := FiniteDimensional.complete ℂ K
  change x - Submodule.starProjection K x ∈ Kᗮ
  exact Submodule.sub_starProjection_mem_orthogonal x

private theorem eq_fullProductAmbientGroundProjection (x y : FermionAmbientL2 n)
    (hy : y ∈ K) (hperp : x - y ∈ Kᗮ) : y = P x := by
  letI := finiteDimensional_fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  letI : CompleteSpace K := FiniteDimensional.complete ℂ K
  change y = Submodule.starProjection K x
  exact (Submodule.eq_starProjection_of_mem_orthogonal hy hperp).symm

set_option maxHeartbeats 1400000 in
/-- The physical ground span is exactly the image of the null space of the
full decoupled weak form. It is independent of the chosen tensor basis. -/
theorem fullProductAmbientGroundSpan_iff_weakKernel {g : ℝ} (hg : 0 < g)
    (hGap : BoundDecoupledFragmentProductGap m₁ Y₁ m₂ Y₂ S hb₁ hb₂ g) (x : FermionAmbientL2 n) :
    x ∈ K ↔ ∃ u : fullProductFormDomain S, J u = x ∧ ∀ v, F v u = 0 := by
  obtain ⟨L, hL, hNull, _⟩ := exists_fullProductAmbientGroundLift m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  constructor
  · intro h
    exact ⟨L ⟨x, h⟩, hL ⟨x, h⟩, hNull ⟨x, h⟩⟩
  · rintro ⟨u, rfl, hu⟩
    let p : K := ⟨P (J u), fullProductAmbientGroundProjection_mem m₁ Y₁ m₂ Y₂ S hb₁ hb₂ (J u)⟩
    let w := u - L p
    have hJw : J w = J u - P (J u) := by
      change J (u - L p) = _
      rw [map_sub, hL]
    have hw : w ∈ Q := by
      apply (fullProductGroundComplement_iff_ambient m₁ Y₁ m₂ Y₂ S hb₁ hb₂ w).mpr
      rw [hJw]
      exact sub_fullProductAmbientGroundProjection_mem m₁ Y₁ m₂ Y₂ S hb₁ hb₂ (J u)
    have hz : F w w = 0 := by
      change F w (u - L p) = 0
      rw [map_sub, hu, hNull, sub_self]
    have h := fullDecoupledGroundComplement_massGap m₁ Y₁ m₂ Y₂ S hb₁ hb₂ hGap w hw
    rw [hz, Complex.zero_re, fullProductFormMass_eq_norm_sq_ambientEmbedding] at h
    have hZero : J w = 0 := by
      apply norm_eq_zero.mp
      by_contra hn
      exact (not_lt_of_ge h) (mul_pos hg (pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)) 2))
    rw [hJw, sub_eq_zero] at hZero
    rw [hZero]
    exact p.property

end GroundKernel

set_option maxHeartbeats 2400000 in
/-- Abstract transport of the actual decoupled inverse between two physical
fragment configurations. Both the graph isometry and its ambient action
are required to intertwine, and the ground span then transports by the
weak kernel characterization. -/
theorem fullDecoupledWeakInverse_transport
    (m₁ : Molecule) (Y₁ Z₁ : Configuration m₁) (m₂ : Molecule) (Y₂ Z₂ : Configuration m₂)
    (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    (hk₁ : FragmentBindingCondition m₁ Z₁ S.card) (hk₂ : FragmentBindingCondition m₂ Z₂ (n - S.card))
    {g h : ℝ} (hg : 0 < g) (hh : 0 < h)
    (hGap : BoundDecoupledFragmentProductGap m₁ Y₁ m₂ Y₂ S hb₁ hb₂ g)
    (hGap' : BoundDecoupledFragmentProductGap m₁ Z₁ m₂ Z₂ S hk₁ hk₂ h)
    (T : fullProductFormDomain S ≃ₗᵢ[ℂ] fullProductFormDomain S)
    (D : FermionAmbientL2 n ≃ₗᵢ[ℂ] FermionAmbientL2 n)
    (hJ : ∀ u, fullProductAmbientEmbedding S (T u) = D (fullProductAmbientEmbedding S u)) :
    let Q := fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let Q' := fullProductGroundComplementFormDomain m₁ Z₁ m₂ Z₂ S hk₁ hk₂
    let F := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S (fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S)
    let F' := fullDecoupledAtEnergyPair m₁ Z₁ m₂ Z₂ S (fullProductGroundEnergy m₁ Z₁ m₂ Z₂ S)
    let P := fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let P' := fullProductAmbientGroundProjection m₁ Z₁ m₂ Z₂ S hk₁ hk₂
    let J := fullProductAmbientEmbedding S
    (∀ u v, F' (T u) (T v) = F u v) →
    ∀ (U : FermionAmbientL2 n →L[ℂ] Q) (U' : FermionAmbientL2 n →L[ℂ] Q'),
      (∀ t (w : Q), F w.val (U t).val = inner ℂ (J w.val) (t - P t)) →
      (∀ t (w : Q'), F' w.val (U' t).val = inner ℂ (J w.val) (t - P' t)) →
      (∀ y, (U' (D y)).val = T (U y).val) ∧
        ∀ x y, inner ℂ (D x) (J (U' (D y)).val) = inner ℂ x (J (U y).val) := by
  dsimp only
  intro hF U U' hU hU'
  let K := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let K' := fullProductAmbientGroundSpan m₁ Z₁ m₂ Z₂ S hk₁ hk₂
  let Q := fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let Q' := fullProductGroundComplementFormDomain m₁ Z₁ m₂ Z₂ S hk₁ hk₂
  let F := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S (fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S)
  let F' := fullDecoupledAtEnergyPair m₁ Z₁ m₂ Z₂ S (fullProductGroundEnergy m₁ Z₁ m₂ Z₂ S)
  let P := fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let P' := fullProductAmbientGroundProjection m₁ Z₁ m₂ Z₂ S hk₁ hk₂
  let J := fullProductAmbientEmbedding S
  have hK (x : FermionAmbientL2 n) : D x ∈ K' ↔ x ∈ K := by
    rw [fullProductAmbientGroundSpan_iff_weakKernel m₁ Z₁ m₂ Z₂ S hk₁ hk₂ hh hGap',
      fullProductAmbientGroundSpan_iff_weakKernel m₁ Y₁ m₂ Y₂ S hb₁ hb₂ hg hGap]
    constructor
    · rintro ⟨u, hu, hker⟩
      refine ⟨T.symm u, D.injective ?_, fun v => ?_⟩
      · rw [← hJ, T.apply_symm_apply, hu]
      · rw [← hF, T.apply_symm_apply]
        exact hker (T v)
    · rintro ⟨u, hu, hker⟩
      refine ⟨T u, (hJ u).trans (congrArg D hu), fun v => ?_⟩
      rw [← T.apply_symm_apply v, hF, hker]
  have hPerp (x : FermionAmbientL2 n) : D x ∈ K'ᗮ ↔ x ∈ Kᗮ := by
    simp only [Submodule.mem_orthogonal]
    constructor
    · intro h y hy
      rw [← D.inner_map_map]
      exact h (D y) ((hK y).mpr hy)
    · intro h y hy
      rw [← D.apply_symm_apply y, D.inner_map_map]
      apply h
      exact (hK (D.symm y)).mp (by rw [D.apply_symm_apply]; exact hy)
  have hQ (u : fullProductFormDomain S) : T u ∈ Q' ↔ u ∈ Q := by
    rw [fullProductGroundComplement_iff_ambient m₁ Z₁ m₂ Z₂ S hk₁ hk₂,
      fullProductGroundComplement_iff_ambient m₁ Y₁ m₂ Y₂ S hb₁ hb₂, hJ, hPerp]
  have hP (x : FermionAmbientL2 n) : D (P x) = P' (D x) := by
    apply eq_fullProductAmbientGroundProjection m₁ Z₁ m₂ Z₂ S hk₁ hk₂
    · exact (hK _).mpr (fullProductAmbientGroundProjection_mem m₁ Y₁ m₂ Y₂ S hb₁ hb₂ x)
    · rw [← map_sub]
      exact (hPerp _).mpr (sub_fullProductAmbientGroundProjection_mem m₁ Y₁ m₂ Y₂ S hb₁ hb₂ x)
  have hSol (y : FermionAmbientL2 n) : (U' (D y)).val = T (U y).val := by
    let v : Q' := ⟨T (U y).val, (hQ _).mpr (U y).property⟩
    have hEq (w : Q') : F' w.val v.val = inner ℂ (J w.val) (D y - P' (D y)) := by
      have hw : T.symm w.val ∈ Q := (hQ _).mp (by rw [T.apply_symm_apply]; exact w.property)
      have h := hU y ⟨T.symm w.val, hw⟩
      change F (T.symm w.val) (U y).val = inner ℂ (J (T.symm w.val)) (y - P y) at h
      rw [← hF, T.apply_symm_apply, ← D.inner_map_map, ← hJ, T.apply_symm_apply,
        map_sub, hP] at h
      exact h
    let w := U' (D y) - v
    have hz : F' w.val w.val = 0 := by
      change F' w.val ((U' (D y)).val - v.val) = 0
      rw [map_sub, hU', hEq, sub_self]
    have hMass := fullDecoupledGroundComplement_massGap m₁ Z₁ m₂ Z₂ S hk₁ hk₂ hGap' w.val w.property
    rw [hz, Complex.zero_re, fullProductFormMass_eq_norm_sq_ambientEmbedding] at hMass
    have hw : J w.val = 0 := by
      apply norm_eq_zero.mp
      by_contra hn
      exact (not_lt_of_ge hMass) (mul_pos hh (pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)) 2))
    exact sub_eq_zero.mp (fullProductAmbientEmbedding_injective S (hw.trans (map_zero _).symm))
  exact ⟨hSol, fun x y => by rw [hSol, hJ, D.inner_map_map]⟩

/-- The reduced inverse and its physical sesquilinear pairing are exactly
invariant under the opposite pullback of an independent product translation. -/
theorem fullDecoupledWeakInverse_translate
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂)
    (S : Finset (Fin n)) (c₁ c₂ : Spatial)
    (hb₁ : FragmentBindingCondition m₁ Z₁ S.card) (hb₂ : FragmentBindingCondition m₂ Z₂ (n - S.card))
    (hk₁ : FragmentBindingCondition m₁ (translate m₁ c₁ Z₁) S.card)
    (hk₂ : FragmentBindingCondition m₂ (translate m₂ c₂ Z₂) (n - S.card))
    {g h : ℝ} (hg : 0 < g) (hh : 0 < h)
    (hGap : BoundDecoupledFragmentProductGap m₁ Z₁ m₂ Z₂ S hb₁ hb₂ g)
    (hGap' : BoundDecoupledFragmentProductGap m₁ (translate m₁ c₁ Z₁) m₂ (translate m₂ c₂ Z₂) S hk₁ hk₂ h) :
    let Y₁ := translate m₁ c₁ Z₁
    let Y₂ := translate m₂ c₂ Z₂
    let D := translateAmbientSpinor (productTranslationVector S c₁ c₂)
    let T := translateFullProductForm S c₁ c₂
    let Q := fullProductGroundComplementFormDomain m₁ Z₁ m₂ Z₂ S hb₁ hb₂
    let Q' := fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hk₁ hk₂
    let F := fullDecoupledAtEnergyPair m₁ Z₁ m₂ Z₂ S (fullProductGroundEnergy m₁ Z₁ m₂ Z₂ S)
    let F' := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S (fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S)
    let P := fullProductAmbientGroundProjection m₁ Z₁ m₂ Z₂ S hb₁ hb₂
    let P' := fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hk₁ hk₂
    let J := fullProductAmbientEmbedding S
    ∀ (U : FermionAmbientL2 n →L[ℂ] Q) (U' : FermionAmbientL2 n →L[ℂ] Q'),
      (∀ t (w : Q), F w.val (U t).val = inner ℂ (J w.val) (t - P t)) →
      (∀ t (w : Q'), F' w.val (U' t).val = inner ℂ (J w.val) (t - P' t)) →
      (∀ y, (U' (D y)).val = T (U y).val) ∧
        ∀ x y, inner ℂ (D x) (J (U' (D y)).val) = inner ℂ x (J (U y).val) := by
  dsimp only
  apply fullDecoupledWeakInverse_transport m₁ Z₁ (translate m₁ c₁ Z₁) m₂ Z₂ (translate m₂ c₂ Z₂) S
    hb₁ hb₂ hk₁ hk₂ hg hh hGap hGap' (translateFullProductForm S c₁ c₂)
    (translateAmbientSpinor (productTranslationVector S c₁ c₂))
    (fullProductAmbientEmbedding_translateFullProductForm S c₁ c₂)
  intro u v
  have hE : fullProductGroundEnergy m₁ (translate m₁ c₁ Z₁) m₂ (translate m₂ c₂ Z₂) S =
      fullProductGroundEnergy m₁ Z₁ m₂ Z₂ S := by
    simp only [fullProductGroundEnergy, fragmentGroundEnergy_translate]
  rw [hE, fullDecoupledAtEnergyPair_translate_product]

end Isomerization
