import Isomerization.DecoupledDipoleTranslation
import Isomerization.AssignmentBodyMultipoleRotation

open MeasureTheory Filter Set
open scoped BigOperators ComplexConjugate ContDiff InnerProductSpace

noncomputable section
namespace Isomerization

variable {n : ℕ}

private def fragmentRotationAt (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (i : Fin n) :=
  if i ∈ S then A else B

/-- Rotate the assigned electronic positions by their own fragment map. -/
def rotateProductPositions (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial) :
    Positions n ≃L[ℝ] Positions n :=
  ContinuousLinearEquiv.piCongrRight fun i => (fragmentRotationAt S A B i).toContinuousLinearEquiv

private theorem rotateProductPositions_apply (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial)
    (x : Positions n) (i : Fin n) :
    rotateProductPositions S A B x i = fragmentRotationAt S A B i (x i) := rfl

private theorem rotateProductPositions_symm_apply (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial)
    (x : Positions n) :
    (rotateProductPositions S A B).symm x = rotateProductPositions S A.symm B.symm x := by
  funext i
  change (fragmentRotationAt S A B i).symm (x i) = fragmentRotationAt S A.symm B.symm i (x i)
  by_cases hi : i ∈ S <;> simp [fragmentRotationAt, hi]

theorem measurePreserving_rotateProductPositions (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial) :
    MeasurePreserving (rotateProductPositions S A B) volume volume :=
  volume_preserving_pi fun i : Fin n => (fragmentRotationAt S A B i).measurePreserving

/-- Block rotations commute with the two-fragment coordinate split. -/
theorem electronicClusterFinSplit_rotateProductPositions (S : Finset (Fin n))
    (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (x : Positions n) :
    electronicClusterFinSplit S (rotateProductPositions S A B x) =
      bodyFrameRotatePositions S.card (n - S.card) A B (electronicClusterFinSplit S x) := by
  apply Prod.ext
  · funext j
    let i := (clusterInsideIndex S).symm j
    have hu := electronicClusterFinSplit_left S (rotateProductPositions S A B x) i
    have hv := electronicClusterFinSplit_left S x i
    rw [(clusterInsideIndex S).apply_symm_apply j] at hu hv
    change (electronicClusterFinSplit S (rotateProductPositions S A B x)).1 j =
      A ((electronicClusterFinSplit S x).1 j)
    rw [hu, hv, rotateProductPositions_apply]
    simp only [fragmentRotationAt, if_pos i.property]
  · funext j
    let i := (clusterOutsideIndex S).symm j
    have hu := electronicClusterFinSplit_right S (rotateProductPositions S A B x) i
    have hv := electronicClusterFinSplit_right S x i
    rw [(clusterOutsideIndex S).apply_symm_apply j] at hu hv
    change (electronicClusterFinSplit S (rotateProductPositions S A B x)).2 j =
      B ((electronicClusterFinSplit S x).2 j)
    rw [hu, hv, rotateProductPositions_apply]
    simp only [fragmentRotationAt, if_neg i.property]

private def rotateProductComponent (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial) :
    SpinorL2 n →ₗᵢ[ℂ] SpinorL2 n :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_rotateProductPositions S A.symm B.symm)

private theorem rotateProductComponent_ae (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : SpinorL2 n) :
    (rotateProductComponent S A B u : Positions n → ℂ) =ᵐ[volume]
      fun x => u (rotateProductPositions S A.symm B.symm x) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_rotateProductPositions S A.symm B.symm)

private theorem rotateProductComponent_symm (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : SpinorL2 n) : rotateProductComponent S A.symm B.symm (rotateProductComponent S A B u) = u := by
  apply Lp.ext
  filter_upwards [rotateProductComponent_ae S A.symm B.symm (rotateProductComponent S A B u),
    (measurePreserving_rotateProductPositions S A B).quasiMeasurePreserving.ae
      (rotateProductComponent_ae S A B u)] with x hx hy
  simp only [LinearIsometryEquiv.symm_symm] at hx
  change rotateProductComponent S A B u (rotateProductPositions S A B x) =
    u (rotateProductPositions S A.symm B.symm (rotateProductPositions S A B x)) at hy
  rw [hx, hy, ← rotateProductPositions_symm_apply, ContinuousLinearEquiv.symm_apply_apply]

private def rotateProductComponentEquiv (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial) :
    SpinorL2 n ≃ₗᵢ[ℂ] SpinorL2 n :=
  LinearIsometryEquiv.ofSurjective (rotateProductComponent S A B) fun u =>
    ⟨rotateProductComponent S A.symm B.symm u, by
      simpa only [LinearIsometryEquiv.symm_symm] using rotateProductComponent_symm S A.symm B.symm u⟩

/-- Physical ambient transport by two independent rotations. -/
def rotateProductAmbientSpinor (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial) :
    FermionAmbientL2 n ≃ₗᵢ[ℂ] FermionAmbientL2 n :=
  LinearIsometryEquiv.piLpCongrRight 2 fun _ : Spins n => rotateProductComponentEquiv S A B

theorem rotateProductAmbientSpinor_ae (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : FermionAmbientL2 n) (s : Spins n) :
    (rotateProductAmbientSpinor S A B u s : Positions n → ℂ) =ᵐ[volume]
      fun x => u s (rotateProductPositions S A.symm B.symm x) :=
  rotateProductComponent_ae S A B (u s)

private def rotateProductCore (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial) :
    FullProductFormCore S →ₗ[ℂ] FullProductFormCore S where
  toFun ψ := by
    let R := rotateProductPositions S A.symm B.symm
    refine ⟨fun s x => ψ.val s (R x), ?_, fun s => ?_⟩
    · intro p hp s x
      have h : R (x ∘ p) = (R x) ∘ p := by
        funext i
        change fragmentRotationAt S A.symm B.symm i (x (p i)) =
          fragmentRotationAt S A.symm B.symm (p i) (x (p i))
        simp only [fragmentRotationAt, hp]
      change ψ.val (s ∘ p) (R (x ∘ p)) = ((p.sign : ℤ) : ℂ) * ψ.val s (R x)
      rw [h]
      exact ψ.property.1 p hp s (R x)
    · exact ⟨(ψ.property.2 s).1.comp R.toContinuousLinearMap.contDiff,
        (ψ.property.2 s).2.comp_homeomorph R.toHomeomorph⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

private theorem rotateProductCore_symm (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial)
    (ψ : FullProductFormCore S) : rotateProductCore S A.symm B.symm (rotateProductCore S A B ψ) = ψ := by
  apply Subtype.ext
  funext s x
  change ψ.val s (rotateProductPositions S A.symm B.symm
    (rotateProductPositions S A.symm.symm B.symm.symm x)) = ψ.val s x
  simp only [LinearIsometryEquiv.symm_symm, ← rotateProductPositions_symm_apply,
    ContinuousLinearEquiv.symm_apply_apply]

private theorem real_parseval_apply_product (L : Spatial →L[ℝ] ℝ)
    (b : OrthonormalBasis (Fin 3) ℝ Spatial) :
    (∑ j, (L (b j)) ^ 2) = ‖L.adjoint 1‖ ^ 2 := by
  rw [← b.sum_sq_norm_inner_left]
  apply Finset.sum_congr rfl
  intro j _
  rw [L.adjoint_inner_left, RCLike.inner_apply, map_one, mul_one, Real.norm_eq_abs, sq_abs]

private theorem complex_parseval_apply_product (L : Spatial →L[ℝ] ℂ)
    (b : OrthonormalBasis (Fin 3) ℝ Spatial) :
    (∑ j, ‖L (b j)‖ ^ 2) =
      ‖(Complex.reCLM.comp L).adjoint 1‖ ^ 2 + ‖(Complex.imCLM.comp L).adjoint 1‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, ← pow_two, Finset.sum_add_distrib]
  rw [← real_parseval_apply_product (Complex.reCLM.comp L) b,
    ← real_parseval_apply_product (Complex.imCLM.comp L) b]
  rfl

private theorem rotateProduct_directional_norm_sq (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial)
    (ψ : FullProductFormCore S) (s : Spins n) (x : Positions n) (i : Fin n) :
    let R := rotateProductPositions S A.symm B.symm
    (∑ j, ‖fderiv ℝ ((rotateProductCore S A B ψ).val s) x (coordinateDirection i j)‖ ^ 2) =
      ∑ j, ‖fderiv ℝ (ψ.val s) (R x) (coordinateDirection i j)‖ ^ 2 := by
  let R := rotateProductPositions S A.symm B.symm
  let L := fderiv ℝ (ψ.val s) (R x)
  change (∑ j, ‖fderiv ℝ (fun y => ψ.val s (R y)) x (coordinateDirection i j)‖ ^ 2) = _
  have hd : fderiv ℝ (fun y => ψ.val s (R y)) x = L.comp R.toContinuousLinearMap :=
    ((((ψ.property.2 s).1.differentiable (by simp) (R x)).hasFDerivAt).comp x
      R.toContinuousLinearMap.hasFDerivAt).fderiv
  let C := L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => Spatial) i)
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hR (j : Fin 3) : R (coordinateDirection i j) =
      ContinuousLinearMap.single ℝ (fun _ : Fin n => Spatial) i
        ((fragmentRotationAt S A.symm B.symm i) (EuclideanSpace.single j 1)) := by
    funext k
    rw [rotateProductPositions_apply]
    by_cases h : k = i
    · subst k
      simp [coordinateDirection, ContinuousLinearMap.single]
    · simp [coordinateDirection, ContinuousLinearMap.single, Pi.single_eq_of_ne h]
  have hl (j : Fin 3) : fderiv ℝ (fun y => ψ.val s (R y)) x (coordinateDirection i j) =
      C ((b.map (fragmentRotationAt S A.symm B.symm i)) j) := by
    rw [hd]
    change L (R (coordinateDirection i j)) = _
    rw [hR]
    simp only [C, b, OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply, ContinuousLinearMap.comp_apply]
  have hr (j : Fin 3) : L (coordinateDirection i j) = C (b j) := by
    simp only [C, b, EuclideanSpace.basisFun_apply, ContinuousLinearMap.comp_apply]
    rfl
  change (∑ j, ‖fderiv ℝ (fun y => ψ.val s (R y)) x (coordinateDirection i j)‖ ^ 2) =
    ∑ j, ‖L (coordinateDirection i j)‖ ^ 2
  simp only [hl, hr, complex_parseval_apply_product]

private theorem rotateProductCore_graph_norm (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial)
    (ψ : FullProductFormCore S) : ‖fullProductCoreGraph S (rotateProductCore S A B ψ)‖ =
      ‖fullProductCoreGraph S ψ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [fullProductCoreGraph_norm_sq, fullProductCoreGraph_norm_sq]
  let R := rotateProductPositions S A.symm B.symm
  have hR := measurePreserving_rotateProductPositions S A.symm B.symm
  congr 1
  · unfold mass
    exact Finset.sum_congr rfl fun s _ => hR.integral_comp R.toHomeomorph.measurableEmbedding
      (fun x => ‖ψ.val s x‖ ^ 2)
  · unfold kineticEnergy electronKineticEnergy
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
    simp_rw [rotateProduct_directional_norm_sq S A B ψ s _ i]
    exact hR.integral_comp R.toHomeomorph.measurableEmbedding
      (fun x => ∑ j, ‖fderiv ℝ (ψ.val s) x (coordinateDirection i j)‖ ^ 2)

private abbrev FullProductGraphRange (S : Finset (Fin n)) := LinearMap.range (fullProductCoreGraph S)

private def rotateProductGraphEquiv (S : Finset (Fin n)) :
    FullProductFormCore S ≃ₗ[ℂ] FullProductGraphRange S :=
  LinearEquiv.ofInjective (fullProductCoreGraph S) (fullProductCoreGraph_injective S)

private def rotateProductGraphInclusion (S : Finset (Fin n)) :
    FullProductGraphRange S →L[ℂ] fullProductFormDomain S :=
  (Submodule.inclusion (LinearMap.range (fullProductCoreGraph S)).le_topologicalClosure).mkContinuous 1
    (fun x => by change ‖x.val‖ ≤ 1 * ‖x.val‖; rw [one_mul])

private theorem rotateProductGraphInclusion_dense (S : Finset (Fin n)) :
    DenseRange (rotateProductGraphInclusion S) := by
  intro u
  apply closure_mono _ (fullProductCoreToClosure_denseRange S u)
  rintro _ ⟨ψ, rfl⟩
  exact ⟨rotateProductGraphEquiv S ψ, rfl⟩

private def rotateProductGraphCoreMap (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial) :
    FullProductGraphRange S →L[ℂ] fullProductFormDomain S :=
  (((fullProductCoreToClosure S).comp (rotateProductCore S A B)).comp
    (rotateProductGraphEquiv S).symm.toLinearMap).mkContinuous 1 fun x => by
      let ψ := (rotateProductGraphEquiv S).symm x
      change ‖fullProductCoreGraph S (rotateProductCore S A B ψ)‖ ≤ 1 * ‖x.val‖
      rw [rotateProductCore_graph_norm, one_mul]
      change ‖(rotateProductGraphEquiv S ψ).val‖ ≤ ‖x.val‖
      rw [LinearEquiv.apply_symm_apply]

private def rotateFullProductFormMap (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial) :
    fullProductFormDomain S →L[ℂ] fullProductFormDomain S :=
  (rotateProductGraphCoreMap S A B).extend (rotateProductGraphInclusion S)
    (rotateProductGraphInclusion_dense S) (show Isometry (rotateProductGraphInclusion S) from
      fun _ _ => rfl).isUniformInducing

private theorem rotateFullProductFormMap_core (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial)
    (ψ : FullProductFormCore S) :
    rotateFullProductFormMap S A B (fullProductCoreToClosure S ψ) =
      fullProductCoreToClosure S (rotateProductCore S A B ψ) := by
  change rotateFullProductFormMap S A B (rotateProductGraphInclusion S (rotateProductGraphEquiv S ψ)) = _
  rw [rotateFullProductFormMap, ContinuousLinearMap.extend_eq]
  change fullProductCoreToClosure S (rotateProductCore S A B
    ((rotateProductGraphEquiv S).symm (rotateProductGraphEquiv S ψ))) = _
  rw [LinearEquiv.symm_apply_apply]

private def rotateFullProductFormIsometry (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial) :
    fullProductFormDomain S →ₗᵢ[ℂ] fullProductFormDomain S where
  toLinearMap := (rotateFullProductFormMap S A B).toLinearMap
  norm_map' u := by
    change ‖rotateFullProductFormMap S A B u‖ = ‖u‖
    refine (fullProductCoreToClosure_denseRange S).induction_on u
      (isClosed_eq (rotateFullProductFormMap S A B).continuous.norm continuous_norm) ?_
    intro ψ
    rw [rotateFullProductFormMap_core]
    exact rotateProductCore_graph_norm S A B ψ

private theorem rotateFullProductFormMap_symm (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : fullProductFormDomain S) : rotateFullProductFormMap S A.symm B.symm
      (rotateFullProductFormMap S A B u) = u := by
  refine (fullProductCoreToClosure_denseRange S).induction_on u
    (isClosed_eq ((rotateFullProductFormMap S A.symm B.symm).continuous.comp
      (rotateFullProductFormMap S A B).continuous) continuous_id) ?_
  intro ψ
  rw [rotateFullProductFormMap_core, rotateFullProductFormMap_core, rotateProductCore_symm]

/-- The independent rotations on the entire two-block decoupled form domain. -/
def rotateFullProductForm (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial) :
    fullProductFormDomain S ≃ₗᵢ[ℂ] fullProductFormDomain S :=
  LinearIsometryEquiv.ofSurjective (rotateFullProductFormIsometry S A B) fun u =>
    ⟨rotateFullProductFormIsometry S A.symm B.symm u, by
      simpa only [LinearIsometryEquiv.symm_symm] using rotateFullProductFormMap_symm S A.symm B.symm u⟩

private theorem rotateFullProductForm_core (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial)
    (ψ : FullProductFormCore S) :
    rotateFullProductForm S A B (fullProductCoreToClosure S ψ) =
      fullProductCoreToClosure S (rotateProductCore S A B ψ) :=
  rotateFullProductFormMap_core S A B ψ

theorem fullProductAmbientEmbedding_rotateFullProductForm (S : Finset (Fin n))
    (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (u : fullProductFormDomain S) :
    fullProductAmbientEmbedding S (rotateFullProductForm S A B u) =
      rotateProductAmbientSpinor S A B (fullProductAmbientEmbedding S u) := by
  refine (fullProductCoreToClosure_denseRange S).induction_on u
    (isClosed_eq ((fullProductAmbientEmbedding S).continuous.comp (rotateFullProductForm S A B).continuous)
      ((rotateProductAmbientSpinor S A B).continuous.comp (fullProductAmbientEmbedding S).continuous)) ?_
  intro ψ
  rw [rotateFullProductForm_core, fullProductAmbientEmbedding_core, fullProductAmbientEmbedding_core]
  apply PiLp.ext
  intro s
  apply Lp.ext
  refine (smoothSpinorAmbientL2_ae _ _ s).trans ?_
  exact ((rotateProductAmbientSpinor_ae S A B (smoothSpinorAmbientL2 ψ.val ψ.property.2) s).trans
    ((measurePreserving_rotateProductPositions S A.symm B.symm).quasiMeasurePreserving.ae
      (smoothSpinorAmbientL2_ae ψ.val ψ.property.2 s))).symm

private theorem restrictedElectronicPotential_rotate_product (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) (A : Spatial ≃ₗᵢ[ℝ] Spatial) (x y : Positions n)
    (h : ∀ i ∈ S, y i = A.symm (x i)) :
    restrictedElectronicPotential m (rotateConfiguration m A Y) S x =
      restrictedElectronicPotential m Y S y := by
  unfold restrictedElectronicPotential
  congr 1
  · refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [h i hi, h j hj, invDistance_rotate]
  · refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
    rw [h i hi, rotateConfiguration_apply]
    rw [← invDistance_rotate A.symm (x i) (A (Y.val j)), LinearIsometryEquiv.symm_apply_apply]

private theorem nuclearRepulsion_rotate_product (m : Molecule) (Y : Configuration m)
    (A : Spatial ≃ₗᵢ[ℝ] Spatial) :
    nuclearRepulsion m (rotateConfiguration m A Y) = nuclearRepulsion m Y := by
  simp only [nuclearRepulsion, repulsionSum, rotateConfiguration_apply, invDistance_rotate]

private theorem fullDecoupledPotentialPair_rotate_product
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (u v : fullProductFormDomain S) :
    fullDecoupledPotentialPair m₁ (rotateConfiguration m₁ A Y₁) m₂ (rotateConfiguration m₂ B Y₂) S
      (rotateFullProductForm S A B u) (rotateFullProductForm S A B v) =
        fullDecoupledPotentialPair m₁ Y₁ m₂ Y₂ S u v := by
  let T := rotateFullProductForm S A B
  let F := fullDecoupledPotentialPair m₁ (rotateConfiguration m₁ A Y₁) m₂ (rotateConfiguration m₂ B Y₂) S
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
  simp only [rotateFullProductForm_core, fullDecoupledPotentialPair_core]
  unfold decoupledPotentialPair
  refine Finset.sum_congr rfl fun s _ => ?_
  let R := rotateProductPositions S A.symm B.symm
  calc
    _ = ∫ x : Positions n, decoupledPotentialPairDensity m₁ Y₁ m₂ Y₂ S φ.val ψ.val s (R x) := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      unfold decoupledPotentialPairDensity decoupledElectronicPotential
      rw [restrictedElectronicPotential_rotate_product m₁ Y₁ S A x (R x)
          (fun i hi => by simp only [R, rotateProductPositions_apply, fragmentRotationAt, if_pos hi]),
        restrictedElectronicPotential_rotate_product m₂ Y₂ Sᶜ B x (R x)
          (fun i hi => by
            simp only [R, rotateProductPositions_apply, fragmentRotationAt, if_neg (Finset.mem_compl.mp hi)])]
      rfl
    _ = _ := (measurePreserving_rotateProductPositions S A.symm B.symm).integral_comp
      R.toHomeomorph.measurableEmbedding (decoupledPotentialPairDensity m₁ Y₁ m₂ Y₂ S φ.val ψ.val s)

/-- The uncut decoupled form is preserved by independent orthogonal
transformations of the two fragments. -/
theorem fullDecoupledAtEnergyPair_rotate_product
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (E : ℝ) (u v : fullProductFormDomain S) :
    fullDecoupledAtEnergyPair m₁ (rotateConfiguration m₁ A Y₁) m₂ (rotateConfiguration m₂ B Y₂) S E
      (rotateFullProductForm S A B u) (rotateFullProductForm S A B v) =
        fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E u v := by
  have hM : fullProductMassPair S (rotateFullProductForm S A B u) (rotateFullProductForm S A B v) =
      fullProductMassPair S u v := by
    change inner ℂ (fullProductAmbientEmbedding S (rotateFullProductForm S A B u))
      (fullProductAmbientEmbedding S (rotateFullProductForm S A B v)) =
        inner ℂ (fullProductAmbientEmbedding S u) (fullProductAmbientEmbedding S v)
    simp only [fullProductAmbientEmbedding_rotateFullProductForm, LinearIsometryEquiv.inner_map_map]
  simp only [fullDecoupledAtEnergyPair_apply, LinearIsometryEquiv.inner_map_map, hM,
    nuclearRepulsion_rotate_product, fullDecoupledPotentialPair_rotate_product]

/-- Both the complementary weak solution and its physical pairing
transport under independent rotations. -/
theorem fullDecoupledWeakInverse_rotate
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂)
    (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial)
    (hb₁ : FragmentBindingCondition m₁ Z₁ S.card) (hb₂ : FragmentBindingCondition m₂ Z₂ (n - S.card))
    (hk₁ : FragmentBindingCondition m₁ (rotateConfiguration m₁ A Z₁) S.card)
    (hk₂ : FragmentBindingCondition m₂ (rotateConfiguration m₂ B Z₂) (n - S.card))
    {g h : ℝ} (hg : 0 < g) (hh : 0 < h)
    (hGap : BoundDecoupledFragmentProductGap m₁ Z₁ m₂ Z₂ S hb₁ hb₂ g)
    (hGap' : BoundDecoupledFragmentProductGap m₁ (rotateConfiguration m₁ A Z₁) m₂
      (rotateConfiguration m₂ B Z₂) S hk₁ hk₂ h) :
    let Y₁ := rotateConfiguration m₁ A Z₁
    let Y₂ := rotateConfiguration m₂ B Z₂
    let D := rotateProductAmbientSpinor S A B
    let T := rotateFullProductForm S A B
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
  apply fullDecoupledWeakInverse_transport m₁ Z₁ (rotateConfiguration m₁ A Z₁) m₂ Z₂
    (rotateConfiguration m₂ B Z₂) S hb₁ hb₂ hk₁ hk₂ hg hh hGap hGap'
    (rotateFullProductForm S A B) (rotateProductAmbientSpinor S A B)
    (fullProductAmbientEmbedding_rotateFullProductForm S A B)
  intro u v
  have hE : fullProductGroundEnergy m₁ (rotateConfiguration m₁ A Z₁) m₂ (rotateConfiguration m₂ B Z₂) S =
      fullProductGroundEnergy m₁ Z₁ m₂ Z₂ S := by
    simp only [fullProductGroundEnergy, fragmentGroundEnergy_rotate]
  rw [hE, fullDecoupledAtEnergyPair_rotate_product]

/-- Dipole source in the fixed fragment coordinates for independently
oriented fragments. The rotations act on their respective dipole vectors. -/
def bodyFrameRotatedDipoleSourceSpinor {ι : Type*} [Fintype ι]
    (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (e d₁ d₂ : Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z : ι → ℂ) : Spinor n :=
  fun s x =>
    let p := electronicClusterFinSplit S x
    dipoleDipoleCoefficient e (A (d₁ - ∑ i, p.1 i)) (B (d₂ - ∑ j, p.2 j)) •
      bodyFrameProductSumValue S u v z s p

private theorem groundDipoleSourceSpinor_rotateProductPositions_ae {ι : Type*} [Fintype ι]
    (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (e d₁ d₂ : Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z : ι → ℂ) (s : Spins n) :
    (fun x => groundDipoleSourceSpinor S 0 e (A d₁) (B d₂)
      Finset.univ z (fun i => rotateClosedForm S.card A (u i)) (fun i => rotateClosedForm (n - S.card) B (v i))
      s (rotateProductPositions S A B x)) =ᵐ[volume]
      bodyFrameRotatedDipoleSourceSpinor S A B e d₁ d₂ u v z s := by
  let R := rotateProductPositions S A B
  let E := electronicClusterFinSplit S
  let U (i : ι) := rotateClosedForm S.card A (u i)
  let V (i : ι) := rotateClosedForm (n - S.card) B (v i)
  have h (x : Positions n) :
      electronicDipoleInteraction e (A d₁) (B d₂) (E (R x)) =
      dipoleDipoleCoefficient e (A (d₁ - ∑ i, (E x).1 i)) (B (d₂ - ∑ j, (E x).2 j)) := by
    simp only [E, R, electronicClusterFinSplit_rotateProductPositions, electronicDipoleInteraction]
    change dipoleDipoleCoefficient e
      (A d₁ - ∑ i, A ((E x).1 i)) (B d₂ - ∑ j, B ((E x).2 j)) = _
    rw [← map_sum, ← map_sum, ← map_sub, ← map_sub]
  filter_upwards [(measurePreserving_electronicClusterFinSplit S).quasiMeasurePreserving.ae
    (bodyFrameProductSumValue_rotate_ae S A B u v z s)] with x h₃
  change bodyFrameProductSumValue S U V z s
      (bodyFrameRotatePositions S.card (n - S.card) A B (E x)) =
        bodyFrameProductSumValue S u v z s (E x) at h₃
  rw [← electronicClusterFinSplit_rotateProductPositions] at h₃
  change electronicDipoleInteraction e (A d₁) (B d₂) (E (R x - 0)) •
      bodyFrameProductSumValue S U V z s (E (R x - 0)) = _
  rw [sub_zero, h, h₃]
  rfl

/-- The physical uncut dipole source at the rotated shapes is precisely
the transport of the fixed-frame source with independently rotated dipoles. -/
theorem rotateProductAmbientSpinor_groundDipoleSource {ι : Type*} [Fintype ι]
    (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (e d₁ d₂ : Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z : ι → ℂ) (w w' : FermionAmbientL2 n)
    (hw : ∀ s, (w s : Positions n → ℂ) =ᵐ[volume] bodyFrameRotatedDipoleSourceSpinor S A B e d₁ d₂ u v z s)
    (hw' : ∀ s, (w' s : Positions n → ℂ) =ᵐ[volume] groundDipoleSourceSpinor S 0 e (A d₁) (B d₂)
      Finset.univ z (fun i => rotateClosedForm S.card A (u i))
      (fun i => rotateClosedForm (n - S.card) B (v i)) s) :
    rotateProductAmbientSpinor S A B w = w' := by
  apply PiLp.ext
  intro s
  apply Lp.ext
  let R := rotateProductPositions S A B
  have hc : (fun x => w' s (R x)) =ᵐ[volume] fun x => w s x := by
    filter_upwards [(measurePreserving_rotateProductPositions S A B).quasiMeasurePreserving.ae (hw' s),
      groundDipoleSourceSpinor_rotateProductPositions_ae S A B e d₁ d₂ u v z s, hw s] with x h₁ h₂ h₃
    exact h₁.trans (h₂.trans h₃.symm)
  filter_upwards [rotateProductAmbientSpinor_ae S A B w s,
    (measurePreserving_rotateProductPositions S A.symm B.symm).quasiMeasurePreserving.ae hc] with x hx hy
  change rotateProductAmbientSpinor S A B w s x = w s (rotateProductPositions S A.symm B.symm x) at hx
  change w' s (R (rotateProductPositions S A.symm B.symm x)) =
    w s (rotateProductPositions S A.symm B.symm x) at hy
  rw [← rotateProductPositions_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at hy
  rw [← rotateProductPositions_symm_apply S A B] at hx
  exact hx.trans hy.symm

/-- A physical rotated source determines a unique source in the fixed
coordinates, by inverse orthogonal pullback. -/
theorem exists_bodyFrameRotatedDipoleSource_of_rotated {ι : Type*} [Fintype ι]
    (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (e d₁ d₂ : Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z : ι → ℂ) (w' : FermionAmbientL2 n)
    (hw' : ∀ s, (w' s : Positions n → ℂ) =ᵐ[volume] groundDipoleSourceSpinor S 0 e (A d₁) (B d₂)
      Finset.univ z (fun i => rotateClosedForm S.card A (u i))
      (fun i => rotateClosedForm (n - S.card) B (v i)) s) :
    ∃ w : FermionAmbientL2 n,
      (∀ s, (w s : Positions n → ℂ) =ᵐ[volume] bodyFrameRotatedDipoleSourceSpinor S A B e d₁ d₂ u v z s) ∧
      rotateProductAmbientSpinor S A B w = w' := by
  let w := rotateProductAmbientSpinor S A.symm B.symm w'
  have hw (s : Spins n) :
      (w s : Positions n → ℂ) =ᵐ[volume] bodyFrameRotatedDipoleSourceSpinor S A B e d₁ d₂ u v z s := by
    have h := rotateProductAmbientSpinor_ae S A.symm B.symm w' s
    simp only [LinearIsometryEquiv.symm_symm] at h
    filter_upwards [h, (measurePreserving_rotateProductPositions S A B).quasiMeasurePreserving.ae (hw' s),
      groundDipoleSourceSpinor_rotateProductPositions_ae S A B e d₁ d₂ u v z s] with x h₁ h₂ h₃
    exact h₁.trans (h₂.trans h₃)
  exact ⟨w, hw, rotateProductAmbientSpinor_groundDipoleSource S A B e d₁ d₂ u v z w w' hw hw'⟩

end Isomerization
