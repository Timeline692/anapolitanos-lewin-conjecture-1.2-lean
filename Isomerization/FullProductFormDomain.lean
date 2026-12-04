import Isomerization.ClosedJetIntegrals
import Isomerization.ClusterProductPermutation
import Isomerization.FragmentGroundBasis

open MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- Fermionic antisymmetry for all permutations preserving the two blocks. -/
def blockAntisymmetric (S : Finset (Fin n)) (ψ : Spinor n) : Prop :=
  ∀ (p : Equiv.Perm (Fin n)), (∀ i, p i ∈ S ↔ i ∈ S) →
    ∀ s x, ψ (s ∘ p) (x ∘ p) = ((p.sign : ℤ) : ℂ) * ψ s x

/-- The smooth compactly supported core of the decoupled two-fragment form. -/
def FullProductFormCore (S : Finset (Fin n)) : Submodule ℂ (Spinor n) where
  carrier := {ψ | blockAntisymmetric S ψ ∧ ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)}
  zero_mem' := by
    exact ⟨fun _ _ _ _ => by simp, fun _ => ⟨contDiff_const, HasCompactSupport.zero⟩⟩
  add_mem' := by
    rintro ψ φ ⟨hψ, hψs⟩ ⟨hφ, hφs⟩
    refine ⟨?_, fun s => ⟨(hψs s).1.add (hφs s).1, (hψs s).2.add (hφs s).2⟩⟩
    intro p hp s x
    change ψ (s ∘ p) (x ∘ p) + φ (s ∘ p) (x ∘ p) =
      ((p.sign : ℤ) : ℂ) * (ψ s x + φ s x)
    rw [hψ p hp, hφ p hp, mul_add]
  smul_mem' := by
    rintro a ψ ⟨hψ, hψs⟩
    refine ⟨?_, fun s => ⟨(hψs s).1.const_smul a, (hψs s).2.mono ?_⟩⟩
    · intro p hp s x
      change a * ψ (s ∘ p) (x ∘ p) = ((p.sign : ℤ) : ℂ) * (a * ψ s x)
      rw [hψ p hp, mul_left_comm a]
    · intro x hx hzero
      apply hx
      change a * ψ s x = 0
      rw [hzero, mul_zero]

/-- An elementary product belongs to the block-antisymmetric core. -/
def fullProductCore_clusterProduct (S : Finset (Fin n)) (ψ : FermionFormCore S.card)
    (φ : FermionFormCore (n - S.card)) : FullProductFormCore S :=
  ⟨clusterProduct S ψ.val φ.val,
    clusterProduct_perm S ψ.property.1 φ.property.1,
    clusterProduct_smooth_compact S ψ.property.2 φ.property.2⟩

private def fullProductJetEntry (ψ : Spinor n) : JetIndex n → Positions n → ℂ
  | (s, none) => ψ s
  | (s, some (i, j)) => fun x => fderiv ℝ (ψ s) x (coordinateDirection i j)

private theorem fullProductJetEntry_continuous_compact {S : Finset (Fin n)}
    (ψ : FullProductFormCore S) (a : JetIndex n) :
    Continuous (fullProductJetEntry ψ.val a) ∧ HasCompactSupport (fullProductJetEntry ψ.val a) := by
  rcases a with ⟨s, _ | ⟨i, j⟩⟩
  · exact ⟨(ψ.property.2 s).1.continuous, (ψ.property.2 s).2⟩
  · exact ⟨((ψ.property.2 s).1.continuous_fderiv (by simp)).clm_apply continuous_const,
      (ψ.property.2 s).2.fderiv_apply ℝ (coordinateDirection i j)⟩

private theorem fullProductJetEntry_memLp {S : Finset (Fin n)}
    (ψ : FullProductFormCore S) (a : JetIndex n) : MemLp (fullProductJetEntry ψ.val a) 2 volume :=
  (fullProductJetEntry_continuous_compact ψ a).1.memLp_of_hasCompactSupport
    (fullProductJetEntry_continuous_compact ψ a).2

private theorem fullProductJetEntry_add {S : Finset (Fin n)} (ψ φ : FullProductFormCore S)
    (a : JetIndex n) : fullProductJetEntry (ψ + φ).val a =
      fullProductJetEntry ψ.val a + fullProductJetEntry φ.val a := by
  rcases a with ⟨s, _ | ⟨i, j⟩⟩
  · rfl
  · funext x
    change fderiv ℝ (ψ.val s + φ.val s) x (coordinateDirection i j) = _
    rw [fderiv_add ((ψ.property.2 s).1.differentiable (by simp) x)
      ((φ.property.2 s).1.differentiable (by simp) x)]
    rfl

private theorem fullProductJetEntry_smul {S : Finset (Fin n)} (z : ℂ) (ψ : FullProductFormCore S)
    (a : JetIndex n) : fullProductJetEntry (z • ψ).val a = z • fullProductJetEntry ψ.val a := by
  rcases a with ⟨s, _ | ⟨i, j⟩⟩
  · rfl
  · funext x
    change fderiv ℝ (z • ψ.val s) x (coordinateDirection i j) = _
    rw [fderiv_const_smul ((ψ.property.2 s).1.differentiable (by simp) x) z]
    rfl

/-- Values and coordinate derivatives of a block-antisymmetric smooth spinor. -/
def fullProductCoreGraph (S : Finset (Fin n)) : FullProductFormCore S →ₗ[ℂ] SobolevJet n where
  toFun ψ := WithLp.toLp 2 (fun a => (fullProductJetEntry_memLp ψ a).toLp _)
  map_add' ψ φ := by
    apply PiLp.ext
    intro a
    change (fullProductJetEntry_memLp (ψ + φ) a).toLp _ =
      (fullProductJetEntry_memLp ψ a).toLp _ + (fullProductJetEntry_memLp φ a).toLp _
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_forall (congrFun (fullProductJetEntry_add ψ φ a)))
  map_smul' z ψ := by
    apply PiLp.ext
    intro a
    change (fullProductJetEntry_memLp (z • ψ) a).toLp _ = z • (fullProductJetEntry_memLp ψ a).toLp _
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_forall (congrFun (fullProductJetEntry_smul z ψ a)))

theorem fullProductCoreGraph_massEntry (S : Finset (Fin n)) (ψ : FullProductFormCore S) (s : Spins n) :
    (fullProductCoreGraph S ψ (s, none) : Positions n → ℂ) =ᵐ[volume] ψ.val s :=
  MemLp.coeFn_toLp (fullProductJetEntry_memLp ψ (s, none))

theorem fullProductCoreGraph_derivativeEntry (S : Finset (Fin n)) (ψ : FullProductFormCore S)
    (s : Spins n) (i : Fin n) (j : Fin 3) :
    (fullProductCoreGraph S ψ (s, some (i, j)) : Positions n → ℂ) =ᵐ[volume]
      fun x => fderiv ℝ (ψ.val s) x (coordinateDirection i j) :=
  MemLp.coeFn_toLp (fullProductJetEntry_memLp ψ (s, some (i, j)))

theorem fullProductCoreGraph_injective (S : Finset (Fin n)) : Function.Injective (fullProductCoreGraph S) := by
  intro ψ φ h
  apply Subtype.ext
  funext s
  apply ((ψ.property.2 s).1.continuous.ae_eq_iff_eq volume (φ.property.2 s).1.continuous).mp
  have he : fullProductCoreGraph S ψ (s, none) = fullProductCoreGraph S φ (s, none) :=
    congrArg (fun v : SobolevJet n => v (s, none)) h
  refine (fullProductCoreGraph_massEntry S ψ s).symm.trans ?_
  rw [he]
  exact fullProductCoreGraph_massEntry S φ s

/-- The complete block-antisymmetric Sobolev graph. -/
def fullProductFormDomain (S : Finset (Fin n)) : Submodule ℂ (SobolevJet n) :=
  (LinearMap.range (fullProductCoreGraph S)).topologicalClosure

instance (S : Finset (Fin n)) : CompleteSpace (fullProductFormDomain S) := by
  unfold fullProductFormDomain
  infer_instance

def fullProductCoreToClosure (S : Finset (Fin n)) : FullProductFormCore S →ₗ[ℂ] fullProductFormDomain S :=
  (fullProductCoreGraph S).codRestrict (fullProductFormDomain S)
    (fun ψ => Submodule.le_topologicalClosure _ ⟨ψ, rfl⟩)

@[simp] theorem fullProductCoreToClosure_val (S : Finset (Fin n)) (ψ : FullProductFormCore S) :
    (fullProductCoreToClosure S ψ).val = fullProductCoreGraph S ψ := rfl

theorem fullProductCoreToClosure_denseRange (S : Finset (Fin n)) : DenseRange (fullProductCoreToClosure S) := by
  intro u
  rw [closure_subtype, ← Set.range_comp]
  exact u.property

/-- The derivatives of every full product graph state lie in the closed
directional derivative graphs used by the integration-by-parts estimates. -/
theorem fullProductFormDomain_directionalDerivativeGraph (S : Finset (Fin n))
    (u : fullProductFormDomain S) (s : Spins n) (i : Fin n) (j : Fin 3) :
    (u.val (s, none), u.val (s, some (i, j))) ∈
      closure (directionalDerivativeGraph n (coordinateDirection i j)) := by
  let p (z : SobolevJet n) : SpinorL2 n × SpinorL2 n := (z (s, none), z (s, some (i, j)))
  have hp : Continuous p :=
    (PiLp.continuous_apply 2 (fun _ : JetIndex n => SpinorL2 n) (s, none)).prodMk
      (PiLp.continuous_apply 2 (fun _ : JetIndex n => SpinorL2 n) (s, some (i, j)))
  have hu : u.val ∈ closure (LinearMap.range (fullProductCoreGraph S) : Set (SobolevJet n)) := u.property
  apply closure_mono _ (mem_closure_image hp.continuousAt hu)
  rintro _ ⟨_, ⟨ψ, rfl⟩, rfl⟩
  exact ⟨ψ.val s, (ψ.property.2 s).1, (ψ.property.2 s).2, rfl⟩

private theorem fullProductFormDomain_zero_of_values_zero (S : Finset (Fin n))
    (u : fullProductFormDomain S) (hu : ∀ s : Spins n, u.val (s, none) = 0) : u = 0 := by
  apply Subtype.ext
  apply PiLp.ext
  rintro ⟨s, _ | ⟨i, j⟩⟩
  · exact hu s
  · have hp := fullProductFormDomain_directionalDerivativeGraph S u s i j
    rw [hu s] at hp
    exact directionalDerivative_closable n (coordinateDirection i j) _ hp

private def fullProductJetValues (n : ℕ) : SobolevJet n →L[ℂ] FermionAmbientL2 n where
  toFun u := WithLp.toLp 2 (fun s => u (s, none))
  map_add' _ _ := PiLp.ext (fun _ => rfl)
  map_smul' _ _ := PiLp.ext (fun _ => rfl)
  cont := (PiLp.continuous_toLp 2 (fun _ : Spins n => SpinorL2 n)).comp (continuous_pi fun s =>
    PiLp.continuous_apply 2 (fun _ : JetIndex n => SpinorL2 n) (s, none))

/-- The values of a full product graph state in spin-summed physical L². -/
def fullProductAmbientEmbedding (S : Finset (Fin n)) : fullProductFormDomain S →L[ℂ] FermionAmbientL2 n :=
  (fullProductJetValues n).comp (Submodule.subtypeL (fullProductFormDomain S))

@[simp] theorem fullProductAmbientEmbedding_apply (S : Finset (Fin n)) (u : fullProductFormDomain S)
    (s : Spins n) : fullProductAmbientEmbedding S u s = u.val (s, none) := rfl

theorem fullProductAmbientEmbedding_injective (S : Finset (Fin n)) :
    Function.Injective (fullProductAmbientEmbedding S) := by
  intro u v h
  apply sub_eq_zero.mp
  apply fullProductFormDomain_zero_of_values_zero S
  intro s
  change u.val (s, none) - v.val (s, none) = 0
  exact sub_eq_zero.mpr (congrArg (fun z : FermionAmbientL2 n => z s) h)

theorem fullProductAmbientEmbedding_core (S : Finset (Fin n)) (ψ : FullProductFormCore S) :
    fullProductAmbientEmbedding S (fullProductCoreToClosure S ψ) = smoothSpinorAmbientL2 ψ.val ψ.property.2 := by
  apply PiLp.ext
  intro s
  apply Lp.ext
  exact (fullProductCoreGraph_massEntry S ψ s).trans (smoothSpinorAmbientL2_ae ψ.val ψ.property.2 s).symm

def fullProductCoreToAmbientL2 (S : Finset (Fin n)) : FullProductFormCore S →ₗ[ℂ] FermionAmbientL2 n :=
  (fullProductAmbientEmbedding S).toLinearMap.comp (fullProductCoreToClosure S)

/-- The physical Hilbert space obtained by L² closure of the smooth core. -/
def fullProductPhysicalSpace (S : Finset (Fin n)) : Submodule ℂ (FermionAmbientL2 n) :=
  (LinearMap.range (fullProductCoreToAmbientL2 S)).topologicalClosure

instance (S : Finset (Fin n)) : CompleteSpace (fullProductPhysicalSpace S) := by
  unfold fullProductPhysicalSpace
  infer_instance

/-- A dense and injective physical embedding of the full closed form domain. -/
def fullProductFormEmbedding (S : Finset (Fin n)) : fullProductFormDomain S →L[ℂ] fullProductPhysicalSpace S :=
  (fullProductAmbientEmbedding S).codRestrict (fullProductPhysicalSpace S) fun u => by
    refine (fullProductCoreToClosure_denseRange S).induction_on u
      ((Submodule.isClosed_topologicalClosure _).preimage (fullProductAmbientEmbedding S).continuous) ?_
    intro ψ
    exact Submodule.le_topologicalClosure _ ⟨ψ, rfl⟩

@[simp] theorem fullProductFormEmbedding_val (S : Finset (Fin n)) (u : fullProductFormDomain S) :
    (fullProductFormEmbedding S u).val = fullProductAmbientEmbedding S u := rfl

theorem fullProductFormEmbedding_injective (S : Finset (Fin n)) :
    Function.Injective (fullProductFormEmbedding S) :=
  fun _ _ h => fullProductAmbientEmbedding_injective S (congrArg Subtype.val h)

theorem fullProductFormEmbedding_denseRange (S : Finset (Fin n)) :
    DenseRange (fullProductFormEmbedding S) := by
  intro u
  rw [closure_subtype, ← Set.range_comp]
  apply closure_mono _ u.property
  rintro _ ⟨ψ, rfl⟩
  exact ⟨fullProductCoreToClosure S ψ, rfl⟩

def fullProductFormMass (S : Finset (Fin n)) (u : fullProductFormDomain S) : ℝ :=
  ‖fullProductAmbientEmbedding S u‖ ^ 2

theorem fullProductFormMass_eq_norm_sq_ambientEmbedding (S : Finset (Fin n)) (u : fullProductFormDomain S) :
    fullProductFormMass S u = ‖fullProductAmbientEmbedding S u‖ ^ 2 := rfl

theorem fullProductFormMass_eq_norm_sq_formEmbedding (S : Finset (Fin n)) (u : fullProductFormDomain S) :
    fullProductFormMass S u = ‖fullProductFormEmbedding S u‖ ^ 2 := rfl

theorem fullProductFormMass_core (S : Finset (Fin n)) (ψ : FullProductFormCore S) :
    fullProductFormMass S (fullProductCoreToClosure S ψ) = mass ψ.val := by
  rw [fullProductFormMass, fullProductAmbientEmbedding_core, smoothSpinorAmbientL2_norm_sq]

def fullProductFormKineticEnergy (S : Finset (Fin n)) (u : fullProductFormDomain S) : ℝ :=
  ∑ s, ∑ i, ∑ j : Fin 3, ‖u.val (s, some (i, j))‖ ^ 2

theorem fullProductFormKineticEnergy_core (S : Finset (Fin n)) (ψ : FullProductFormCore S) :
    fullProductFormKineticEnergy S (fullProductCoreToClosure S ψ) = kineticEnergy ψ.val := by
  unfold fullProductFormKineticEnergy kineticEnergy electronKineticEnergy
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [fullProductCoreToClosure_val, spinorL2_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [fullProductCoreGraph_derivativeEntry S ψ s i j] with x hx
    rw [hx]
  · intro j _
    exact continuous_compact_mass_integrable (fullProductJetEntry_continuous_compact ψ (s, some (i, j))).1
      (fullProductJetEntry_continuous_compact ψ (s, some (i, j))).2

theorem fullProductFormDomain_norm_sq (S : Finset (Fin n)) (u : fullProductFormDomain S) :
    ‖u‖ ^ 2 = fullProductFormMass S u + fullProductFormKineticEnergy S u := by
  change ‖u.val‖ ^ 2 = fullProductFormMass S u + fullProductFormKineticEnergy S u
  rw [PiLp.norm_sq_eq_of_L2, fullProductFormMass, PiLp.norm_sq_eq_of_L2, fullProductFormKineticEnergy,
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_option, Fintype.sum_prod_type, fullProductAmbientEmbedding_apply]
  rw [Finset.sum_add_distrib]

theorem fullProductCoreGraph_norm_sq (S : Finset (Fin n)) (ψ : FullProductFormCore S) :
    ‖fullProductCoreGraph S ψ‖ ^ 2 = mass ψ.val + kineticEnergy ψ.val := by
  change ‖fullProductCoreToClosure S ψ‖ ^ 2 = _
  rw [fullProductFormDomain_norm_sq, fullProductFormMass_core, fullProductFormKineticEnergy_core]

end Isomerization
