import Isomerization.CoulombFubini
import Mathlib.Data.Finset.Sort

open MeasureTheory

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- Split the electronic configuration by a subset of its labels. -/
def electronicClusterSplit (S : Finset (Fin n)) :
    Positions n ≃ᵐ ({i : Fin n // i ∈ S} → Spatial) × ({i : Fin n // i ∉ S} → Spatial) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => Spatial) (fun i => i ∈ S)

theorem measurePreserving_electronicClusterSplit (S : Finset (Fin n)) :
    MeasurePreserving (electronicClusterSplit S) := by
  have h := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin n => Spatial) (fun i => i ∈ S)
  have hin : Subtype.fintype (fun i : Fin n => i ∈ S) = Finset.Subtype.fintype S :=
    Subsingleton.elim _ _
  rw [hin] at h
  exact h

/-- Enumerate the electrons in the selected cluster in increasing label order. -/
def clusterInsideIndex (S : Finset (Fin n)) : {i : Fin n // i ∈ S} ≃ Fin S.card :=
  (S.orderIsoOfFin rfl).toEquiv.symm

/-- Enumerate the complementary cluster in increasing label order. -/
def clusterOutsideIndex (S : Finset (Fin n)) : {i : Fin n // i ∉ S} ≃ Fin (n - S.card) :=
  ((Sᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin])).toEquiv.trans
    (Equiv.setCongr S.coe_compl)).symm

@[simp]
theorem clusterInsideIndex_symm_coe (S : Finset (Fin n)) (i : Fin S.card) :
    ((clusterInsideIndex S).symm i : Fin n) = S.orderEmbOfFin rfl i := rfl

@[simp]
theorem clusterOutsideIndex_symm_coe (S : Finset (Fin n)) (i : Fin (n - S.card)) :
    ((clusterOutsideIndex S).symm i : Fin n) =
      Sᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]) i := rfl

theorem clusterInsideIndex_symm_strictMono (S : Finset (Fin n)) :
    StrictMono (fun i : Fin S.card => ((clusterInsideIndex S).symm i : Fin n)) :=
  (S.orderEmbOfFin rfl).strictMono

theorem clusterOutsideIndex_symm_strictMono (S : Finset (Fin n)) :
    StrictMono (fun i : Fin (n - S.card) => ((clusterOutsideIndex S).symm i : Fin n)) :=
  (Sᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin])).strictMono

/-- The same split with both fragment configurations in the `Positions` type. -/
def electronicClusterFinSplit (S : Finset (Fin n)) :
    Positions n ≃ᵐ Positions S.card × Positions (n - S.card) :=
  (electronicClusterSplit S).trans <|
    (MeasurableEquiv.piCongrLeft (fun _ => Spatial) (clusterInsideIndex S)).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ => Spatial) (clusterOutsideIndex S))

theorem measurePreserving_electronicClusterFinSplit (S : Finset (Fin n)) :
    MeasurePreserving (electronicClusterFinSplit S) := by
  exact ((volume_measurePreserving_piCongrLeft (fun _ => Spatial) (clusterInsideIndex S)).prod
      (volume_measurePreserving_piCongrLeft (fun _ => Spatial) (clusterOutsideIndex S))).comp
    (measurePreserving_electronicClusterSplit S)

@[simp]
theorem electronicClusterFinSplit_left (S : Finset (Fin n)) (x : Positions n) (i : S) :
    (electronicClusterFinSplit S x).1 (clusterInsideIndex S i) = x i := by
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Spatial) (clusterInsideIndex S)
    ((electronicClusterSplit S x).1) i

@[simp]
theorem electronicClusterFinSplit_right (S : Finset (Fin n)) (x : Positions n)
    (i : {i : Fin n // i ∉ S}) :
    (electronicClusterFinSplit S x).2 (clusterOutsideIndex S i) = x i := by
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Spatial) (clusterOutsideIndex S)
    ((electronicClusterSplit S x).2) i

@[simp]
theorem electronicClusterFinSplit_symm_inside (S : Finset (Fin n))
    (x : Positions S.card) (y : Positions (n - S.card)) (i : S) :
    (electronicClusterFinSplit S).symm (x, y) i = x (clusterInsideIndex S i) := by
  rw [← electronicClusterFinSplit_left S ((electronicClusterFinSplit S).symm (x, y)) i,
    MeasurableEquiv.apply_symm_apply]

@[simp]
theorem electronicClusterFinSplit_symm_outside (S : Finset (Fin n))
    (x : Positions S.card) (y : Positions (n - S.card)) (i : {i : Fin n // i ∉ S}) :
    (electronicClusterFinSplit S).symm (x, y) i = y (clusterOutsideIndex S i) := by
  rw [← electronicClusterFinSplit_right S ((electronicClusterFinSplit S).symm (x, y)) i,
    MeasurableEquiv.apply_symm_apply]

section Integration

variable {E : Type*} [NormedAddCommGroup E]

theorem integrable_electronicClusterFinSplit_iff (S : Finset (Fin n)) (f : Positions n → E) :
    Integrable (fun p => f ((electronicClusterFinSplit S).symm p)) ↔ Integrable f :=
  (measurePreserving_electronicClusterFinSplit S).symm.integrable_comp_emb
    (electronicClusterFinSplit S).symm.measurableEmbedding

theorem ae_integrable_electronicClusterFinSlice (S : Finset (Fin n))
    {f : Positions n → E} (hf : Integrable f) :
    ∀ᵐ x : Positions S.card ∂volume, Integrable
      (fun y : Positions (n - S.card) => f ((electronicClusterFinSplit S).symm (x, y))) :=
  ((integrable_electronicClusterFinSplit_iff S f).mpr hf).prod_right_ae

variable [NormedSpace ℝ E]

/-- Fubini's theorem for the selected electrons and their complement. -/
theorem integral_electronicClusterFinSplit (S : Finset (Fin n)) {f : Positions n → E}
    (hf : Integrable f) :
    (∫ x, f x) =
      ∫ x : Positions S.card, ∫ y : Positions (n - S.card),
        f ((electronicClusterFinSplit S).symm (x, y)) := by
  let e := electronicClusterFinSplit S
  calc
    (∫ x, f x) = ∫ p, f (e.symm p) :=
      ((measurePreserving_electronicClusterFinSplit S).symm.integral_comp
        e.symm.measurableEmbedding f).symm
    _ = _ := integral_prod _ ((integrable_electronicClusterFinSplit_iff S f).mpr hf)

end Integration

end Isomerization
