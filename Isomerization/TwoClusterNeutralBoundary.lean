import Isomerization.TwoClusterBoundaryBinding
import Isomerization.NeutralDispersionRayleigh
import Isomerization.NeutralMolecularExpansion

open Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {α β : Type*}

private theorem nuclearFragmentIndices_relabel (m : Molecule) (ν : Fin m.nuclei → β)
    (e : α ≃ β) (a : α) :
    nuclearFragmentIndices m (e.symm ∘ ν) a = nuclearFragmentIndices m ν (e a) := by
  ext i
  simp only [mem_nuclearFragmentIndices, Function.comp_apply, Equiv.symm_apply_eq]

private def fragmentFromIndices (m : Molecule) (S : Finset (Fin m.nuclei)) : Molecule where
  nuclei := S.card
  charge i := m.charge (S.orderEmbOfFin rfl i)
  positive i := m.positive (S.orderEmbOfFin rfl i)

private def fragmentConfigFromIndices (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin m.nuclei)) : Configuration (fragmentFromIndices m S) :=
  ⟨fun i => Y.val (S.orderEmbOfFin rfl i), Y.property.comp (S.orderEmbOfFin rfl).injective⟩

/-- Relabeling fragments leaves every individual nuclear molecule unchanged. -/
theorem nuclearFragment_relabel (m : Molecule) (ν : Fin m.nuclei → β)
    (e : α ≃ β) (a : α) :
    nuclearFragment m (e.symm ∘ ν) a = nuclearFragment m ν (e a) :=
  congrArg (fragmentFromIndices m) (nuclearFragmentIndices_relabel m ν e a)

/-- View an unchanged fragment configuration with the new cluster label. -/
def relabelFragmentShape (m : Molecule) (ν : Fin m.nuclei → β) (e : α ≃ β)
    (Q : ∀ b, Configuration (nuclearFragment m ν b)) (a : α) :
    Configuration (nuclearFragment m (e.symm ∘ ν) a) :=
  cast (congrArg Configuration (nuclearFragment_relabel m ν e a).symm) (Q (e a))

private theorem nuclearFragmentConfiguration_relabel (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → β) (e : α ≃ β) (a : α) :
    nuclearFragmentConfiguration m Y (e.symm ∘ ν) a =
      relabelFragmentShape m ν e (nuclearFragmentConfiguration m Y ν) a := by
  have hCast (S T : Finset (Fin m.nuclei)) (h : S = T) :
      fragmentConfigFromIndices m Y S =
        cast (congrArg (fun U => Configuration (fragmentFromIndices m U)) h.symm)
          (fragmentConfigFromIndices m Y T) := by
    subst T
    rfl
  exact hCast _ _ (nuclearFragmentIndices_relabel m ν e a)

private theorem relabelFragmentShape_translate (m : Molecule) (ν : Fin m.nuclei → β)
    (e : α ≃ β) (Q : ∀ b, Configuration (nuclearFragment m ν b)) (c : β → Spatial) (a : α) :
    relabelFragmentShape m ν e (fun b => translate (nuclearFragment m ν b) (c b) (Q b)) a =
      translate (nuclearFragment m (e.symm ∘ ν) a) (c (e a)) (relabelFragmentShape m ν e Q a) := by
  have hCast {M N : Molecule} (h : M = N) (q : Configuration N) :
      cast (congrArg Configuration h.symm) (translate N (c (e a)) q) =
        translate M (c (e a)) (cast (congrArg Configuration h.symm) q) := by
    subst M
    rfl
  exact hCast (nuclearFragment_relabel m ν e a) (Q (e a))

private theorem dissociationThreshold_relabel [Fintype α] [Fintype β] (e : α ≃ β)
    (energy : β → ℕ → ℝ) (n : ℕ) :
    dissociationThreshold (fun a => energy (e a)) n = dissociationThreshold energy n := by
  unfold dissociationThreshold
  apply congrArg sInf
  ext E
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨⟨p.val ∘ e.symm, (e.symm.sum_comp p.val).trans p.property⟩, ?_⟩
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      (e.symm.sum_comp (fun a => energy (e a) (p.val a)))
  · rintro ⟨p, rfl⟩
    refine ⟨⟨p.val ∘ e, (e.sum_comp p.val).trans p.property⟩, ?_⟩
    exact e.sum_comp (fun b => energy b (p.val b))

set_option maxHeartbeats 1500000 in
/-- The allocation threshold is unchanged by any bijection of fragment labels. -/
theorem fragmentThreshold_relabel [Fintype α] [Fintype β] (m : Molecule)
    (ν : Fin m.nuclei → β) (e : α ≃ β)
    (Q : ∀ b, Configuration (nuclearFragment m ν b)) (n : ℕ) :
    fragmentThreshold (nuclearFragment m (e.symm ∘ ν)) (relabelFragmentShape m ν e Q) n =
      fragmentThreshold (nuclearFragment m ν) Q n := by
  have hCast {M N : Molecule} (h : M = N) (q : Configuration N) (k : ℕ) :
      fragmentGroundEnergy M (cast (congrArg Configuration h.symm) q) k =
        fragmentGroundEnergy N q k := by
    subst M
    rfl
  let E (b : β) (k : ℕ) := fragmentGroundEnergy (nuclearFragment m ν b) (Q b) k
  calc
    _ = dissociationThreshold (fun a => E (e a)) n := by
      unfold fragmentThreshold
      apply congrArg (fun energy => dissociationThreshold energy n)
      funext a k
      exact hCast (nuclearFragment_relabel m ν e a) (Q (e a)) k
    _ = _ := dissociationThreshold_relabel e E n

theorem relabelNuclearCluster_nuclei_pos {m : Molecule} {i : Fin m.nuclei}
    (x : NuclearCompactification m i) (ξ : Bool ≃ NuclearClusterIndex x) (a : Bool) :
    0 < (nuclearFragment m (ξ.symm ∘ nuclearClusterLabel x) a).nuclei := by
  rw [nuclearFragment_relabel m (nuclearClusterLabel x) ξ a]
  exact Finset.card_pos.mpr ⟨(ξ a).out, (mem_nuclearFragmentIndices _ _ _ _).mpr (nuclearClusterLabel_out (ξ a))⟩

set_option maxHeartbeats 2500000 in
/-- Binding on an eventually separated ray with Boolean fragment labels
gives strict-sublevel approximation of the original compactified point. -/
theorem twoClusterBoundary_mem_strictClosure_of_neutral_rayBinding
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i)
    (Q : ∀ b, Configuration (nuclearFragment m (nuclearClusterLabel x) b))
    (hQ : ∀ b j,
      x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) b j, b.out) = ↑((Q b).val j))
    (ξ : Bool ≃ NuclearClusterIndex x) (σ : Fin m.electrons → Bool)
    (e : {e : Spatial // ‖e‖ = 1}) (L : ℝ) :
    let ν := ξ.symm ∘ nuclearClusterLabel x
    let Z := relabelFragmentShape m (nuclearClusterLabel x) ξ Q
    let S := electronicRegionIndices (some ∘ σ) false
    clusterAssignmentAllocation σ = neutralFragmentAllocation m ν →
    (∀ p : ElectronAllocation Bool m.electrons, p ≠ neutralFragmentAllocation m ν →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (nuclearFragment m ν a).electrons) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (p.val a)) →
    (∀ (Y : Configuration m) (c : Bool → Spatial) (r : ℝ),
      L ≤ r → c true - c false = r • e.val →
      nuclearFragmentConfiguration m Y ν false =
        translate (nuclearFragment m ν false) (c false) (Z false) →
      nuclearFragmentConfiguration m Y ν true =
        translate (nuclearFragment m ν true) (c true) (Z true) →
      groundEnergy m Y <
        fullProductGroundEnergy (nuclearFragment m ν false) (Z false) (nuclearFragment m ν true) (Z true) S) →
    x ∈ closure (nuclearEmbedding '' {Y : AnchoredConfiguration m i |
      groundEnergy m Y.val < fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons}) := by
  intro ν Z S hσ hStrict hBind
  have hThreshold := (fragmentThreshold_relabel m (nuclearClusterLabel x) ξ Q m.electrons).symm.trans
    (fragmentThreshold_eq_neutral_referenceEnergy m ν Z σ hσ hStrict)
  apply twoClusterBoundary_mem_strictClosure_of_rayBinding x Q hQ (ξ false) (ξ true)
    (fun h => Bool.false_ne_true (ξ.injective h)) (fun k => by
      obtain ⟨a, rfl⟩ := ξ.surjective k
      cases a <;> simp) e.val e.property L
  intro Y c r hr hsep hShape
  have hY (a : Bool) : nuclearFragmentConfiguration m Y ν a =
      translate (nuclearFragment m ν a) (c (ξ a)) (Z a) := by
    calc
      _ = relabelFragmentShape m (nuclearClusterLabel x) ξ (nuclearFragmentConfiguration m Y (nuclearClusterLabel x)) a :=
        nuclearFragmentConfiguration_relabel m Y (nuclearClusterLabel x) ξ a
      _ = relabelFragmentShape m (nuclearClusterLabel x) ξ
          (fun b => translate (nuclearFragment m (nuclearClusterLabel x) b) (c b) (Q b)) a :=
        congrArg (fun W => relabelFragmentShape m (nuclearClusterLabel x) ξ W a) (funext hShape)
      _ = _ := relabelFragmentShape_translate m (nuclearClusterLabel x) ξ Q c a
  rw [hThreshold]
  exact hBind Y (c ∘ ξ) r hr hsep (hY false) (hY true)

set_option maxHeartbeats 8500000 in
/-- Strict neutral binding along the prescribed ray gives strict sublevel
approximation of the original compactified point with exactly two clusters. -/
theorem twoClusterBoundary_mem_strictClosure_of_neutral_dispersion
    {m : Molecule} {i : Fin m.nuclei} {ι : Type*} [Fintype ι]
    (x : NuclearCompactification m i)
    (Q : ∀ b, Configuration (nuclearFragment m (nuclearClusterLabel x) b))
    (hQ : ∀ b j,
      x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) b j, b.out) = ↑((Q b).val j))
    (ξ : Bool ≃ NuclearClusterIndex x) (σ : Fin m.electrons → Bool)
    (e : {e : Spatial // ‖e‖ = 1}) :
    let ν := ξ.symm ∘ nuclearClusterLabel x
    let Z := relabelFragmentShape m (nuclearClusterLabel x) ξ Q
    let S := electronicRegionIndices (some ∘ σ) false
    ∀ (_hσ : clusterAssignmentAllocation σ = neutralFragmentAllocation m ν)
      (_hStrict : ∀ p : ElectronAllocation Bool m.electrons, p ≠ neutralFragmentAllocation m ν →
        (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (nuclearFragment m ν a).electrons) <
          ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (p.val a))
      (h₁ : S.card ≤ (nuclearFragment m ν false).electrons)
      (h₂ : m.electrons - S.card ≤ (nuclearFragment m ν true).electrons)
      (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (m.electrons - S.card))
      (D : (Bool → Spatial) → {e : Spatial // ‖e‖ = 1} → PiLp 2 (fun _ : ι => ℂ) → ℂ)
      (C r₀ : ℝ),
      AssignmentNeutralExpansionBound m ν σ (Z false) (Z true) u v D (fun Y _ _ => groundEnergy m Y) C r₀ →
      AssignmentNeutralDispersionModel m ν σ (Z false) (Z true) h₁ h₂ u v D →
      AssignmentZeroCentreGroundCoordinates m ν σ (Z false) (Z true) h₁ h₂ u v →
      (∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) (Z false) _ (u j)) →
      (∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) (Z true) _ (v j)) →
      (∀ (z : PiLp 2 (fun _ : ι => ℂ)), ‖z‖ = 1 → ∀ j : Fin 4,
        (bodyFrameMultipoleMatrixCoefficient m ν (Z false) (Z true) S u v
          (fun j => z j) (fun j => z j) e.val j.succ.succ).re ≤ 0) →
      x ∈ closure (nuclearEmbedding '' {Y : AnchoredConfiguration m i |
        groundEnergy m Y.val < fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons}) := by
  intro ν Z S hσ hStrict h₁ h₂ u v D C r₀ hBound hD hCoords hu hv hPermanent
  obtain ⟨hcard₁, hcard₂⟩ := twoFragment_assignment_cards σ (neutralFragmentAllocation m ν) hσ S rfl
  have hn₁ : 0 < S.card := hcard₁.symm ▸ nuclearFragment_electrons_pos_of_nuclei_pos m ν false
    (relabelNuclearCluster_nuclei_pos x ξ false)
  have hn₂ : 0 < m.electrons - S.card := hcard₂.symm ▸ nuclearFragment_electrons_pos_of_nuclei_pos m ν true
    (relabelNuclearCluster_nuclei_pos x ξ true)
  obtain ⟨L, _, hBind⟩ := hBound.eventually_groundEnergy_below_reference_of_nonpos_permanent
    hD hCoords hn₁ hn₂ hu hv e hPermanent
  exact twoClusterBoundary_mem_strictClosure_of_neutral_rayBinding x Q hQ ξ σ e L hσ hStrict hBind

set_option maxHeartbeats 2500000 in
/-- Nonpositivity of the four permanent terms throughout the product ground
space, in the reference ground basis of a neutral assignment. -/
def AssignmentPermanentRayleighNonpositive (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (σ : Fin m.electrons → Bool)
    (h₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons)
    (h₂ : m.electrons - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons)
    (e : Spatial) : Prop :=
  let S := electronicRegionIndices (some ∘ σ) false
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let hb₁ := fragmentBindingCondition_of_le_charge m₁ (Q false) h₁
  let hb₂ := fragmentBindingCondition_of_le_charge m₂ (Q true) h₂
  let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ (Q false) S.card))
  let J := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ (Q true) (m.electrons - S.card)))
  let u (ij : I × J) := coulombGroundBasisFormOfBinding m₁ (Q false) hb₁ ij.1
  let v (ij : I × J) := coulombGroundBasisFormOfBinding m₂ (Q true) hb₂ ij.2
  ∀ (z : PiLp 2 (fun _ : I × J => ℂ)), ‖z‖ = 1 → ∀ j : Fin 4,
    (bodyFrameMultipoleMatrixCoefficient m ν (Q false) (Q true) S u v
      (fun j => z j) (fun j => z j) e j.succ.succ).re ≤ 0

set_option maxHeartbeats 8500000 in
/-- A strictly neutral two-cluster point lies in the closure of the strict
threshold sublevel when its permanent terms are nonpositive along a ray. -/
theorem twoClusterBoundary_mem_strictClosure_of_nonpos_permanent
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i)
    (Q : ∀ b, Configuration (nuclearFragment m (nuclearClusterLabel x) b))
    (hQ : ∀ b j,
      x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) b j, b.out) = ↑((Q b).val j))
    (ξ : Bool ≃ NuclearClusterIndex x) (e : {e : Spatial // ‖e‖ = 1}) :
    let ν := ξ.symm ∘ nuclearClusterLabel x
    let Z := relabelFragmentShape m (nuclearClusterLabel x) ξ Q
    (∀ p : ElectronAllocation Bool m.electrons, p ≠ neutralFragmentAllocation m ν →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (nuclearFragment m ν a).electrons) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (p.val a)) →
    (∀ σ : Fin m.electrons → Bool, clusterAssignmentAllocation σ = neutralFragmentAllocation m ν →
      ∀ h₁ h₂, AssignmentPermanentRayleighNonpositive m ν Z σ h₁ h₂ e.val) →
    x ∈ closure (nuclearEmbedding '' {Y : AnchoredConfiguration m i |
      groundEnergy m Y.val < fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons}) := by
  intro ν Z hStrict hSign
  obtain ⟨σ, hσ, h₁, h₂, D, hD, C, r₀, hBound⟩ := exists_neutralMolecular_sixthOrder_expansion m ν Z
    (relabelNuclearCluster_nuclei_pos x ξ false) (relabelNuclearCluster_nuclei_pos x ξ true) hStrict
  let S := electronicRegionIndices (some ∘ σ) false
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let hb₁ := fragmentBindingCondition_of_le_charge m₁ (Z false) h₁.le
  let hb₂ := fragmentBindingCondition_of_le_charge m₂ (Z true) h₂.le
  let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ (Z false) S.card))
  let J := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ (Z true) (m.electrons - S.card)))
  let u (ij : I × J) := coulombGroundBasisFormOfBinding m₁ (Z false) hb₁ ij.1
  let v (ij : I × J) := coulombGroundBasisFormOfBinding m₂ (Z true) hb₂ ij.2
  have hCoords : AssignmentZeroCentreGroundCoordinates m ν σ (Z false) (Z true) h₁.le h₂.le u v :=
    exists_assignmentGroundBasisCoordinates σ m₁ (Z false) m₂ (Z true) (fun _ => 0) hb₁ hb₂
      (fragmentBindingCondition_of_le_charge m₁ _ h₁.le) (fragmentBindingCondition_of_le_charge m₂ _ h₂.le)
  exact twoClusterBoundary_mem_strictClosure_of_neutral_dispersion x Q hQ ξ σ e hσ hStrict h₁.le h₂.le u v D C r₀
    hBound hD hCoords
    (fun ij => isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₁ (Z false) hb₁ ij.1)
    (fun ij => isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₂ (Z true) hb₂ ij.2)
    (hSign σ hσ h₁.le h₂.le)

end Isomerization
