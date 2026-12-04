import Isomerization.BoundFragmentProjection
import Isomerization.TranslatedCoulombGap

open ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- The physical ground eigenspace is exactly the image of the ground
space in the graph form domain. -/
theorem mem_coulombHamiltonianGroundEigenspace_iff_exists_formGround (m : Molecule)
    (Y : Configuration m) (f : FermionHilbertL2 n) :
    f ∈ coulombHamiltonianGroundEigenspace m Y n ↔
      ∃ u ∈ closedFragmentGroundSpace m Y n, formEmbedding n u = f := by
  constructor
  · intro h
    let E : ℂ := fragmentGroundEnergy m Y n
    have hg : (f, E • f) ∈ (coulombHamiltonian m Y n).graph := h
    let u := coulombWeakSolution m Y n (E • f - (nuclearEnergyShift m Y n : ℂ) • f)
    have hu : formEmbedding n u = f := (mem_coulombHamiltonian_graph.mp hg).symm
    exact ⟨u, (mem_closedFragmentGroundSpace m Y n u).mpr (by rw [hu]; exact hg), hu⟩
  · rintro ⟨u, hu, rfl⟩
    exact (mem_closedFragmentGroundSpace m Y n u).mp hu

section Transport

variable (m : Molecule) (Y Y' : Configuration m)
  (G : sobolevGraphClosure n ≃ₗᵢ[ℂ] sobolevGraphClosure n)
  (U : FermionHilbertL2 n ≃ₗᵢ[ℂ] FermionHilbertL2 n)
  (hEmbed : ∀ u, formEmbedding n (G u) = U (formEmbedding n u))
  (hForm : ∀ u, closedFragmentEnergyForm m Y' n (G u) = closedFragmentEnergyForm m Y n u)
  (hGround : fragmentGroundEnergy m Y' n = fragmentGroundEnergy m Y n)

include hEmbed hForm hGround

/-- An isometric change of variables preserving physical energy carries the
graph-domain ground space exactly to the transformed ground space. -/
theorem mem_closedFragmentGroundSpace_transport_iff (u : sobolevGraphClosure n) :
    G u ∈ closedFragmentGroundSpace m Y' n ↔ u ∈ closedFragmentGroundSpace m Y n := by
  rw [mem_closedFragmentGroundSpace_iff_form_eq, mem_closedFragmentGroundSpace_iff_form_eq,
    hForm, hGround, closedMass_eq_norm_sq_formEmbedding, closedMass_eq_norm_sq_formEmbedding,
    hEmbed, U.norm_map]

theorem mem_coulombHamiltonianGroundEigenspace_transport_iff (f : FermionHilbertL2 n) :
    U f ∈ coulombHamiltonianGroundEigenspace m Y' n ↔ f ∈ coulombHamiltonianGroundEigenspace m Y n := by
  rw [mem_coulombHamiltonianGroundEigenspace_iff_exists_formGround,
    mem_coulombHamiltonianGroundEigenspace_iff_exists_formGround]
  constructor
  · rintro ⟨u, hu, he⟩
    obtain ⟨v, rfl⟩ := G.surjective u
    exact ⟨v, (mem_closedFragmentGroundSpace_transport_iff m Y Y' G U hEmbed hForm hGround v).mp hu,
      U.injective ((hEmbed v).symm.trans he)⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨G v, (mem_closedFragmentGroundSpace_transport_iff m Y Y' G U hEmbed hForm hGround v).mpr hv,
      hEmbed v⟩

theorem coulombHamiltonianGroundEigenspace_map_eq_transport :
    (coulombHamiltonianGroundEigenspace m Y n).map U.toLinearEquiv.toLinearMap =
      coulombHamiltonianGroundEigenspace m Y' n := by
  ext f
  obtain ⟨g, rfl⟩ := U.surjective f
  constructor
  · rintro ⟨w, hw, he⟩
    change U w = U g at he
    exact (U.injective he) ▸
      (mem_coulombHamiltonianGroundEigenspace_transport_iff m Y Y' G U hEmbed hForm hGround w).mpr hw
  · intro h
    exact ⟨g, (mem_coulombHamiltonianGroundEigenspace_transport_iff m Y Y' G U hEmbed hForm hGround g).mp h, rfl⟩

variable
  (hBinding : 0 < n → fragmentGroundEnergy m Y n < fragmentGroundEnergy m Y (n - 1))
  (hBinding' : 0 < n → fragmentGroundEnergy m Y' n < fragmentGroundEnergy m Y' (n - 1))

/-- The physical ground projections intertwine with the physical isometry. -/
theorem coulombGroundProjectionOfBinding_transport (f : FermionHilbertL2 n) :
    coulombGroundProjectionOfBinding m Y' hBinding' (U f) =
      U (coulombGroundProjectionOfBinding m Y hBinding f) := by
  let K' := coulombHamiltonianGroundEigenspace m Y' n
  letI : CompleteSpace K' := completeSpace_coulombHamiltonianGroundEigenspace_of_binding m Y' hBinding'
  let p := coulombGroundProjectionOfBinding m Y hBinding f
  have hMem (z : FermionHilbertL2 n) : U z ∈ K' ↔ z ∈ coulombHamiltonianGroundEigenspace m Y n :=
    mem_coulombHamiltonianGroundEigenspace_transport_iff m Y Y' G U hEmbed hForm hGround z
  change K'.starProjection (U f) = U p
  apply K'.eq_starProjection_of_mem_orthogonal
  · exact (hMem p).mpr (coulombGroundProjectionOfBinding_mem m Y hBinding f)
  · intro w hw
    obtain ⟨z, rfl⟩ := U.surjective w
    rw [← map_sub, U.inner_map_map]
    exact sub_coulombGroundProjectionOfBinding_mem_orthogonal m Y hBinding f z ((hMem z).mp hw)

theorem coulombGroundProjectionLiftOfBinding_transport (f : FermionHilbertL2 n) :
    coulombGroundProjectionLiftOfBinding m Y' hBinding' (U f) =
      G (coulombGroundProjectionLiftOfBinding m Y hBinding f) := by
  apply formEmbedding_injective n
  rw [formEmbedding_coulombGroundProjectionLiftOfBinding, hEmbed,
    formEmbedding_coulombGroundProjectionLiftOfBinding,
    coulombGroundProjectionOfBinding_transport m Y Y' G U hEmbed hForm hGround hBinding hBinding']

set_option maxHeartbeats 1000000 in
/-- A fixed lower bound for the ground projection defect transports with the
same constant. -/
theorem coulombGroundProjectionGapOfBinding_transport {g : ℝ}
    (hGap : ∀ v : sobolevGraphClosure n,
      g * (‖formEmbedding n v‖ ^ 2 -
        ‖coulombGroundProjectionOfBinding m Y hBinding (formEmbedding n v)‖ ^ 2) ≤
        closedFragmentEnergyForm m Y n v - fragmentGroundEnergy m Y n * closedMass v)
    (u : sobolevGraphClosure n) :
    g * (‖formEmbedding n u‖ ^ 2 -
      ‖coulombGroundProjectionOfBinding m Y' hBinding' (formEmbedding n u)‖ ^ 2) ≤
      closedFragmentEnergyForm m Y' n u - fragmentGroundEnergy m Y' n * closedMass u := by
  obtain ⟨v, rfl⟩ := G.surjective u
  have hMass : closedMass (G v) = closedMass v := by
    rw [closedMass_eq_norm_sq_formEmbedding, closedMass_eq_norm_sq_formEmbedding, hEmbed, U.norm_map]
  have hProj := coulombGroundProjectionOfBinding_transport m Y Y' G U hEmbed hForm hGround hBinding hBinding'
    (formEmbedding n v)
  rw [hMass, hEmbed, hProj, U.norm_map, U.norm_map, hForm, hGround]
  exact hGap v

end Transport

theorem fragmentBinding_of_groundEnergy_eq (m : Molecule) (Y Y' : Configuration m)
    (hEnergy : ∀ k, fragmentGroundEnergy m Y' k = fragmentGroundEnergy m Y k)
    (hBinding : 0 < n → fragmentGroundEnergy m Y n < fragmentGroundEnergy m Y (n - 1)) :
    0 < n → fragmentGroundEnergy m Y' n < fragmentGroundEnergy m Y' (n - 1) := by
  simpa only [hEnergy] using hBinding

/-- Translation of graph-domain states, bundled with its inverse. -/
def translateClosedFormEquiv (n : ℕ) (d : Spatial) :
    sobolevGraphClosure n ≃ₗᵢ[ℂ] sobolevGraphClosure n :=
  LinearIsometryEquiv.ofSurjective (translateClosedForm n d)
    (fun u => ⟨translateClosedForm n (-d) u, by
      simpa only [neg_neg] using translateClosedForm_neg_translate n (-d) u⟩)

/-- Translation of physical states, bundled with its inverse. -/
def translateFermionL2Equiv (n : ℕ) (d : Spatial) :
    FermionHilbertL2 n ≃ₗᵢ[ℂ] FermionHilbertL2 n :=
  LinearIsometryEquiv.ofSurjective (translateFermionL2 n d)
    (fun f => ⟨translateFermionL2 n (-d) f, by
      simpa only [neg_neg] using translateFermionL2_neg_translate n (-d) f⟩)

theorem fragmentBinding_translate (m : Molecule) (Y : Configuration m) (d : Spatial)
    (hBinding : 0 < n → fragmentGroundEnergy m Y n < fragmentGroundEnergy m Y (n - 1)) :
    0 < n → fragmentGroundEnergy m (translate m d Y) n <
      fragmentGroundEnergy m (translate m d Y) (n - 1) :=
  fragmentBinding_of_groundEnergy_eq m Y _ (fragmentGroundEnergy_translate m Y d) hBinding

theorem coulombGroundProjectionOfBinding_translate (m : Molecule) (Y : Configuration m) (d : Spatial)
    (hBinding : 0 < n → fragmentGroundEnergy m Y n < fragmentGroundEnergy m Y (n - 1))
    (f : FermionHilbertL2 n) :
    coulombGroundProjectionOfBinding m (translate m d Y) (fragmentBinding_translate m Y d hBinding)
        (translateFermionL2 n d f) =
      translateFermionL2 n d (coulombGroundProjectionOfBinding m Y hBinding f) :=
  coulombGroundProjectionOfBinding_transport m Y _ (translateClosedFormEquiv n d)
    (translateFermionL2Equiv n d) (formEmbedding_translateClosedForm n d)
    (closedFragmentEnergyForm_translate m Y d) (fragmentGroundEnergy_translate m Y d n)
    hBinding (fragmentBinding_translate m Y d hBinding) f

/-- One positive projection gap works for all translations of a strictly
bound fragment, including bound anionic occupations. -/
theorem exists_coulombGroundProjectionGapOfBinding_translation_uniform (m : Molecule) (Y : Configuration m)
    (hBinding : 0 < n → fragmentGroundEnergy m Y n < fragmentGroundEnergy m Y (n - 1)) :
    ∃ g > 0, ∀ (d : Spatial) (u : sobolevGraphClosure n),
      g * (‖formEmbedding n u‖ ^ 2 -
        ‖coulombGroundProjectionOfBinding m (translate m d Y) (fragmentBinding_translate m Y d hBinding)
          (formEmbedding n u)‖ ^ 2) ≤
        closedFragmentEnergyForm m (translate m d Y) n u -
          fragmentGroundEnergy m (translate m d Y) n * closedMass u := by
  obtain ⟨g, hg, hGap⟩ := coulombHamiltonian_groundProjectionGap_of_binding m Y hBinding
  refine ⟨g, hg, fun d u => ?_⟩
  exact coulombGroundProjectionGapOfBinding_transport m Y _ (translateClosedFormEquiv n d)
    (translateFermionL2Equiv n d) (formEmbedding_translateClosedForm n d)
    (closedFragmentEnergyForm_translate m Y d) (fragmentGroundEnergy_translate m Y d n)
    hBinding (fragmentBinding_translate m Y d hBinding) hGap u

end Isomerization
