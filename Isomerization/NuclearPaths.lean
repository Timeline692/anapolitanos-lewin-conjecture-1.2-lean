import Isomerization.Collisions
import Isomerization.Translation
import Mathlib.Analysis.Convex.PathConnected

open MeasureTheory Set
open scoped unitInterval

noncomputable section

namespace Isomerization

private theorem ae_notMem_directionLine (u : Spatial) :
    ∀ᵐ v : Spatial, v ∉ Submodule.span ℝ {u} := by
  have hproper : Submodule.span ℝ {u} ≠ ⊤ := by
    intro ht
    have hthree : Module.finrank ℝ (Submodule.span ℝ {u}) = 3 := by
      rw [ht, finrank_top, finrank_euclideanSpace_fin]
    by_cases hu : u = 0
    · rw [Submodule.span_singleton_eq_bot.mpr hu, finrank_bot] at hthree
      omega
    · rw [finrank_span_singleton hu] at hthree
      omega
  simpa only [ae_iff, not_not] using
    Measure.addHaar_submodule (volume : Measure Spatial) (Submodule.span ℝ {u}) hproper

private theorem exists_transverseDirection {n : ℕ} (a b : Positions n) :
    ∃ d : Spatial, d ≠ 0 ∧ ∀ i j,
      d ∉ Submodule.span ℝ {a i - a j} ∧ d ∉ Submodule.span ℝ {b i - b j} := by
  have hab : ∀ i j : Fin n, ∀ᵐ d : Spatial,
      d ∉ Submodule.span ℝ {a i - a j} ∧ d ∉ Submodule.span ℝ {b i - b j} :=
    fun i j => (ae_notMem_directionLine (a i - a j)).and (ae_notMem_directionLine (b i - b j))
  have hgood : ∀ᵐ d : Spatial, d ≠ 0 ∧ ∀ i j,
      d ∉ Submodule.span ℝ {a i - a j} ∧ d ∉ Submodule.span ℝ {b i - b j} := by
    filter_upwards [ae_notMem_directionLine (0 : Spatial),
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (hab i))] with d hd h
    exact ⟨fun he => hd (by rw [he]; exact Submodule.zero_mem _), h⟩
  exact hgood.exists

private def segmentToTransverseLine {m : Molecule} (a : Configuration m) (d : Spatial)
    (hd : d ≠ 0) (hperp : ∀ i j, d ∉ Submodule.span ℝ {a.val i - a.val j}) :
    Path a ⟨fun i => (i.val : ℝ) • d, by
      intro i j hij
      exact Fin.ext (Nat.cast_injective (R := ℝ) (smul_left_injective ℝ hd hij))⟩ := by
  let mid : Positions m.nuclei := fun i => (i.val : ℝ) • d
  let p := Path.segment a.val mid
  have hp (t : I) : Function.Injective (p t) := by
    intro i j hij
    by_contra hne
    have ht : (t : ℝ) ≠ 0 := by
      intro ht
      have ht' : t = 0 := Subtype.ext ht
      subst t
      exact hne (a.property (by simpa [p] using hij))
    have hcast : (i.val : ℝ) - j.val ≠ 0 :=
      sub_ne_zero.mpr (fun he => hne (Fin.ext (Nat.cast_injective (R := ℝ) he)))
    change AffineMap.lineMap a.val mid (t : ℝ) i =
      AffineMap.lineMap a.val mid (t : ℝ) j at hij
    rw [AffineMap.lineMap_apply_module] at hij
    have h := sub_eq_zero.mpr hij
    simp only [Pi.add_apply, Pi.smul_apply, mid] at h
    rw [add_sub_add_comm, ← smul_sub, ← smul_sub, ← sub_smul, smul_smul] at h
    let S := Submodule.span ℝ {a.val i - a.val j}
    have hm : ((t : ℝ) * ((i.val : ℝ) - j.val)) • d ∈ S := by
      rw [eq_neg_of_add_eq_zero_right h]
      exact S.neg_mem (S.smul_mem _ (Submodule.subset_span (by simp)))
    exact hperp i j ((S.smul_mem_iff (mul_ne_zero ht hcast)).mp hm)
  exact ⟨⟨fun t => ⟨p t, hp t⟩, p.continuous.subtype_mk _⟩,
    Subtype.ext p.source, Subtype.ext p.target⟩

theorem configuration_joined {m : Molecule} (a b : Configuration m) : Joined a b := by
  obtain ⟨d, hd, hab⟩ := exists_transverseDirection a.val b.val
  exact ⟨(segmentToTransverseLine a d hd (fun i j => (hab i j).1)).trans
    (segmentToTransverseLine b d hd (fun i j => (hab i j).2)).symm⟩

theorem anchoredConfiguration_joined {m : Molecule} (i : Fin m.nuclei)
    (a b : AnchoredConfiguration m i) : Joined a b := by
  obtain ⟨p⟩ := configuration_joined a.val b.val
  have h (q : AnchoredConfiguration m i) : q = anchorConfiguration i q.val := by
    apply Subtype.ext
    apply Subtype.ext
    funext j
    change q.val.val j = q.val.val j + -q.val.val i
    rw [q.property, neg_zero, add_zero]
  exact ⟨(p.map (continuous_anchorConfiguration i)).cast (h a) (h b)⟩

end Isomerization
