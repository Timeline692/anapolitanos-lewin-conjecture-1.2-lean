import Isomerization.CoulombGroundSpanNuclearReindex
import Isomerization.ClosePairCompactShapes

set_option warningAsError true
noncomputable section
namespace Isomerization

variable {ι : Type*} [DecidableEq ι] {n : ℕ}

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2800000 in
/-- The physical ground coefficients of an original fragment computed within
an old pair lie in exactly the transported ground span of the same fragment
in a newly induced pair. The active fragment can have either pair label. -/
theorem span_closePair_actualGround_eq_translated_newPair
    (m : Molecule) (ν : Fin m.nuclei → ι) (a b p q : ι)
    (Y : Configuration m) (c : ι → Spatial)
    (Q : ∀ l, Configuration (nuclearFragment m ν l))
    (hShape : ∀ l, nuclearFragmentConfiguration m Y ν l =
      translate (nuclearFragment m ν l) (c l) (Q l)) (s t : Bool)
    (hst : closePairFragmentLabel a b s = closePairFragmentLabel p q t)
    (ro : ∀ i : Bool, Fin (nuclearFragment (nuclearSubset m ν {a, b})
      (nuclearSubsetInsertLabel m ν a {b}) i).nuclei ≃
      Fin (nuclearFragment m ν (closePairFragmentLabel a b i)).nuclei)
    (ho : ∀ i j, nuclearFragmentEmbedding m ν (closePairFragmentLabel a b i) (ro i j) =
      nuclearSubsetInsertEmbedding m ν a {b} i j)
    (rn : ∀ i : Bool, Fin (nuclearFragment (nuclearSubset m ν {p, q})
      (nuclearSubsetInsertLabel m ν p {q}) i).nuclei ≃
      Fin (nuclearFragment m ν (closePairFragmentLabel p q i)).nuclei)
    (hn : ∀ i j, nuclearFragmentEmbedding m ν (closePairFragmentLabel p q i) (rn i j) =
      nuclearSubsetInsertEmbedding m ν p {q} i j) :
    let Mo := nuclearSubset m ν {a, b}
    let so := nuclearSubsetInsertLabel m ν a {b}
    let fo := nuclearFragment Mo so s
    let Yo := nuclearFragmentConfiguration Mo (nuclearSubsetConfiguration m Y ν {a, b}) so s
    let fn := nuclearFragment (nuclearSubset m ν {p, q}) (nuclearSubsetInsertLabel m ν p {q}) t
    let Zn := closePairShapeRestriction m ν p q rn Q t
    ∀ (hbOld : FragmentBindingCondition fo Yo n) (hbNew : FragmentBindingCondition fn Zn n),
      Submodule.span ℂ (Set.range (fun i => (coulombGroundBasisVectorOfBinding fo Yo hbOld i).val)) =
        Submodule.span ℂ (Set.range (fun i => (translateFermionL2 n (c (closePairFragmentLabel p q t))
          (formEmbedding n (coulombGroundBasisFormOfBinding fn Zn hbNew i))).val)) := by
  intro Mo so fo Yo fn Zn hbOld hbNew
  let f := nuclearSubsetInsertEmbedding m ν p {q} t
  let g := nuclearSubsetInsertEmbedding m ν a {b} s
  have hRngN : Set.range f = Set.range (nuclearFragmentEmbedding m ν (closePairFragmentLabel p q t)) := by
    rw [show f = nuclearFragmentEmbedding m ν (closePairFragmentLabel p q t) ∘ rn t from
      funext fun i => (hn t i).symm, Set.range_comp, (rn t).surjective.range_eq, Set.image_univ]
  have hRngO : Set.range g = Set.range (nuclearFragmentEmbedding m ν (closePairFragmentLabel a b s)) := by
    rw [show g = nuclearFragmentEmbedding m ν (closePairFragmentLabel a b s) ∘ ro s from
      funext fun i => (ho s i).symm, Set.range_comp, (ro s).surjective.range_eq, Set.image_univ]
  have hf : Function.Injective f :=
    (nuclearSubsetEmbedding m ν {p, q}).injective.comp
      (nuclearFragmentEmbedding (nuclearSubset m ν {p, q}) (nuclearSubsetInsertLabel m ν p {q}) t).injective
  have hg : Function.Injective g :=
    (nuclearSubsetEmbedding m ν {a, b}).injective.comp
      (nuclearFragmentEmbedding Mo so s).injective
  obtain ⟨e, he⟩ := exists_nuclearReindex_of_range_eq f g hf hg
    (by rw [hRngN, hRngO, hst])
  apply span_ambientCoulombGroundBasis_eq_translated_reindex fn fo Zn Yo _ e _ _ hbNew hbOld
  · intro i
    exact congrArg m.charge (he i)
  · intro i
    have hpos := congrArg (fun Z : Configuration (nuclearFragment m ν (closePairFragmentLabel p q t)) =>
      Z.val (rn t i)) (hShape (closePairFragmentLabel p q t))
    change Y.val (g (e i)) = (Q (closePairFragmentLabel p q t)).val (rn t i) +
      c (closePairFragmentLabel p q t)
    rw [he i]
    dsimp only [f]
    rw [← hn t i]
    exact hpos

/-- The full-molecule spectator ground basis in a fixed layout spans exactly
the corresponding transported ground span of the induced pair. -/
theorem span_original_actualGround_eq_translated_closePair
    (m : Molecule) (ν : Fin m.nuclei → ι) (p q : ι)
    (Y : Configuration m) (c : ι → Spatial)
    (Q : ∀ l, Configuration (nuclearFragment m ν l))
    (hShape : ∀ l, nuclearFragmentConfiguration m Y ν l =
      translate (nuclearFragment m ν l) (c l) (Q l)) (t : Bool)
    (e : ∀ i : Bool, Fin (nuclearFragment (nuclearSubset m ν {p, q})
      (nuclearSubsetInsertLabel m ν p {q}) i).nuclei ≃
      Fin (nuclearFragment m ν (closePairFragmentLabel p q i)).nuclei)
    (he : ∀ i j, nuclearFragmentEmbedding m ν (closePairFragmentLabel p q i) (e i j) =
      nuclearSubsetInsertEmbedding m ν p {q} i j) :
    let l := closePairFragmentLabel p q t
    let fo := nuclearFragment m ν l
    let Yo := nuclearFragmentConfiguration m Y ν l
    let fn := nuclearFragment (nuclearSubset m ν {p, q}) (nuclearSubsetInsertLabel m ν p {q}) t
    let Zn := closePairShapeRestriction m ν p q e Q t
    ∀ (hbOld : FragmentBindingCondition fo Yo n) (hbNew : FragmentBindingCondition fn Zn n),
      Submodule.span ℂ (Set.range (fun i => (coulombGroundBasisVectorOfBinding fo Yo hbOld i).val)) =
        Submodule.span ℂ (Set.range (fun i => (translateFermionL2 n (c l)
          (formEmbedding n (coulombGroundBasisFormOfBinding fn Zn hbNew i))).val)) := by
  intro l fo Yo fn Zn hbOld hbNew
  apply span_ambientCoulombGroundBasis_eq_translated_reindex fn fo Zn Yo (c l) (e t) _ _ hbNew hbOld
  · exact fun i => congrArg m.charge (he t i)
  · intro i
    exact congrArg (fun Z : Configuration fo => Z.val (e t i)) (hShape l)

end Isomerization
