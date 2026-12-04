import Isomerization.LocalizedInversePairing

open scoped InnerProductSpace

noncomputable section

namespace Isomerization

/-- The cutoff inverse takes values in the high space. A projected
left source and the unprojected physical source give the same pairing. -/
theorem inner_cutoffSource_sub_lowProjection_eq
    {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : D →L[ℂ] H) (P : H →L[ℂ] H)
    (hP : ∀ a b, inner ℂ (P a) b = inner ℂ a (P b))
    (x : H) (v : localizedHighDomain J P) :
    inner ℂ (x - P x) (J v.val) = inner ℂ x (J v.val) := by
  have hv : P (J v.val) = 0 := v.property
  rw [inner_sub_left, hP, hv, inner_zero_right, sub_zero]

end Isomerization
