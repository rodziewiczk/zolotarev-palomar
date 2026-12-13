module

public import Proof.SchulzSlope

@[expose] public section

/-! On the positive side two simple bounds on the new skewness
control the likelihood distance for both small and large shifts. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}
open ProbabilityTheory Filter
open scoped Topology

lemma square_upper (hr : 0 ≤ j.r) (hp : p ∈ Ico j.s 1) :
    j.t p^2 ≤ (1+j.r)*j.Y p^2 := by
  apply j.t2_le (f := fun y => (1+j.r)*y^2) hp (by ring) (by fun_prop)
  intro q hq
  have hi := Ioo_subset_Ico_self hq
  have hs := j.slope_upper hi (u := j.r) (by
    linarith only [mul_le_mul_of_nonneg_right (j.skew_le hi) (j.Ynn hi),
      mul_le_mul_of_nonneg_left (j.C_half hi).le hr])
  refine ⟨_,((hasDerivAt_id' (j.Y q)).pow 2).const_mul (1+j.r),?_⟩
  norm_num
  linarith only [mul_le_mul_of_nonneg_left hs (j.Ynn hi)]

lemma cubic_upper (hr : 0 ≤ j.r) (hp : p ∈ Ico j.s 1) :
    j.t p^2 ≤ j.Y p^2+j.r*j.Y p^3/3 := by
  apply j.t2_le (f := fun y => y^2+j.r*y^3/3) hp (by ring) (by fun_prop)
  intro q hq
  have hi := Ioo_subset_Ico_self hq
  have hs := j.slope_upper hi (u := j.r*j.Y q/2) (by
    linarith only [mul_le_mul_of_nonneg_right (j.skew_le hi) (j.Ynn hi),
      mul_le_mul_of_nonneg_left (j.C_ge hi) (mul_nonneg hr (j.Ynn hi))])
  have he := hasDerivAt_id' (j.Y q)
  refine ⟨_,(he.pow 2).add (((he.pow 3).const_mul j.r).div_const 3),?_⟩
  norm_num
  linarith only [mul_le_mul_of_nonneg_left hs (j.Ynn hi)]

lemma shift_upper (hr : 0 ≤ j.r) (hp : p ∈ Ico j.s 1) :
    j.t p-j.Y p ≤ j.r*j.Y p^2/6 := by
  rw [sub_le_iff_le_add]
  have hy := j.Ynn hp
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [j.cubic_upper hr hp,sq_nonneg (j.r*j.Y p^2)]

end Jump
end Zolotarev.Schulz
