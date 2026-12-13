module

public import Proof.SchulzAngleRate

@[expose] public section

/-! Reserve the leading logarithm before estimating the remainder of
the relative entropy. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge

lemma dh_le (x : ℝ) : d x*h x ≤ 1 := by
  unfold d h
  linarith only [sq_nonneg (x^2)]

lemma arc_series {r x H : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1)
    (hH : h x ≤ H) :
    (H+2*r*x)*d x*h x*arc r x ≤ H^2 := by
  have ha := arc_pos hx hr.2
  have hn := mul_nonneg hr.1 hx.1
  have hl : 0 < H+2*r*x := by linarith only [hn,hH,hp x]
  have he := mul_le_mul_of_nonneg_right (dh_le x) (mul_pos hl ha).le
  have hh : arc r x ≤ H-2*r*x := sub_le_sub_right hH _
  linarith only [he,mul_le_mul_of_nonneg_left hh hl.le,sq_nonneg (r*x)]

namespace Jump
variable (j : Jump) {p x y : ℝ}

lemma logC_deriv (hp : p ∈ Ico j.s 1) :
    HasDerivAt (fun q => log (j.C q))
      (j.X p/(Schulz.h (j.X p)*(p*(1-p)))) p := by
  have hc := j.C_pos hp
  have he := (j.inside hp).1
  have hf := sub_pos.mpr hp.2
  have hd := dp (j.X_mem hp)
  convert (j.C_deriv hp).log hc.ne' using 1
  rw [← j.C_shape hp]
  field_simp
  linarith only [j.Y_shape hp]

lemma logC_angle (hp : p ∈ Ico j.s 1) : 2*j.X p^2 ≤ log (j.C p) := by
  apply sub_nonneg.mp
  apply j.by_rate (f := fun q => log (j.C q)-2*j.X q^2) hp
  · simp [j.C_one,j.X_zero]
  · intro q hq
    have hi : q ∈ Ico j.s 1 := ⟨hq.1,hq.2.trans_lt hp.2⟩
    exact (j.logC_deriv hi).continuousAt.sub (((j.X_deriv hi).pow 2).const_mul 2).continuousAt
  intro q hq
  have hh : q ∈ Ioo j.s 1 := ⟨hq.1,hq.2.trans hp.2⟩
  have hi := Ioo_subset_Ico_self hh
  refine ⟨_,(j.logC_deriv hi).sub (((j.X_deriv hi).pow 2).const_mul 2),sub_nonneg.mpr ?_⟩
  have he := (j.inside hi).1
  have hf := sub_pos.mpr hi.2
  have hx := j.Xp hh
  have ha := Schulz.hp (j.X q)
  norm_num
  field_simp
  linarith only [dh_le (j.X q)]

end Jump
end Zolotarev.Schulz
