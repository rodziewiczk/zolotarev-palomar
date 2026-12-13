module

public import Proof.SchulzNegative

@[expose] public section

/-! The negative side reduces to a single square in the displacement. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}
open ProbabilityTheory Filter
open scoped Topology

lemma neg_top (hr : j.r < 0) (hp : p ∈ Ico j.s 1) :
    j.m*j.top p ≤ j.m*(j.A+j.c*j.t p+j.δ*j.Y p^2)+2*j.δ := by
  have hm := j.mp
  have hc := j.cp
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (j.tnn p)
    (j.t_le_Y hr.le hp) 2) j.δnn
  have he := mul_nonneg j.ηnn (show 0 ≤ 2/(j.m+4*j.c) by positivity)
  have hg : j.m*(j.δ*(2/j.m)) = 2*j.δ := by field_simp
  unfold top
  linarith only [mul_le_mul_of_nonneg_left ht hm.le,mul_nonneg hm.le he,hg]

lemma neg_quad (hr : j.r < 0) (hp : p ∈ Ico j.s 1) :
    0 < (j.half p*j.c-2*j.δ)+j.m*(j.half p-j.A-j.c*j.Y p)+
      (j.m*j.Y p)^2*(j.curvature p+skew p*j.scale p/6)+
      j.m*j.Y p^2*(j.c*j.curvature p-j.δ) := by
  have hm := j.mp.le
  have hy := sq_nonneg (j.Y p)
  linarith only [j.neg_const hr hp,mul_le_mul_of_nonneg_left (j.neg_linear hr hp) hm,
    mul_le_mul_of_nonneg_left (j.neg_primary hr hp) (sq_nonneg (j.m*j.Y p)),
    mul_le_mul_of_nonneg_left (j.neg_secondary hr hp) (mul_nonneg hm hy),
    mul_le_mul_of_nonneg_right j.mf (mul_nonneg hm hy),sq_nonneg (j.m*j.Y p-1/2)]

lemma neg_exp (hr : j.r < 0) (hp : p ∈ Ico j.s 1) :
    j.half p*(j.m+j.c)+(j.m+j.c)*j.m*j.Y p^2*j.curvature p ≤
      j.m*(j.half p*(1+j.c/j.m)*exp (j.cost p)) := by
  have hm := j.mp
  have hc := j.cp
  have hw := j.weight_pos hp
  have hb : 0 < 1-j.r := by linarith only [hr]
  have he := mul_le_mul_of_nonneg_left (j.negative_growth hr.le hp)
    (show 0 ≤ j.half p*(j.m+j.c) by unfold half;positivity)
  convert he using 1
  · unfold curvature half
    field_simp
    ring
  · field_simp

theorem U_negative (hr : j.r < 0) (hp : p ∈ Ico j.s 1) : j.U p < j.a p := by
  apply lt_trans _ (j.half_lt hp)
  apply j.U_lt hp
  apply lt_of_mul_lt_mul_left _ j.mp.le
  linarith only [j.neg_top hr hp,j.neg_quad hr hp,j.neg_exp hr hp,
    mul_le_mul_of_nonneg_left (j.shift_lower hr.le hp) (sq_nonneg j.m)]

end Jump
end Zolotarev.Schulz
