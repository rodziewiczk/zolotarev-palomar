module

public import Proof.SchulzSides

@[expose] public section

/-! On the critical side the nonlinear correction costs at most a
quadratic term in Y, with a signed credit at the centre. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}
open ProbabilityTheory Filter
open scoped Topology

def fee := (1-j.r^2)/768
def credit := (9*j.r-1-j.r^2)/384

lemma delta_small (hr : 0 ≤ j.r) : j.δ ≤ (1-j.r)/768 := by
  rw [δ,f,ite_eq_left hr,z]
  apply max_le
  · linarith only [hr,mul_le_mul_of_nonneg_right j.r_bounds.2.le hr]
  · linarith only [j.r_bounds.2]

lemma delta_cost (hr : 0 ≤ j.r) (hp : p ∈ Ico j.s 1) :
    j.δ*j.t p^2 ≤ j.fee*j.Y p^2 := by
  have he := mul_le_mul_of_nonneg_left (j.square_upper hr hp) j.δnn
  unfold fee
  linarith only [he,mul_le_mul_of_nonneg_right (j.delta_small hr)
    (mul_nonneg (show 0 ≤ 1+j.r by linarith only [hr]) (sq_nonneg (j.Y p)))]

lemma credit_low (hr : 0 ≤ j.r) : j.credit ≤ 2*j.f := by
  rw [credit,f,ite_eq_left hr,z]
  linarith only [hr,mul_le_mul_of_nonneg_right j.r_bounds.2.le hr]

lemma credit_high (hr : 0 ≤ j.r) : (9-j.r)*j.credit ≤ 12*j.f := by
  rw [credit,f,ite_eq_left hr,z]
  linarith only [mul_le_mul_of_nonneg_right j.r_bounds.2.le (sq_nonneg j.r),
    sq_nonneg (10*j.r-7)]

lemma stretch_le (hr : 0 ≤ j.r) : 6*(j.m+4*j.c) ≤ (9-j.r)*j.m := by
  rw [j.ce]
  linarith only [mul_le_mul_of_nonneg_right j.mr
    (show 0 ≤ 3-j.r by linarith only [j.r_bounds.2]),
    mul_le_mul_of_nonneg_right j.r_bounds.2.le hr]

lemma credit_le (hr : 0 ≤ j.r) :
    j.credit/j.m ≤ j.η*(2/(j.m+4*j.c))-j.δ*(2/j.m) := by
  have hm := j.mp
  have hc := j.cp
  rcases le_total j.f 0 with hf|hf
  · rw [δ,η,max_eq_right hf,max_eq_left (neg_nonneg.mpr hf),zero_mul]
    field_simp
    linarith only [j.credit_low hr]
  rw [δ,η,max_eq_left hf,max_eq_right (neg_nonpos.mpr hf),zero_mul,sub_zero]
  rcases le_total j.credit 0 with h|h
  · exact (div_nonpos_of_nonpos_of_nonneg h hm.le).trans (by positivity)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (j.stretch_le hr) h,
    mul_le_mul_of_nonneg_right (j.credit_high hr) hm.le]

def margin (p : ℝ) := j.a p*(1+j.c/j.m)*exp (j.cost p)+j.m*(j.t p-j.Y p)
  -j.c*j.Y p-j.A+j.credit/j.m-j.fee*j.Y p^2

lemma U_of_margin (hr : 0 ≤ j.r) (hp : p ∈ Ico j.s 1) (hm : 0 < j.margin p) :
    j.U p < j.a p := by
  apply j.U_lt hp
  unfold margin at hm
  unfold top
  linarith only [hm,j.credit_le hr,j.delta_cost hr hp]

end Jump
end Zolotarev.Schulz
