module

public import Proof.DriftMove

@[expose] public section

/-! Restoring the variance at the shifted point loses only a quadratic error. -/
noncomputable section
namespace Zolotarev.Beta
open Set Real MeasureTheory Function BerryEsseen
namespace Bias
variable {b : Bias} {x t n : ℝ}

lemma gain (hx : 0 ≤ x) (ht : b.v ≤ b.T x) :
    1+b.a*x-x^2/(8*b.v^2) ≤ √(b.T x)/√b.v := by
  let r := √(b.T x)/√b.v
  have hv := b.vpos
  have hu : 1 ≤ r := (one_le_div (sqrt_pos.mpr hv)).mpr (sqrt_le_sqrt ht)
  have he : r^2 = b.T x / b.v := by
    rw [show r = √(b.T x)/√b.v from rfl,div_pow,sq_sqrt (hv.le.trans ht),sq_sqrt hv.le]
  have hi : (1+b.a*x-r)*(1+b.a*x+r)=x^2/(4*b.v^2) := by
    rw [mul_comm (1+b.a*x-r),← sq_sub_sq,he,a,b.T_eq]
    field_simp
    linear_combination 4*x^2*b.decomp
  have ha : 0 ≤ b.a := div_nonneg b.dnn (by positivity)
  have hh : 2 ≤ 1+b.a*x+r := by linarith only [hu,mul_nonneg ha hx]
  have he' : (1+b.a*x-r)*2 ≤ x^2/(4*b.v^2) := by
    by_cases hz : 0 ≤ 1+b.a*x-r
    · exact (mul_le_mul_of_nonneg_left hh hz).trans_eq hi
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hz) (by norm_num)).trans (by positivity)
  change 1+b.a*x-x^2/(8*b.v^2) ≤ r
  linear_combination he'/2

namespace Near
variable (h : b.Near)
include h

lemma scale (hn : 48 ≤ n) :
    1+0.30*b.a/n-0.20/n^2 ≤ √(b.T (0.30/n))/√b.v := by
  have hn' : 0 < n := by linarith
  obtain ⟨hy,_,ht⟩ := h.move hn (show (0.30:ℝ) ∈ Icc 0 0.30 by constructor <;> norm_num)
  apply le_trans _ (gain hy.1 ht)
  have hv := b.vpos
  have he : (0.30/n)^2/(8*b.v^2) ≤ 0.20/n^2 := by
    field_simp
    nlinarith only [h.variance]
  linear_combination he

lemma K_range : b.K ∈ Icc (0:ℝ) 0.21 := by
  have hp := b.pos
  have hl : 0.1 ≤ 0.045/b.p := (le_div_iff₀ hp).mpr (by linarith only [h.2])
  have hu : 0.045/b.p ≤ 0.113 := (div_le_iff₀ hp).mpr (by linarith only [h.1])
  unfold K
  constructor <;> linarith only [hl,hu,h.L_range.1,h.L_range.2,h.coeff.1,h.coeff.2]

lemma J_bound : b.J ≤ 0.036 := by
  have hd := h.skew
  have ht : 0 < 1-b.d^2 := by linarith only [b.vpos,b.decomp]
  have he : 10800*(1-b.d^2)*b.J = 432-378*b.d+180*b.d^2-10*b.d^3 := by
    rw [J,K,L,loss_eq,A,main,a,show b.v = (1-b.d^2)/4 by linarith only [b.decomp],
      show b.p = (1-b.d)/2 by unfold d; linarith only [b.sum]]
    have hx : 0 < 1-b.d := by linarith only [hd.2]
    field_simp
    ring
  apply le_of_mul_le_mul_left _ (show 0 < 10800*(1-b.d^2) by positivity)
  rw [he]
  nlinarith only [hd.1,mul_nonneg (sub_nonneg.mpr hd.1) (sub_nonneg.mpr hd.2),
    pow_nonneg b.dnn 3]

end Near
end Bias
end Zolotarev.Beta
