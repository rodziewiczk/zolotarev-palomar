module

public import Proof.TwoCap

@[expose] public section

noncomputable section
namespace Zolotarev.Two
open MeasureTheory Set Real BerryEsseen Bridge Cut

def slope (t k : ℝ) := a t - k*t*(3+t^2)
def curve (t k : ℝ) := k*(3+t^4)/2-a t*t/2

variable {t k y b : ℝ}

lemma cap_balance (t k y : ℝ) :
    cap t k y = testPoly t k y - max (testPoly t k y-1) 0 := by
  unfold cap
  rcases le_total 1 (testPoly t k y) with hh|hh
  · rw [min_eq_left hh,max_eq_left (sub_nonneg.mpr hh)]
    ring
  rw [min_eq_right hh,max_eq_right (sub_nonpos.mpr hh),sub_zero]

lemma Params.positive (h : Params t k) (y : ℝ) :
    loss t k y ≤ k*|y-t|^3+2*(1-a t)*cap t k y-k*(1-t^4)-
      slope t k*(y-t)-curve t k*(y^2-1) := by
  have hc : (y-t)^3 ≤ |y-t|^3 := by
    rw [← abs_pow]
    exact le_abs_self _
  rw [cap_balance,loss]
  unfold slope curve testPoly d cterm emin a
  linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ k by linarith [h.k_lower])]

lemma Params.negative (h : Params t k) (hy : 0 ≤ y) :
    loss t k y ≤ k*|-y-t|^3+2*(0-a t)*cap t k y-k*(1-t^4)-
      slope t k*(-y-t)-curve t k*(y^2-1) := by
  have hk : 0 ≤ k := by linarith [h.k_lower]
  have ht := h.range.1
  have hh := le_max_right (testPoly t k y - 1) 0
  rw [abs_of_nonpos (by linarith : -y-t ≤ 0),cap_balance,loss]
  unfold slope curve testPoly d cterm emin a at *
  linarith only [hh,mul_nonneg (mul_nonneg hk (pow_nonneg ht 3)) (sq_nonneg (y-1))]

def Y (b x : ℝ) := |x+b|/R b
def radialTest (b r : ℝ) := cap (u b) (K b) (r/R b)

lemma contact (hb : b ∈ Icc (0:ℝ) 0.28) (x v : ℝ) :
    2*v*(radial b (radialTest b) x-atom b*(1+Y b x^2)/2)-v^2*weight (Y b x) ≤
      K b*|x/R b|^3+2*(sign b x-atom b)*radial b (radialTest b) x-K b*(1-u b^4)-
      slope (u b) (K b)*(x/R b)-curve (u b) (K b)*(Y b x^2-1) := by
  have h := Params.of_b hb
  have hy : 0 ≤ Y b x := div_nonneg (abs_nonneg _) (rpos b).le
  apply le_trans (h.linear hy v)
  unfold sign
  split
  next hh =>
    have he : x/R b = Y b x-u b := by rw [Y,u,abs_of_pos hh];ring
    rw [he]
    exact h.positive (Y b x)
  next hh =>
    have he : x/R b = -Y b x-u b := by rw [Y,u,abs_of_nonpos (not_lt.mp hh)];ring
    rw [he]
    exact h.negative hy

lemma cost_eq (b : ℝ) : K b*(1-u b^4) = cost*third b := by
  have hh : R b^4*(1-u b^4) = 2*R b^2-1 := by
    linarith only [congrArg (fun z : ℝ => z*(R b^2*(1+u b^2))) (unit b),unit b]
  have hr := rpos b
  rw [K,third]
  field_simp
  linarith only [congrArg (fun z : ℝ => cost*z) hh]

lemma cubic_eq (b x : ℝ) : K b*|x/R b|^3 = cost*|x|^3 := by
  have hr := rpos b
  rw [K,abs_div,abs_of_pos hr,div_pow]
  field_simp

end Zolotarev.Two
