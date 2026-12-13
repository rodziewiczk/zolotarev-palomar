module

public import Proof.Zolotarev.Staircase

@[expose] public section

/-!
Quadratic loss on the first step of the staircase and the resulting
price. The final bound is useful uniformly on 0 < x ≤ 1/4, while its
derivation only needs x > 0.
-/

noncomputable section
namespace Zolotarev.Cut

variable {B J x u : ℝ}

def stairPrice (B J x : ℝ) := 2*B*x-4*B^2*x^3/J-J/(4*x)

theorem stairPrice_eq (hx : 0 < x) (hJ : 0 < J) (B : ℝ) :
    stairPrice B J x = -J/(4*x)*(1-4*B*x^2/J)^2 := by
  unfold stairPrice
  field_simp
  ring

lemma staircase_ratio (hx : 0 < x) (hu : 0 < u) :
    staircase x u/u^2 ≤ 1/(4*x)-(max (2*x-u) 0)^2/(16*x^3) := by
  rcases le_or_gt (2*x) u with hl|hl
  · rw [max_eq_right (sub_nonpos.mpr hl),zero_pow (by decide : 2 ≠ 0),zero_div,sub_zero]
    rw [div_le_iff₀ (by positivity),one_div,inv_mul_eq_div]
    exact staircase_sq hx u
  rw [staircase_small hx hl.le,max_eq_left (sub_nonneg.mpr hl.le)]
  rcases le_or_gt u x with hg|hg
  · rw [max_eq_right (sub_nonpos.mpr hg),zero_div]
    field_simp
    nlinarith
  · rw [max_eq_left (sub_nonneg.mpr hg.le)]
    have he : (u-x)/u^2 = 1/(4*x)-(2*x-u)^2/(4*x*u^2) := by
      field_simp
      ring
    rw [he]
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hl.le 2) hx.le])

theorem stair_price (hx : 0 < x) (hu : 0 < u) (hB : 0 ≤ B) (hJ : 0 < J) :
    stairPrice B J x ≤ B*u-J*(staircase x u/u^2) := by
  let z := max (2*x-u) 0
  have he : stairPrice B J x ≤ B*(2*x-z)-J*(1/(4*x)-z^2/(16*x^3)) := by
    unfold stairPrice
    field_simp
    nlinarith [sq_nonneg (J*z-8*B*x^3)]
  refine he.trans (sub_le_sub ?_ (mul_le_mul_of_nonneg_left (staircase_ratio hx hu) hJ.le))
  exact mul_le_mul_of_nonneg_left (by unfold z; linarith [le_max_left (2*x-u) 0]) hB

theorem stair_price_mul (hx : 0 < x) (hu : 0 ≤ u) (hB : 0 ≤ B) (hJ : 0 < J) :
    stairPrice B J x * u^2 ≤ B*u^3-J*staircase x u := by
  rcases hu.eq_or_lt with rfl|hu
  · simp [staircase_small hx (by positivity : 0 ≤ 2*x),max_eq_right (neg_nonpos.mpr hx.le)]
  have he := mul_le_mul_of_nonneg_right (stair_price hx hu hB hJ) (sq_nonneg u)
  rw [sub_mul,mul_assoc J,div_mul_cancel₀ _ (by positivity)] at he
  linarith

end Zolotarev.Cut
