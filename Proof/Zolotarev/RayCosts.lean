module

public import Proof.Zolotarev.Settlement

@[expose] public section

/-!
Pointwise comparison of the cubic moment budget with the two
replacement costs. The overshoot cost is assigned to the upper ray.
-/

noncomputable section
namespace Zolotarev.Cut.Rates

open Set

variable {s : Rates} {p y K u : ℝ}

def budget (s : Rates) (p u : ℝ) := s.A*(3*p-s.B+u)*u^2

def cost₀ (s : Rates) (u : ℝ) := s.X₀*|u|^3+s.d₀*u^2

def cost₁ (s : Rates) (u : ℝ) := s.Z₁*(max u 0)^3+s.X₁*(max (-u) 0)^3+s.d₁*u^2

lemma lower_ray (hA : 0 ≤ s.A) (hX : s.X₀ ∈ Icc 0 s.A)
    (hy : y ≤ p) (hu : u ≤ p-y) :
    s.cost₀ u+s.q₀ p y*u^2 ≤ s.budget p (-u) := by
  have he : s.A*u+s.X₀*|u| ≤ (s.A+s.X₀)*(p-y) := by
    rcases le_total 0 u with hh|hh
    · rw [abs_of_nonneg hh,← add_mul]
      exact mul_le_mul_of_nonneg_left hu (add_nonneg hA hX.1)
    · rw [abs_of_nonpos hh]
      exact le_trans (by nlinarith [hX.2])
        (mul_nonneg (add_nonneg hA hX.1) (sub_nonneg.mpr hy))
  unfold cost₀ q₀ budget
  rw [pow_succ  _ 2,sq_abs]
  linear_combination mul_le_mul_of_nonneg_right he (sq_nonneg u)

lemma upper_ray (h : s.Shape) (hX : s.X₁ ∈ Icc 0 s.A)
    (hy : y < s.l) (hu : p-y-1 ≤ u) (hK : (1-p)*K ≤ s.J) :
    s.cost₁ u+(1-p)*K*staircase (clipped (s.l-y)) u+s.q₁ p y*u^2 ≤
      s.budget (1-p) u := by
  have hx : 0 < clipped (s.l-y) := lt_min (sub_pos.mpr hy) (by norm_num)
  rcases le_total u 0 with he|he
  · have hh : staircase (clipped (s.l-y)) u = 0 := by
      rw [staircase_small hx (by linarith),max_eq_right (by linarith)]
    have hi := mul_le_mul_of_nonneg_left hu (add_nonneg (hX.1.trans hX.2) hX.1)
    have hj : s.q₁ p y ≤ s.qm p y := min_le_left _ _
    unfold cost₁ budget
    rw [hh,max_eq_right he,max_eq_left (neg_nonneg.mpr he)]
    unfold qm at hj
    linear_combination mul_le_mul_of_nonneg_right hi (sq_nonneg u)
      + mul_le_mul_of_nonneg_right hj (sq_nonneg u)
  · have hh := stair_price_mul hx he h.bound.1 (lt_of_lt_of_le (by norm_num) h.price)
    have hi := mul_le_mul_of_nonneg_right hK (staircase_nonneg hx u)
    have hj : s.q₁ p y ≤ s.qp p y := min_le_right _ _
    unfold cost₁ budget
    rw [max_eq_left he,max_eq_right (neg_nonpos.mpr he)]
    unfold qp at hj
    linear_combination hh + hi + mul_le_mul_of_nonneg_right hj (sq_nonneg u)

end Zolotarev.Cut.Rates
