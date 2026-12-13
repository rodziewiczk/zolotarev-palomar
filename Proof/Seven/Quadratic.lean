module

public import Proof.Seven.Check
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
Each integer test gives a strict upper bound for a parabola on the line
or on a specified closed ray. All signs are proved before taking averages.
-/
namespace Zolotarev.Seven

theorem every_iff (f : ℕ → Bool) (n : ℕ) :
    every f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hl,hr⟩ i hi
      by_cases h : i = n
      · exact h ▸ hl
      · exact hr i (by omega)
    · exact fun h => ⟨h _ (by omega), fun i hi => h i (by omega)⟩

noncomputable section

def parab (k x y h : ℝ) : ℝ := x + y*h - k*h^2

theorem neg_real {k x y : ℤ} (hk : 0 < k) (hc : neg k x y = true) (h : ℝ) :
    parab k x y h < 0 := by
  have ha : 0 < (k : ℝ) := by exact_mod_cast hk
  have hb : 4*(k : ℝ)*x + (y:ℝ)*y < 0 := by
    exact_mod_cast (of_decide_eq_true hc : 4*k*x + y*y < 0)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*(k:ℝ) by positivity)
  rw [mul_zero]
  unfold parab
  nlinarith only [hb, sq_nonneg (2*(k:ℝ)*h-y)]

theorem ray_real {k x y s z : ℤ} (hk : 0 < k) (hc : ray k x y s z = true)
    (hs : s = -1 ∨ s = 1) {h : ℝ} (hh : 0 ≤ (s:ℝ)*(3000*h-z)) :
    parab k x y h < 0 := by
  simp only [ray, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ha | ⟨ha,hb⟩
  · exact neg_real hk ha _
  have hx : (s:ℝ)*(3000*(y:ℝ)-2*k*z) ≤ 0 := by exact_mod_cast ha
  have hz : 9000000*(x:ℝ)+3000*y*z-(k:ℝ)*z*z < 0 := by exact_mod_cast hb
  have hm := mul_nonpos_of_nonpos_of_nonneg hx hh
  have ht : (3000*(y:ℝ)-2*k*z)*(3000*h-z) ≤ 0 := by
    rcases hs with rfl | rfl <;> norm_num at hm <;> linarith
  have he := mul_nonneg (show 0 ≤ (k:ℝ) by exact_mod_cast hk.le)
    (sq_nonneg (3000*h-(z:ℝ)))
  unfold parab
  linarith

end
end Zolotarev.Seven
