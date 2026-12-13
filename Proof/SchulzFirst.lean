module

public import Proof.SchulzParabolicTail

@[expose] public section

/-! A rational majorant at the jump at zero for n at least two. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

lemma square_majorant {t : ℝ} (ht : 0 ≤ t) :
    t ≤ (1/3+t*tail t)*(1+t^2/2)^2 := by
  have hn := mul_nonneg ht (tail_nn t)
  rcases le_total t 2 with h|h
  · let H := 3*(2*t^2-3*t+4)/4
    have hh : t*H ≤ (1+t^2/2)^2 := by
      unfold H
      linarith only [sq_nonneg ((t-1)*(t-2))]
    have he : 1 ≤ (1/3+t*((1-t/2)^2/2))*H := by
      have hu : 0 ≤ 2*(t-1)^2-3*(t-1)+3 := by linarith only [sq_nonneg (4*(t-1)-3)]
      unfold H
      linarith only [sq_nonneg t,mul_nonneg (mul_nonneg ht (sq_nonneg (t-1))) hu]
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (add_le_add (le_refl (1/3:ℝ)) (mul_le_mul_of_nonneg_left (tail_parabola ⟨ht,h⟩) ht))
      (sq_nonneg (1+t^2/2)))
    linarith only [mul_le_mul_of_nonneg_right he ht,
      mul_le_mul_of_nonneg_left hh (show 0 ≤ 1/3+t*((1-t/2)^2/2) by positivity)]
  have he : 3 ≤ 1+t^2/2 := by nlinarith only [h]
  have hh : t ≤ 1+t^2/2 := by linarith only [sq_nonneg (t-1)]
  linarith only [mul_le_mul he hh ht (by positivity),mul_nonneg hn (sq_nonneg (1+t^2/2))]

lemma binomial_lower {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    1+n*x+n*(n-1 : ℝ)/2*x^2 ≤ (1+x)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    push_cast
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+x by positivity))
    have hh : 0 ≤ (n:ℝ)*(n-1 : ℝ) := by
      cases n with
      | zero => norm_num
      | succ k => push_cast;ring_nf;positivity
    linarith only [mul_nonneg hh (pow_nonneg hx 3)]

lemma zero_power {p t : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) {n : ℕ} (hn : 2 ≤ n)
    (ht : t^2 = n*(p/(1-p))) :
    (1-p)^n*(1+t^2/2)^2 ≤ 1 := by
  have hq := sub_pos.mpr hp.2
  have hx := div_pos hp.1 hq
  have hm : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hh : (1+t^2/2)^2 ≤ (1+p/(1-p))^n := by
    rw [ht]
    apply le_trans _ (binomial_lower hx.le n)
    linarith only [mul_le_mul_of_nonneg_right hm
      (show 0 ≤ (n:ℝ)*(p/(1-p))^2 by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left hh (pow_pos hq n).le)
  rw [← mul_pow,show (1-p)*(1+p/(1-p)) = 1 by field_simp;ring,one_pow]

lemma first_tail {p t : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) {n : ℕ} (hn : 2 ≤ n)
    (ht : t^2 = n*(p/(1-p))) (hnn : 0 ≤ t) :
    t*((1-p)^n-tail t) ≤ 1/3 := by
  have he := mul_le_mul_of_nonneg_right (square_majorant hnn) (pow_pos (sub_pos.mpr hp.2) n).le
  have hg := mul_le_mul_of_nonneg_left (zero_power hp hn ht)
    (show 0 ≤ 1/3+t*tail t by have := tail_nn t;positivity)
  linarith only [he,hg]

end Zolotarev.Schulz
