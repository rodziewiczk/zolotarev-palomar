module

public import Proof.SpanReduction
public import Proof.LargeAnalytic

@[expose] public section

noncomputable section
namespace Zolotarev.Span
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Bridge Seven.Smoothing Large
open scoped Real

variable {P : ProbabilityMeasure ℝ} {n : ℕ} {u b s : ℝ}

open Central (gauss)

def model (v : ℝ) :=
  12.25*v^2*gauss (5.4*v) + (1/25)*v^2*gauss (3*v) + 1.4*gauss (6*v)

variable {l : ℝ}

lemma power_two (k : ℕ) : (2:ℝ)^k ≤ exp k := by
  have h₀ : 2 ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  simpa only [← exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) h₀ k

lemma mean_le (l : ℝ) (hs : s ∈ Ioo 0 τ) : mean l s ≤ upper l s := by
  have hh := (prof_line hs.1.le (by linarith [hs.2,show τ=3/8 from rfl])).2
  have he : lower l s ≤ upper l s := by
    rw [upper,lower,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg l)]
  unfold mean
  linarith

lemma pole_small (hs : s ∈ Ioo 0 τ) (h : s ≤ 0.09) :
    poleCap s * coefficient s ≤ 12.25 := by
  have hp := hs.1
  have he : |0.31848-1.046*(1-s)*s^2| ≤ 0.32 := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg (show 0 ≤ 1-s by linarith) (sq_nonneg s),
      pow_nonneg hp.le 3]
  have hh : poleCap s ≤ 0.334 := by
    rw [poleCap,sqrt_le_iff]
    refine ⟨by norm_num,?_⟩
    have hu := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at hu
    have hf : 0 ≤ s*(1-s) := by nlinarith
    have hg : s*(1-s) ≤ 0.09 := by nlinarith
    linarith only [hu,pow_le_pow_left₀ hf hg 2]
  have hc : coefficient s ≤ 36.1 := by unfold coefficient; nlinarith
  exact (mul_le_mul hh hc (by unfold coefficient; positivity) (by norm_num)).trans (by norm_num)

lemma model_aux (hl : 16 ≤ l) (hs : s ∈ Ioo 0 τ) :
    poleCap s * coefficient s * mean l s ≤
      12.25*gauss (5.4*(l*s)) + 1/25*gauss (3*(l*s)) := by
  apply (mul_le_mul_of_nonneg_left (mean_le l hs)
    (show 0 ≤ poleCap s * coefficient s by unfold poleCap coefficient; positivity)).trans
  rcases le_or_gt s 0.09 with h|h
  · apply le_add_of_le_of_nonneg _ (by unfold gauss; positivity)
    apply mul_le_mul (pole_small hs h) _ (exp_pos _).le (by norm_num)
    rw [gauss,exp_le_exp]
    have hi := line_lb (show 6*s ≤ 0.54 by linarith) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg l),sq_nonneg (l*s)]
  · apply le_add_of_nonneg_of_le (by unfold gauss; positivity)
    have hc : coefficient s ≤ 38 := by
      unfold coefficient
      nlinarith [hs.2,show τ=3/8 from rfl]
    have hp : poleCap s * coefficient s ≤ 17 := by
      linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ poleCap s from sqrt_nonneg _),
        pole_coarse hs]
    apply (mul_le_mul_of_nonneg_right hp (show 0 ≤ upper l s from (exp_pos _).le)).trans
    have hi := line_lb (show 6*s ≤ 9/4 by linarith [hs.2,show τ=3/8 from rfl]) (by norm_num)
    have hx : 1.44 ≤ l*s := by nlinarith
    have hg : -(18/19*(l^2*largeProfile (6*s)/2)) + 9 ≤ -(3*(l*s))^2/2 := by
      linarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg l),
        pow_le_pow_left₀ (by norm_num) hx 2]
    have he : 512 ≤ exp 9 := by have h9 := power_two 9; norm_num at h9; exact h9
    have ht := exp_le_exp.mpr hg
    rw [exp_add] at ht
    unfold upper gauss
    linarith only [ht,(exp_pos (-(18/19*(l^2*largeProfile (6*s)/2)))).le,mul_le_mul_of_nonneg_left he
      (exp_pos (-(18/19*(l^2*largeProfile (6*s)/2)))).le]

lemma low_model (hl : 16 ≤ l) (hs : s ∈ Ioo 0 τ) : band l 1.4 s ≤ model (l*s) := by
  have hh : normal l s = gauss (6*(l*s)) := by unfold normal gauss;congr 1;ring
  rw [band,model,hh]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (exp_pos _).le (norm_coarse hs)) (by norm_num))
  linarith only [mul_le_mul_of_nonneg_right (model_aux hl hs) (sq_nonneg (l*s))]

end Zolotarev.Span
