module

public import Proof.SpanAverage
public import Proof.LargeBands

@[expose] public section

noncomputable section
namespace Zolotarev.Span
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Bridge Seven.Smoothing Large

variable {P : ProbabilityMeasure ℝ} {n : ℕ} {u b s : ℝ}

def band (a g s : ℝ) :=
  poleCap s * (coefficient s * (a*s)^2) * mean a s +
    g * ((1-s) * √(1+cubic s^2) * normal a s)

lemma ratio_pos (hb : 2 ≤ b) : 0 < ratio b := by
  have : 0 < b := by linarith
  unfold ratio
  positivity

lemma scaled_band {g : ℝ} (hn : 19 ≤ n) (hP : StandardizedLaw P) (hb : 2 ≤ ρ P)
    (hg : ratio (ρ P) ≤ g) (hs : s ∈ Ioo 0 τ) :
    ratio (ρ P) * (‖prawitzKernelK2 s‖ * ‖marginalCharFun P (scale (ρ P)*s)^n -
      (exp (-(n:ℝ) * scale (ρ P)^2 * s^2 / 2) : ℂ)‖ +
      ‖prawitzKernelK2 s - Complex.I / ((π*s : ℝ):ℂ)‖ *
        exp (-(n:ℝ) * scale (ρ P)^2 * s^2 / 2)) ≤ band (parameter n (ρ P)) g s := by
  have h₀ : s ∈ Ioc (0:ℝ) 1 := ⟨hs.1,hs.2.le.trans split_mem.2⟩
  have hd := (norm_marginalCharFun_pow_sub_exp_le_min P n _ (mod_bound hP hb h₀)
    (price hP hb hs.1)).trans (min_le_left _ _)
  rw [mul_pow,← mul_assoc] at hd
  rw [mul_add,band]
  refine add_le_add ?_ ?_
  · have hser := series hn (ρ P) hs
    simp only [gaussian,mul_pow] at hser
    have hh := hd.trans (mul_le_mul_of_nonneg_left hser
      (increment_pos hb hs.1).le)
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (norm_nonneg _))
      (ratio_pos hb).le).trans
    have hu := price_eq n hb s
    rw [mul_left_comm (ratio _),← mul_assoc (increment _ _),← mul_assoc (ratio _),← mul_assoc (ratio _),hu]
    have hi := mul_le_mul_of_nonneg_right (lowK hs)
      (show 0 ≤ coefficient s * (parameter n (ρ P)*s)^2 * mean (parameter n (ρ P)) s by
        unfold coefficient mean upper lower; positivity)
    linarith only [hi]
  · rw [normal_pow,normal_eq]
    exact mul_le_mul hg (mul_le_mul_of_nonneg_right (normalK hs) (exp_pos _).le)
      (by unfold normal;positivity) ((ratio_pos hb).le.trans hg)

lemma last_band (hn : 0 < n) (hb : 2 ≤ b) :
    endCost n b ≤ Large.tail (parameter n b) := by
  have hb' : 0 < b := by linarith
  have hl : 0 < parameter n b := by unfold parameter;positivity
  let a := n*scale b^2*τ^2/2
  have ha : a = 81/32*(parameter n b)^2 := by
    unfold a parameter scale τ
    rw [div_pow (√n),sq_sqrt (by positivity)]
    field_simp
    ring
  have hp : 0 < a := by rw [ha];positivity
  have he : 15*(parameter n b)^2 ≤ a*(2*π) := by
    rw [ha]
    nlinarith only [mul_le_mul_of_nonneg_right (show 3 ≤ π by linarith [pi_gt_d2])
      (sq_nonneg (parameter n b)),sq_nonneg (parameter n b)]
  change exp (-a)*(1/a-1/(a+1)^2)/(2*π) ≤ _
  rw [mul_div_assoc,Large.tail]
  have hs : 1/(a+1)^2 ≤ 1/a :=
    one_div_le_one_div_of_le hp (by nlinarith)
  refine mul_le_mul ?_ ?_ (div_nonneg (sub_nonneg.mpr hs) (by positivity)) (by positivity)
  · rw [exp_le_exp,ha]
    nlinarith [sq_nonneg (parameter n b)]
  · apply (div_le_div_of_nonneg_right (sub_le_self (1/a) (by positivity : 0 ≤ 1/(a+1)^2))
      (by positivity : 0 ≤ 2*π)).trans
    rw [div_div]
    exact one_div_le_one_div_of_le (by positivity) he


end Zolotarev.Span
