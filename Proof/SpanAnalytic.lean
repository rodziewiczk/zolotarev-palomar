module

public import Proof.SpanMoment

@[expose] public section

noncomputable section
namespace Zolotarev.Span
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Bridge Seven.Smoothing Large
open scoped Real

variable {P : ProbabilityMeasure ℝ} {n : ℕ} {u b s : ℝ}

variable {l : ℝ}

lemma strong_profile (hs : s ∈ Ioo τ 1) :
    4*(1-s)^2 + 0.025 ≤ largeProfile (6*s) := by
  have hp : 3/8 ≤ s := hs.1.le
  have hq := hs.2
  rcases le_total (6*s) 3 with h|h
  · apply le_trans _ (line_lb h (by norm_num))
    nlinarith
  rcases le_or_gt (6*s) 4 with h'|h'
  · apply le_trans _ (line_lb h' le_rfl)
    nlinarith
  rw [largeProfile,ite_eq_right (not_le.mpr h'),← cos_two_pi_sub (6*s)]
  let y := 2*π-6*s
  have hy : 6*(1-s)+0.28 ≤ y := by unfold y;linarith [pi_gt_d2]
  have hy' : y ≤ 2.4 := by unfold y;linarith [pi_lt_d2]
  have hh : y^2 ≤ 6 := by nlinarith
  have he : y^2/2 ≤ 2*(1-cos y) := by
    linarith only [cos_le_one_sub_sq_div_two_add_pow4_div_24 y,
      mul_le_mul_of_nonneg_right hh (sq_nonneg y)]
  exact le_trans (by nlinarith [pow_le_pow_left₀ (by linarith) hy 2]) he

lemma high_model (hl : 16 ≤ l) (hs : s ∈ Ioo τ 1) :
    1.4*high l s ≤ 0.4*(1-s)*exp (-2*(l*(1-s))^2) := by
  have hp : 0 ≤ 1-s := by linarith [hs.2]
  have hh : -(l^2*largeProfile (6*s)/2)+3 ≤ -2*(l*(1-s))^2 := by
    linarith only [mul_le_mul_of_nonneg_left (strong_profile hs) (sq_nonneg l),
      pow_le_pow_left₀ (by norm_num) hl 2]
  have he := exp_le_exp.mpr hh
  rw [exp_add] at he
  have hk : 8 ≤ exp 3 := by have h3 := power_two 3; norm_num at h3; exact h3
  have hu : 7*Large.kernel l s ≤ exp (-2*(l*(1-s))^2) := by
    unfold Large.kernel
    have := exp_pos (-(l^2*largeProfile (6*s)/2))
    linarith only [he,this,mul_le_mul_of_nonneg_left hk this.le]
  unfold Large.high
  linarith only [mul_le_mul_of_nonneg_right (arc_coarse hs)
    (show 0 ≤ Large.kernel l s from (exp_pos _).le),mul_le_mul_of_nonneg_left hu hp]

lemma high_total (hl : 16 ≤ l) {H : ℝ → ℝ} (hi : IntegrableOn H (Ioc τ 1))
    (hH : ∀ s ∈ Ioo τ 1, H s ≤ 1.4*high l s) :
    l*(∫ s in Ioc τ 1, H s) ≤ 1/(10*l) := by
  have hp : 0 < l := by linarith
  let f (s : ℝ) := exp (-2*(l*(1-s))^2)/(10*l^2)
  let g (s : ℝ) := 0.4*(1-s)*exp (-2*(l*(1-s))^2)
  have he (s : ℝ) : HasDerivAt f (g s) s := by
    have hh := ((((hasDerivAt_id' s).const_sub 1).const_mul l).pow 2).const_mul (-2)
    unfold f g
    convert hh.exp.div_const (10*l^2) using 1
    norm_num
    field_simp
    ring
  have hg : IntervalIntegrable g volume τ 1 :=
    (show Continuous g by unfold g;fun_prop).intervalIntegrable _ _
  have hx := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => he s) hg
  rw [intervalIntegral.integral_of_le split_mem.2] at hx
  have hgi := (intervalIntegrable_iff_integrableOn_Ioc_of_le split_mem.2).mp hg
  have hy : (∫ s in Ioc τ 1, H s) ≤ ∫ s in Ioc τ 1, g s := by
    rw [integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_on (hi.mono_set Ioo_subset_Ioc_self) (hgi.mono_set Ioo_subset_Ioc_self)
      measurableSet_Ioo (fun s hs => (hH s hs).trans (high_model hl hs))
  rw [hx] at hy
  apply (mul_le_mul_of_nonneg_left (hy.trans (sub_le_self _ (by unfold f;positivity))) hp.le).trans
  simp only [f,sub_self,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),exp_zero]
  exact le_of_eq (by field_simp)


theorem analytic (hl : 16 ≤ l) : Sufficient l 1.4 := by
  intro L H hL hH h₁ h₂
  have hh : 1/(10*l) ≤ 1/160 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have he : 1/(15*l) ≤ 1/240 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith only [low_total hl hL h₁,(high_total hl hH h₂).trans hh,(tail_total hl).trans he]

end Zolotarev.Span
