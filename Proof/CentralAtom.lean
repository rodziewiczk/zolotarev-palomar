module

public import Proof.CentralPower

@[expose] public section

/-! A fourth moment is only used for the matched two-point law.
The original summands need only a finite third absolute moment. -/
noncomputable section
namespace Zolotarev.Central
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Bridge

def skew (μ : Measure ℝ) := period μ*(1-2*p μ)
def thirdTerm (μ : Measure ℝ) (t : ℝ) : ℂ := -Complex.I * ((skew μ * t^3/6 : ℝ) : ℂ)
def poly (v : ℝ) : ℂ := ((1-v^2/2 : ℝ) : ℂ) + Complex.I * ((v-v^3/6 : ℝ):ℂ)

lemma atom_error (t y : ℝ) :
    ‖wave t y - poly (t*y)‖ ≤ |t*y|^4/24 := by
  have he : wave t y - poly (t*y) = expImagTaylorRem 4 (t*y) := by
    unfold wave poly expImagTaylorRem
    rw [show (t:ℂ)*(y:ℂ)*Complex.I = Complex.I * (↑(t*y):ℂ) by push_cast;ring]
    congr 1
    norm_num [Finset.sum_range_succ,Nat.factorial,mul_pow,Complex.I_sq,
      show Complex.I^3 = -Complex.I by rw [pow_succ,Complex.I_sq];ring]
    ring
  rw [he]
  simpa only [show ((4:ℕ).factorial:ℝ) = 24 by norm_num [Nat.factorial]] using
    norm_expImagTaylorRem_le 4 (t*y)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

lemma signed_third (hm : Standard μ) :
    p μ * a μ^3 - q μ * b μ^3 = skew μ := by
  rw [pow_succ,pow_succ (b μ),← mul_assoc,← mul_assoc,hm.pa_sq,hm.qb_sq]
  unfold a b skew period
  have hr := hm.r_pos
  field_simp
  nlinarith [hm.p_add_q,congrArg (fun y : ℝ => y^2) hm.p_add_q,
    congrArg (fun y : ℝ => y*p μ) hm.p_add_q]

lemma fourth_cap (hm : Standard μ) :
    p μ * a μ^4 + q μ * b μ^4 ≤ 4*(ρ μ)^2 := by
  have hd : period μ ≤ 2*ρ μ :=
    (le_add_of_nonneg_right hm.excess_nonneg).trans (length_bounds hm).2
  have ha : a μ ≤ 2*ρ μ := le_trans
    (div_le_div_of_nonneg_right (by linarith [hm.q_pos,hm.p_pos,hm.p_add_q]) hm.r_pos.le) hd
  have hb : b μ ≤ 2*ρ μ := le_trans
    (div_le_div_of_nonneg_right (by linarith [hm.q_pos,hm.p_pos,hm.p_add_q]) hm.r_pos.le) hd
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.a_pos.le ha 2) hm.q_pos.le
  have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.b_pos.le hb 2) hm.p_pos.le
  rw [show a μ^4 = a μ^2*a μ^2 by ring, show b μ^4 = b μ^2*b μ^2 by ring,
    ← mul_assoc,← mul_assoc,hm.pa_sq,hm.qb_sq]
  linarith only [hu,hv,congrArg (fun y : ℝ => y*ρ μ^2) hm.p_add_q]

lemma poly_mean (hm : Standard μ) (t : ℝ) :
    (p μ:ℂ)*poly (t*a μ) + (q μ:ℂ)*poly (t*(-b μ)) =
      ((1-t^2/2:ℝ):ℂ) + thirdTerm μ t := by
  have hr : p μ*(1-(t*a μ)^2/2) + q μ*(1-(t*(-b μ))^2/2) = 1-t^2/2 := by
    linear_combination (1-t^2/2)*hm.p_add_q - t^2/2*hm.pa_sq - t^2/2*hm.qb_sq
  have hi : p μ*(t*a μ-(t*a μ)^3/6) + q μ*(t*(-b μ)-(t*(-b μ))^3/6) =
      -(skew μ*t^3/6) := by
    linear_combination t*hm.pa - t*hm.qb - (t^3/6)*(signed_third hm)
  have hc := congrArg (fun y : ℝ => (y:ℂ)) hr
  have hd := congrArg (fun y : ℝ => (y:ℂ)) hi
  unfold poly thirdTerm
  push_cast at hc hd ⊢
  linear_combination hc + Complex.I*hd

lemma binary_dev (hm : Standard μ) {t : ℝ} (ht : 0 ≤ t) :
    ‖charFun (binary μ) t - (((1-t^2/2:ℝ):ℂ) + thirdTerm μ t)‖ ≤ ρ μ^2*t^4/6 := by
  have hc : charFun (binary μ) t = (p μ:ℂ)*wave t (a μ) + (q μ:ℂ)*wave t (-b μ) := by
    rw [charFun_apply_real]
    exact hm.binary_integral _
  rw [hc,← poly_mean hm,add_sub_add_comm,← mul_sub,← mul_sub]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hm.p_pos,abs_of_pos hm.q_pos]
  apply (add_le_add (mul_le_mul_of_nonneg_left (atom_error t (a μ)) hm.p_pos.le)
    (mul_le_mul_of_nonneg_left (atom_error t (-b μ)) hm.q_pos.le)).trans
  rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg ht,abs_of_pos hm.a_pos,abs_of_pos hm.b_pos]
  linarith only [mul_le_mul_of_nonneg_right (fourth_cap hm) (by positivity : 0 ≤ t^4)]

theorem one_term (hm : Standard μ) {t : ℝ} (ht : 0 ≤ t) :
    ‖charFun μ t - (exp (-t^2/2):ℂ) - thirdTerm μ t‖ ≤
      excess μ * t^3/6 + ρ μ^2*t^4 := by
  have hc := hm.charFun_bound t
  rw [abs_of_nonneg ht] at hc
  have hn := exp_neg_sub_one_sub_bounds (by positivity : 0 ≤ t^2/2)
  have he : ‖((exp (-t^2/2):ℝ):ℂ) - ((1-t^2/2:ℝ):ℂ)‖ ≤ t^4/8 := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,neg_div,abs_of_nonneg hn.1]
    linarith [hn.2]
  rw [show charFun μ t - (exp (-t^2/2):ℂ) - thirdTerm μ t =
    (charFun μ t - charFun (binary μ) t) +
    (charFun (binary μ) t - (((1-t^2/2:ℝ):ℂ) + thirdTerm μ t)) -
    (((exp (-t^2/2):ℝ):ℂ) - ((1-t^2/2:ℝ):ℂ)) by ring]
  apply (norm_sub_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add hc (binary_dev hm ht))) he).trans
  have hr : 1 ≤ ρ μ^2 := by nlinarith [rho_ge_one hm]
  linarith [mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ t^4),pow_nonneg ht 4]

end Zolotarev.Central
