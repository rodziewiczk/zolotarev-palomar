module

public import Proof.SevenTail

@[expose] public section

/-!
Comparison of the two characteristic functions below half of the cutoff.
The symmetric geometric sum estimate works for every sample size.
-/

noncomputable section
namespace Zolotarev.Seven.Comparison

open MeasureTheory Match Phase Frequency Set Real BerryEsseen

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {D H t lam s : ℝ}

lemma paired {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (i j : ℕ) :
    a^i*b^j+a^j*b^i ≤ a^(i+j)+b^(i+j) := by
  rw [pow_add,pow_add]
  rcases le_total a b with h|h
  · have hh := mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha h i))
      (sub_nonneg.mpr (pow_le_pow_left₀ ha h j))
    linarith
  · have hh := mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hb h i))
      (sub_nonneg.mpr (pow_le_pow_left₀ hb h j))
    linarith

theorem power_gap (z w : ℂ) (n : ℕ) :
    ‖z^n-w^n‖ ≤ n/2 * (‖z‖^(n-1)+‖w‖^(n-1)) * ‖z-w‖ := by
  rw [← geom_sum₂_mul,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,norm_pow]
  let f (i : ℕ) := ‖z‖^i * ‖w‖^(n-1-i)
  have he : (∑ i ∈ Finset.range n, f i) + (∑ i ∈ Finset.range n, f i) ≤
      ∑ _i ∈ Finset.range n, (‖z‖^(n-1)+‖w‖^(n-1)) := by
    conv_lhs => rhs; rw [← Finset.sum_range_reflect f n]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hh := paired (norm_nonneg z) (norm_nonneg w) i (n-1-i)
    unfold f
    rw [show n-1-(n-1-i)=i by omega]
    rwa [show i+(n-1-i)=n-1 by omega] at hh
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at he
  unfold f at he
  linarith

def chord (D y : ℝ) := 1 - 2*(1-Real.cos y)/D^2

def radial (D y : ℝ) (tight : Bool) :=
  if tight then chord D y + 0.06*(y/D)^3/3
  else 1 - (y/D)^2*(1-1.023*y/5)

def zone (μ : Measure ℝ) (D : ℝ) (tight : Bool) : Prop :=
  period μ ≤ D ∧ if tight then excess μ ≤ 0.06 else period μ + excess μ ≤ 1.023*D

lemma binary_cap (hm : Standard μ) (hd : period μ ≤ D)
    (ht : 0 ≤ t) (hy : t*D ≤ 2*π) :
    ‖charFun (binary μ) t‖^2 ≤ chord D (t*D) := by
  have hp : 0 < period μ := one_div_pos.mpr hm.r_pos
  have hD := hp.trans_le hd
  have hh := scaled_cos (mul_nonneg ht hD.le) hy (div_nonneg hp.le hD.le)
    ((div_le_one hD).mpr hd)
  rw [show period μ / D * (t*D) = t*period μ by field_simp] at hh
  rw [binary_square hm,chord]
  have hq := mul_le_mul_of_nonneg_left hh (sq_nonneg (r μ))
  rw [show r μ^2*( (period μ / D)^2*(1-cos (t*D))) =
      (1-cos (t*D))/D^2 by
    have hr := hm.r_pos
    unfold period
    field_simp] at hq
  rw [mul_div_assoc]
  linarith

lemma linear_cap (hm : Standard μ) (hd : period μ + excess μ ≤ 1.023*D)
    (ht : 0 < t) :
    ‖charFun μ t‖^2 ≤ 1 - t^2*(1-1.023*(t*D)/5) := by
  let R := max (5/t) (max (B μ) (2*max (p μ) (q μ)/m μ))
  have hr : 5/t ≤ R := le_max_left _ _
  have hb : B μ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hs : 2*max (p μ) (q μ)/m μ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hp := lt_of_lt_of_le (by positivity : 0 < 5/t) hr
  have hh : period μ+(1-2*m μ/R)*excess μ ≤ 1.023*D := by
    have h₁ := hm.m_pos
    linarith [mul_nonneg (show 0 ≤ 2*m μ/R by positivity) hm.excess_nonneg]
  convert linear_bound hm hb hs hh ht.le (by rw [mul_comm]; exact (div_le_iff₀ ht).mp hr) using 1
  ring

lemma radial_cap (hm : Standard μ) {tight : Bool} (hd : zone μ D tight)
    (ht : 0 < t) (hy : t*D ≤ 2*π) :
    ‖charFun μ t‖^2 ≤ radial D (t*D) tight := by
  obtain ⟨hl,hh⟩ := hd
  have hD : 0 < D := lt_of_lt_of_le (one_div_pos.mpr hm.r_pos) hl
  rw [radial,mul_div_cancel_right₀ _ hD.ne']
  split
  next h =>
    rw [ite_eq_left h] at hh
    have hu := hm.charFun_bound t
    rw [abs_of_pos ht] at hu
    have hb := binary_cap hm hl ht.le hy
    let _ := hm.binary_prob
    have he := norm_sub_norm_le (charFun μ t) (charFun (binary μ) t)
    have h₁ := norm_charFun_le_one (μ := μ) t
    have h₂ := norm_charFun_le_one (μ := binary μ) t
    have hc : ‖charFun μ t‖ - ‖charFun (binary μ) t‖ ≤ 0.06*t^3/6 := by
      linarith [mul_le_mul_of_nonneg_right hh (pow_nonneg ht.le 3)]
    have hf := mul_le_mul_of_nonneg_right hc (add_nonneg
      (norm_nonneg (charFun μ t)) (norm_nonneg (charFun (binary μ) t)))
    linarith only [hf,hb,mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (pow_nonneg ht.le 3)]
  next h =>
    rw [ite_eq_right h] at hh
    exact linear_cap hm hh ht


lemma two_period (hm : Standard μ) : 2 ≤ period μ := by
  rw [period,le_div_iff₀ hm.r_pos]
  linarith [radius_le hm]

lemma zone_start (hm : Standard μ) (hr : ρ μ ≤ 2.13) :
    zone μ (costScale μ 0.94) false := by
  have he : excess μ ≤ 1.13 := by
    unfold excess
    linarith [binary_one hm]
  simp only [zone,costScale,Bool.false_eq_true,ite_false]
  constructor <;> linarith [hm.excess_nonneg,two_period hm]

lemma zone_mid (hm : Standard μ) (he : excess μ ≤ 0.15) :
    zone μ (costScale μ 0.77) false := by
  simp only [zone,costScale,Bool.false_eq_true,ite_false]
  constructor <;> linarith [hm.excess_nonneg,two_period hm]

lemma zone_last (hm : Standard μ) (he : excess μ ≤ 0.06) :
    zone μ (costScale μ 0.74) true := by
  simp only [zone,costScale,ite_true]
  constructor <;> linarith [hm.excess_nonneg]

end Zolotarev.Seven.Comparison
