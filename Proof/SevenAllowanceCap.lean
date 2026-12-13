module

public import Proof.SevenAllowanceConvex
public import Proof.SevenAllowanceRows

@[expose] public section

/-!
A single quadratic penalty after absorbing the entire reflected integral.
-/

noncomputable section
namespace Zolotarev.Seven.Direct

open MeasureTheory Set Real BerryEsseen Comparison Frequency FP Tariff Match Phase
variable {s x D v y z : ℝ}

theorem area_cap (hx : x ∈ Icc (0:ℝ) 0.13) : allowanceAt 4 (1/4-x) ≤ curve 0.013472 0.04738 2.124 x := by
  have h0 : allowanceAt 4 (1/4-0) ≤ 0.013416 := by
    refine (allowance_bound 4 (by constructor <;> norm_num) (by norm_num [Dn,val,FP.M])
      (by decide) (by decide) sample0).trans ?_
    norm_num [val,FP.M]
  have h1 : allowanceAt 4 (1/4-0.006) ≤ 0.013827 := by
    refine (allowance_bound 4 (by constructor <;> norm_num) (by norm_num [Dn,val,FP.M])
      (by decide) (by decide) sample1).trans ?_
    norm_num [val,FP.M]
  have h2 : allowanceAt 4 (1/4-0.012) ≤ 0.014298 := by
    refine (allowance_bound 4 (by constructor <;> norm_num) (by norm_num [Dn,val,FP.M])
      (by decide) (by decide) sample2).trans ?_
    norm_num [val,FP.M]
  have h3 : allowanceAt 4 (1/4-0.04) ≤ 0.017151 := by
    refine (allowance_bound 4 (by constructor <;> norm_num) (by norm_num [Dn,val,FP.M])
      (by decide) (by decide) sample3).trans ?_
    norm_num [val,FP.M]
  have h4 : allowanceAt 4 (1/4-0.13) ≤ 0.04077 := by
    refine (allowance_bound 4 (by constructor <;> norm_num) (by norm_num [Dn,val,FP.M])
      (by decide) (by decide) sample4).trans ?_
    norm_num [val,FP.M]
  rcases le_total x 0.006 with h|hl0
  · exact segment 4 (a₀ := 0.013472) (a₁ := 0.04738) (a₂ := 2.124) (t := 0.004972) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (h0.trans (by norm_num [tangent])) (h1.trans (by norm_num [tangent])) ⟨hx.1,h⟩
  rcases le_total x 0.012 with h|hl1
  · exact segment 4 (a₀ := 0.013472) (a₁ := 0.04738) (a₂ := 2.124) (t := 0.007326) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (h1.trans (by norm_num [tangent])) (h2.trans (by norm_num [tangent])) ⟨hl0,h⟩
  rcases le_total x 0.04 with h|hl2
  · exact segment 4 (a₀ := 0.013472) (a₁ := 0.04738) (a₂ := 2.124) (t := 0.012833) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (h2.trans (by norm_num [tangent])) (h3.trans (by norm_num [tangent])) ⟨hl1,h⟩
  · exact segment 4 (a₀ := 0.013472) (a₁ := 0.04738) (a₂ := 2.124) (t := 0.050625) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (h3.trans (by norm_num [tangent])) (h4.trans (by norm_num [tangent])) ⟨hl2,hx.2⟩

lemma inverse_root (hx : 0 ≤ x) (hv : v^2 = 1/4-x) :
    2*v*(1+2*x+6*x^2) ≤ 1 := by
  have hh : (2*v*(1+2*x+6*x^2))^2 = 1-40*x^3-60*x^4-144*x^5 := by
    rw [mul_pow,mul_pow,hv]
    ring
  nlinarith only [hh,pow_nonneg hx 3,pow_nonneg hx 4,pow_nonneg hx 5,
    sq_nonneg (2*v*(1+2*x+6*x^2)-1)]

lemma charge (hx : 0 ≤ x) (hv : v^2 = 1/4-x) (hp : 0 < v) (hz : z*v = 1-2*v^2) :
    0.15173 + 0.91038*x + 2.124*x^2 ≤ lowConstant*z/√7 := by
  have he : 1+6*x+14*x^2 ≤ z := by
    apply le_of_mul_le_mul_right _ hp
    nlinarith only [hv,hz,mul_le_mul_of_nonneg_right (inverse_root hx hv)
      (show 0 ≤ 1/2+2*x by positivity),mul_nonneg hp.le (pow_nonneg hx 3)]
  have hs : √7 ≤ (2.645752:ℝ) := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  rw [le_div_iff₀ (by positivity),lowConstant]
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
  linarith only [he,hx,sq_nonneg x]

def penalty (p : ℝ) := 0.138258 + 0.863*(p-1/2)^2

theorem allowance_net {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hm : Standard μ) (hp : Wide μ) :
    A 4 (period μ) + penalty (p μ) ≤ lowConstant*B μ/√7 := by
  let x := (p μ-1/2)^2
  have hx : x ∈ Icc (0:ℝ) 0.13 := by
    unfold x
    exact ⟨sq_nonneg _,by nlinarith [hp.1,hp.2]⟩
  have hv : r μ ^ 2 = 1/4-x := by
    rw [hm.r_sq,show q μ=1-p μ by linarith [hm.p_add_q]]
    unfold x
    ring
  have hb := charge hx.1 hv hm.r_pos (show B μ * r μ = 1 - 2*r μ ^ 2 by
    nlinarith [binary_identity hm,hm.r_sq,congrArg (fun y : ℝ => y^2) hm.p_add_q])
  have he := area_cap hx
  have ha : allowanceAt 4 (1/4-x) = A 4 (period μ) := by
    rw [allowanceAt,weight_eq 4 (by linarith [hx.2]),← hv,sqrt_sq hm.r_pos.le]
    rfl
  rw [ha,curve] at he
  change A 4 (period μ) + (0.138258 + 0.863*x) ≤ _
  linarith only [he,hb]

end Zolotarev.Seven.Direct
