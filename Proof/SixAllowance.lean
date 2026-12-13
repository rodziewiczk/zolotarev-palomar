module

public import Proof.SixTail
public import Proof.SixAllowanceRows
public import Proof.SevenAllowanceCap

@[expose] public section

/-! Convex interpolation on the variance coordinate. The samples absorb
the full reflected integral into a quadratic charge on the low band. -/

noncomputable section
namespace Zolotarev.Six

open MeasureTheory Set Real BerryEsseen Seven.Comparison Frequency Seven.FP Match Phase
open Seven.Direct (allowanceAt allowance_bound curve segment inverse_root weight_eq)
variable {s x D v y z : ℝ}

theorem area_cap (hx : x ∈ Icc (0:ℝ) 0.13) :
    allowanceAt 3 (1/4-x) ≤ curve 0.015671 0.050956 2.307 x := by
  have h0 : allowanceAt 3 (1/4-0) ≤ 0.0155674138 := by
    refine (allowance_bound 3 (by constructor <;> norm_num) (by norm_num [Dn,val,Seven.FP.M])
      (by decide) (by decide) sample0).trans ?_
    norm_num [val,Seven.FP.M]
  have h1 : allowanceAt 3 (1/4-0.008) ≤ 0.0161878009 := by
    refine (allowance_bound 3 (by constructor <;> norm_num) (by norm_num [Dn,val,Seven.FP.M])
      (by decide) (by decide) sample1).trans ?_
    norm_num [val,Seven.FP.M]
  have h2 : allowanceAt 3 (1/4-0.015) ≤ 0.0169086842 := by
    refine (allowance_bound 3 (by constructor <;> norm_num) (by norm_num [Dn,val,Seven.FP.M])
      (by decide) (by decide) sample2).trans ?_
    norm_num [val,Seven.FP.M]
  have h3 : allowanceAt 3 (1/4-0.027) ≤ 0.018465804 := by
    refine (allowance_bound 3 (by constructor <;> norm_num) (by norm_num [Dn,val,Seven.FP.M])
      (by decide) (by decide) sample3).trans ?_
    norm_num [val,Seven.FP.M]
  have h4 : allowanceAt 3 (1/4-0.055) ≤ 0.0237376975 := by
    refine (allowance_bound 3 (by constructor <;> norm_num) (by norm_num [Dn,val,Seven.FP.M])
      (by decide) (by decide) sample4).trans ?_
    norm_num [val,Seven.FP.M]
  have h5 : allowanceAt 3 (1/4-0.13) ≤ 0.0535791749 := by
    refine (allowance_bound 3 (by constructor <;> norm_num) (by norm_num [Dn,val,Seven.FP.M])
      (by decide) (by decide) sample5).trans ?_
    norm_num [val,Seven.FP.M]
  rcases le_total x 0.008 with h|hl0
  · exact segment 3 (a₀ := 0.015671) (a₁ := 0.050956) (a₂ := 2.307) (t := 0.005)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (h0.trans (by norm_num [Seven.Direct.tangent])) (h1.trans (by norm_num [Seven.Direct.tangent]))
      ⟨hx.1,h⟩
  rcases le_total x 0.015 with h|hl1
  · exact segment 3 (a₀ := 0.015671) (a₁ := 0.050956) (a₂ := 2.307) (t := 0.011)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (h1.trans (by norm_num [Seven.Direct.tangent])) (h2.trans (by norm_num [Seven.Direct.tangent]))
      ⟨hl0,h⟩
  rcases le_total x 0.027 with h|hl2
  · exact segment 3 (a₀ := 0.015671) (a₁ := 0.050956) (a₂ := 2.307) (t := 0.018)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (h2.trans (by norm_num [Seven.Direct.tangent])) (h3.trans (by norm_num [Seven.Direct.tangent]))
      ⟨hl1,h⟩
  rcases le_total x 0.055 with h|hl3
  · exact segment 3 (a₀ := 0.015671) (a₁ := 0.050956) (a₂ := 2.307) (t := 0.033)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (h3.trans (by norm_num [Seven.Direct.tangent])) (h4.trans (by norm_num [Seven.Direct.tangent]))
      ⟨hl2,h⟩
  exact segment 3 (a₀ := 0.015671) (a₁ := 0.050956) (a₂ := 2.307) (t := 0.076)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (h4.trans (by norm_num [Seven.Direct.tangent])) (h5.trans (by norm_num [Seven.Direct.tangent]))
      ⟨hl3,hx.2⟩

lemma charge (hx : 0 ≤ x) (hv : v^2 = 1/4-x) (hp : 0 < v) (hz : z*v = 1-2*v^2) :
    0.164826 + 0.988956*x + 2.307*x^2 ≤ lowConstant*z/√6 := by
  have he : 1+6*x+14*x^2 ≤ z := by
    apply le_of_mul_le_mul_right _ hp
    nlinarith only [hv,hz,mul_le_mul_of_nonneg_right (inverse_root hx hv)
      (show 0 ≤ 1/2+2*x by positivity),mul_nonneg hp.le (pow_nonneg hx 3)]
  have hs : √6 ≤ (2.44949:ℝ) := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  rw [le_div_iff₀ (by positivity),lowConstant]
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
  linarith only [he,hx,sq_nonneg x]

def penalty (p : ℝ) := 0.149155 + 0.938*(p-1/2)^2

theorem allowance_net {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hm : Standard μ) (hp : Seven.Wide μ) :
    A 3 (period μ) + penalty (p μ) ≤ lowConstant*B μ/√6 := by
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
  have ha : allowanceAt 3 (1/4-x) = A 3 (period μ) := by
    rw [allowanceAt,weight_eq 3 (by linarith [hx.2]),← hv,sqrt_sq hm.r_pos.le]
    rfl
  rw [ha,curve] at he
  change A 3 (period μ) + (0.149155 + 0.938*x) ≤ _
  linarith only [he,hb]

end Zolotarev.Six
