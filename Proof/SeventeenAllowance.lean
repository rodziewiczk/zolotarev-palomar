module

public import Proof.SeventeenTail
public import Proof.SeventeenAllowanceRows
public import Proof.SevenAllowanceCap

@[expose] public section

/-! Convex interpolation on the variance coordinate. The samples absorb
the full reflected integral into a quadratic charge on the low band. -/

noncomputable section
namespace Zolotarev.Seventeen

open MeasureTheory Set Real BerryEsseen Seven.Comparison Frequency Seven.FP Match Phase
open Seven.Direct (allowanceAt allowance_bound curve segment inverse_root weight_eq)
variable {s x D v y z : ℝ}

theorem area_cap (hx : x ∈ Icc (0:ℝ) 0.13) :
    allowanceAt 14 (1/4-x) ≤ curve 0.005938 0.005 1.3847 x := by
  have h0 : allowanceAt 14 (1/4-0) ≤ 0.005919472 := by
    refine (allowance_bound 14 (by constructor <;> norm_num) (by norm_num [Dn,val,Seven.FP.M])
      (by decide) (by decide) sample0).trans ?_
    norm_num [val,Seven.FP.M]
  have h1 : allowanceAt 14 (1/4-0.004) ≤ 0.0059720985 := by
    refine (allowance_bound 14 (by constructor <;> norm_num) (by norm_num [Dn,val,Seven.FP.M])
      (by decide) (by decide) sample1).trans ?_
    norm_num [val,Seven.FP.M]
  have h2 : allowanceAt 14 (1/4-0.008) ≤ 0.0060595165 := by
    refine (allowance_bound 14 (by constructor <;> norm_num) (by norm_num [Dn,val,Seven.FP.M])
      (by decide) (by decide) sample2).trans ?_
    norm_num [val,Seven.FP.M]
  have h3 : allowanceAt 14 (1/4-0.012) ≤ 0.0061817189 := by
    refine (allowance_bound 14 (by constructor <;> norm_num) (by norm_num [Dn,val,Seven.FP.M])
      (by decide) (by decide) sample3).trans ?_
    norm_num [val,Seven.FP.M]
  have h4 : allowanceAt 14 (1/4-0.02) ≤ 0.0065454907 := by
    refine (allowance_bound 14 (by constructor <;> norm_num) (by norm_num [Dn,val,Seven.FP.M])
      (by decide) (by decide) sample4).trans ?_
    norm_num [val,Seven.FP.M]
  have h5 : allowanceAt 14 (1/4-0.034) ≤ 0.0073743091 := by
    refine (allowance_bound 14 (by constructor <;> norm_num) (by norm_num [Dn,val,Seven.FP.M])
      (by decide) (by decide) sample5).trans ?_
    norm_num [val,Seven.FP.M]
  have h6 : allowanceAt 14 (1/4-0.065) ≤ 0.0109890896 := by
    refine (allowance_bound 14 (by constructor <;> norm_num) (by norm_num [Dn,val,Seven.FP.M])
      (by decide) (by decide) sample6).trans ?_
    norm_num [val,Seven.FP.M]
  have h7 : allowanceAt 14 (1/4-0.13) ≤ 0.0182434349 := by
    refine (allowance_bound 14 (by constructor <;> norm_num) (by norm_num [Dn,val,Seven.FP.M])
      (by decide) (by decide) sample7).trans ?_
    norm_num [val,Seven.FP.M]
  rcases le_total x 0.004 with h|hl0
  · exact segment 14 (a₀ := 0.005938) (a₁ := 0.005) (a₂ := 1.3847) (t := 0.00223)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (h0.trans (by norm_num [Seven.Direct.tangent])) (h1.trans (by norm_num [Seven.Direct.tangent]))
      ⟨hx.1,h⟩
  rcases le_total x 0.008 with h|hl1
  · exact segment 14 (a₀ := 0.005938) (a₁ := 0.005) (a₂ := 1.3847) (t := 0.00611)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (h1.trans (by norm_num [Seven.Direct.tangent])) (h2.trans (by norm_num [Seven.Direct.tangent]))
      ⟨hl0,h⟩
  rcases le_total x 0.012 with h|hl2
  · exact segment 14 (a₀ := 0.005938) (a₁ := 0.005) (a₂ := 1.3847) (t := 0.00989)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (h2.trans (by norm_num [Seven.Direct.tangent])) (h3.trans (by norm_num [Seven.Direct.tangent]))
      ⟨hl1,h⟩
  rcases le_total x 0.02 with h|hl3
  · exact segment 14 (a₀ := 0.005938) (a₁ := 0.005) (a₂ := 1.3847) (t := 0.01508)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (h3.trans (by norm_num [Seven.Direct.tangent])) (h4.trans (by norm_num [Seven.Direct.tangent]))
      ⟨hl2,h⟩
  rcases le_total x 0.034 with h|hl4
  · exact segment 14 (a₀ := 0.005938) (a₁ := 0.005) (a₂ := 1.3847) (t := 0.02488)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (h4.trans (by norm_num [Seven.Direct.tangent])) (h5.trans (by norm_num [Seven.Direct.tangent]))
      ⟨hl3,h⟩
  rcases le_total x 0.065 with h|hl5
  · exact segment 14 (a₀ := 0.005938) (a₁ := 0.005) (a₂ := 1.3847) (t := 0.04404)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (h5.trans (by norm_num [Seven.Direct.tangent])) (h6.trans (by norm_num [Seven.Direct.tangent]))
      ⟨hl4,h⟩
  exact segment 14 (a₀ := 0.005938) (a₁ := 0.005) (a₂ := 1.3847) (t := 0.08669)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (h6.trans (by norm_num [Seven.Direct.tangent])) (h7.trans (by norm_num [Seven.Direct.tangent]))
      ⟨hl5,hx.2⟩

lemma charge (hx : 0 ≤ x) (hv : v^2 = 1/4-x) (hp : 0 < v) (hz : z*v = 1-2*v^2) :
    0.098908 + 0.59345*x + 1.3847*x^2 ≤ lowConstant*z/√17 := by
  have he : 1+6*x+14*x^2 ≤ z := by
    apply le_of_mul_le_mul_right _ hp
    nlinarith only [hv,hz,mul_le_mul_of_nonneg_right (inverse_root hx hv)
      (show 0 ≤ 1/2+2*x by positivity),mul_nonneg hp.le (pow_nonneg hx 3)]
  have hs : √17 ≤ (4.123106:ℝ) := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  rw [le_div_iff₀ (by positivity),lowConstant]
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
  linarith only [he,hx,sq_nonneg x]

def penalty (p : ℝ) := 0.09297 + 0.58845*(p-1/2)^2

theorem allowance_net {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hm : Standard μ) (hp : Seven.Wide μ) :
    A 14 (period μ) + penalty (p μ) ≤ lowConstant*B μ/√17 := by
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
  have ha : allowanceAt 14 (1/4-x) = A 14 (period μ) := by
    rw [allowanceAt,weight_eq 14 (by linarith [hx.2]),← hv,sqrt_sq hm.r_pos.le]
    rfl
  rw [ha,curve] at he
  change A 14 (period μ) + (0.09297 + 0.58845*x) ≤ _
  linarith only [he,hb]

end Zolotarev.Seventeen
