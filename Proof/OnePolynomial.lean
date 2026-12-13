module

public import Proof.OneReference

@[expose] public section

/-! A quadratic and an absolute cubic suffice to majorize the step.
The variable y in the scalar inequalities is the negative observation. -/
noncomputable section
namespace Zolotarev.One
open MeasureTheory Set Real BerryEsseen Bridge Phase Match

variable {P : ProbabilityMeasure ℝ} {x : ℝ}

theorem integrate (hP : StandardizedLaw P) {k c d e f : ℝ}
    (h : ∀ y : ℝ, k * closed (x+y) ≤ c*|y|^3 + d*y^2 + e*y + f) :
    k * closedCDF P x ≤ c*ρ P + d + f := by
  have hm := standard_iff.mp hP
  have hi := (closed_int (μ := (P:Measure ℝ)) (Y := fun t => x-t) (by fun_prop)).const_mul k
  have ha := hm.third.const_mul c
  have hb := hm.int_sq.const_mul d
  have hc : Integrable (fun t => -e*t) (P : Measure ℝ) :=
    hm.int_id.const_mul _
  have hab : Integrable (fun t => c*|t|^3 + d*t^2) (P : Measure ℝ) := ha.add hb
  have habc : Integrable (fun t => c*|t|^3 + d*t^2 + -e*t) (P : Measure ℝ) := hab.add hc
  have hr : Integrable (fun t => c*|t|^3 + d*t^2 + -e*t + f) (P : Measure ℝ) :=
    habc.add (integrable_const _)
  have he := integral_mono hi hr (fun t => by
    simpa only [abs_neg,neg_sq,mul_neg,neg_mul,sub_eq_add_neg] using h (-t))
  rw [integral_const_mul,mean_closed (show Measurable (fun t : ℝ => x-t) by fun_prop),
    integral_add habc (integrable_const _),integral_add hab hc,integral_add ha hb,
    integral_const_mul,integral_const_mul,integral_const_mul,hm.second,hm.mean,
    integral_const,probReal_univ,one_smul,mul_one,mul_zero,add_zero] at he
  rw [show {t : ℝ | 0 ≤ x-t} = Iic x from Set.ext (fun _ => by simp)] at he
  exact he

theorem cantelli (hP : StandardizedLaw P) (hx : x ≤ 0) :
    closedCDF P x * (1+x^2) ≤ 1 := by
  have he := integrate (x := x) (k := (1+x^2)^2) (c := 0) (d := x^2) (e := -2*x) (f := 1)
    hP (by
      intro y
      unfold closed
      split
      next h =>
        have hh : 1+x^2 ≤ 1-x*y := by nlinarith
        nlinarith only [pow_le_pow_left₀ (by positivity) hh 2]
      next h => nlinarith only [sq_nonneg (1-x*y)])
  apply le_of_mul_le_mul_right _ (show 0 < 1+x^2 by positivity)
  linarith only [he]

end Zolotarev.One
