module

public import Proof.TwoLinear

@[expose] public section

noncomputable section
namespace Zolotarev.Two
open MeasureTheory Set Real BerryEsseen Bridge Cut Truncation Match

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {b : ℝ}

theorem cantelli (hm : Standard μ) (hb : 0 ≤ b) :
    (1-prob μ b)*(1+2*b^2) ≤ 1 := by
  have ho : Eval μ (fun _ => 1) 1 := Eval.one
  have h₁ : Eval μ (fun x => x) 0 := ⟨hm.int_id,hm.mean⟩
  have h₂ : Eval μ (fun x => x^2) 1 := ⟨hm.int_sq,hm.second⟩
  have hsum := (h₁.prod ho).add (ho.prod h₁)
  have hsq := ((h₂.prod ho).add (ho.prod h₂)).add ((h₁.prod h₁).scale 2)
  have hr := ((hsq.scale (b^2)).sub (hsum.scale (2*b))).add (ho.prod ho)
  have hl := ((ho.prod ho).sub (Eval.given (event_int (μ := μ) b))).scale ((1+2*b^2)^2)
  have he := integral_mono hl.int hr.int (fun z => by
    unfold event Phase.closed
    split
    next h =>
      have hh : 1+2*b^2 ≤ 1-b*(z.1+z.2) := by
        linarith only [mul_nonneg hb h]
      linarith only [pow_le_pow_left₀ (by positivity) hh 2]
    next => linarith only [sq_nonneg (1-b*(z.1+z.2))])
  rw [hl.val,hr.val] at he
  apply le_of_mul_le_mul_right _ (show 0 < 1+2*b^2 by positivity)
  rw [prob]
  linarith only [he]

end Zolotarev.Two
