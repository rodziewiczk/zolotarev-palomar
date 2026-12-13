module

public import Proof.TwoLinear

@[expose] public section

noncomputable section
namespace Zolotarev.Two
open MeasureTheory Set Real BerryEsseen Bridge Cut Truncation Match

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

lemma mean_raw_sq (hm : Standard μ) (b : ℝ) :
    Eval μ (fun x => (x+b)^2) (1+b^2) := by
  have h₂ : Eval μ (fun x => x^2) 1 := ⟨hm.int_sq,hm.second⟩
  have h₁ : Eval μ (fun x => x) 0 := ⟨hm.int_id,hm.mean⟩
  have h₀ : Eval μ (fun _ => 1) 1 := Eval.one
  exact ((h₂.add (h₁.scale (2*b))).add (h₀.scale (b^2))).congr (by intro x;ring) (by ring)

lemma meanRad_upper (hm : Standard μ) (b : ℝ) : meanRad μ b ≤ R b := by
  have ho : Eval μ (fun _ => 1) 1 := Eval.one
  have hl := (shift_int hm b).scale (2*R b)
  have hr := (mean_raw_sq hm b).add (ho.scale (R b^2))
  have he := integral_mono hl.int hr.int (fun x => by
    linarith only [sq_nonneg (|x+b|-R b),sq_abs (x+b)])
  rw [hl.val,hr.val] at he
  apply le_of_mul_le_mul_left _ (rpos b)
  linarith [radius b]

lemma mean_product (hm : Standard μ) : 1 ≤ (2*m μ)*ρ μ := by
  let c := 2*m μ
  have hc : Eval μ (fun x => |x|^3) (ρ μ) := Eval.given hm.third
  have hs : Eval μ (fun x => x^2) 1 := ⟨hm.int_sq,hm.second⟩
  have hl := hs.scale (2*c)
  have hr := (hc.scale (c^2)).add (mean_abs hm)
  have he := integral_mono hl.int hr.int (fun x => by
    rw [← sq_abs x]
    linarith only [mul_nonneg (abs_nonneg x) (sq_nonneg (c*|x|-1))])
  rw [hl.val,hr.val] at he
  have hp := hm.m_pos
  apply le_of_mul_le_mul_left _ (show 0 < c by unfold c;positivity)
  unfold c at *
  linarith only [he]

lemma move_mean (hm : Standard μ) {w : ℝ} (hw : 0 ≤ w) :
    1-meanRad μ (-w) ≤ 1-2*m μ+w*√(2*(1-2*m μ)) := by
  have h₁ : Eval μ (fun x => x) 0 := ⟨hm.int_id,hm.mean⟩
  have h₂ : Eval μ (fun x => x^2) 1 := ⟨hm.int_sq,hm.second⟩
  have ho : Eval μ (fun _ => 1) 1 := Eval.one
  have ha := mean_abs hm
  let r := ∫ x, |(|x|-1)| ∂μ
  have hh : Eval μ (fun x => |(|x|-1)|) r := Eval.given (ha.int.sub ho.int).abs
  have hl := hh.scale (2*r)
  have hr := (h₂.sub (ha.scale 2)).add (ho.scale (1+r^2))
  have he := integral_mono hl.int hr.int (fun x => by
    linarith only [sq_nonneg (|(|x|-1)|-r),sq_abs (|x|-1),sq_abs x])
  rw [hl.val,hr.val] at he
  have hs : r ≤ √(2*(1-2*m μ)) := le_sqrt_of_sq_le (by linarith only [he])
  have hu := ((shift_int hm (-w)).add (h₁.scale w)).add (hh.scale w)
  have hx := integral_mono ha.int hu.int (fun x => by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
      linarith only [le_abs_self (x + -w),mul_le_mul_of_nonneg_left (neg_le_abs (x-1)) hw]
    rw [abs_of_nonpos h]
    linarith only [neg_le_abs (x + -w),mul_le_mul_of_nonneg_left (le_abs_self (-x-1)) hw])
  rw [ha.val,hu.val] at hx
  linarith only [hx,mul_le_mul_of_nonneg_left hs hw]

end Zolotarev.Two
