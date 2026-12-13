module

public import Proof.TwoCubic

@[expose] public section

noncomputable section
namespace Zolotarev.Two
open MeasureTheory Set Real BerryEsseen Bridge Cut Truncation Match

namespace Cubic

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {b x p : ℝ}

lemma raw_eval (hm : Standard μ) (b : ℝ) :
    Eval μ (fun y => y+b) b := by
  have ho : Eval μ (fun _ => 1) 1 := Eval.one
  have hx : Eval μ (fun y => y) 0 := ⟨hm.int_id,hm.mean⟩
  exact (hx.add (ho.scale b)).congr (by intro y;ring) (by ring)

lemma mass_pos (hm : Standard μ) (hb : 0 < b) : 0 < mass μ b := by
  by_contra! h
  have he := le_antisymm h (mass_mem μ b).1
  have hs : sign b =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg
    (show 0 ≤ sign b from fun y => (sign_range b y).1) (sign_eval μ b).int).mp he
  have hu : (fun y => y+b) ≤ᵐ[μ] 0 := by
    filter_upwards [hs] with y hy
    change y+b ≤ (0:ℝ)
    change sign b y = 0 at hy
    unfold sign at hy
    split at hy
    next => norm_num at hy
    next h => exact not_lt.mp h
  exact hb.not_ge ((raw_eval hm b).val ▸ integral_nonpos_of_ae hu)

lemma Good.point (h : Good b p x) (y : ℝ) :
    b^3/4+L b p x*(y+b)+Q b p x*(y+b)^2 ≤
      |y|^3/4+2*(sign b y-p)*radial b (cutoff b p x) y := by
  rw [sign,radial]
  split
  next hy =>
    rw [abs_of_pos hy]
    have he : b^3/4+L b p x*(y+b)+Q b p x*(y+b)^2 ≤
        |y+b-b|^3/4+2*(1-p)*cutoff b p x (y+b) := by
      unfold cutoff
      rcases le_total 1 (testC b p x (y+b)/(2*p)) with hu|hu
      · rw [min_eq_left hu]
        exact h.capped hy.le
      rw [min_eq_right hu]
      exact h.uncapped hy.le
    simpa only [add_sub_cancel_right] using he
  next hy =>
    have hh := h.on_left (r := -(y+b))
    rw [abs_of_nonpos (not_lt.mp hy),abs_of_nonpos (by linarith [h.range.1] : y ≤ 0)]
    linarith only [hh]

def value (b p x : ℝ) := p^2+b^3/4+L b p x*b+Q b p x*(1+b^2)

theorem compare (hm : Standard μ) (h : Good b (mass μ b) x) :
    value b (mass μ b) x ≤ prob μ b+cost*ρ μ := by
  have ho : Eval μ (fun _ => 1) 1 := Eval.one
  have hc : Eval μ (fun y => |y|^3) (ρ μ) := Eval.given hm.third
  have ht := h.test_ok
  have hl := ((ho.scale (b^3/4)).add ((raw_eval hm b).scale (L b (mass μ b) x))).add
    ((mean_raw_sq hm b).scale (Q b (mass μ b) x))
  have hr := (hc.scale (1/4)).add (((Eval.given (ht.int_weighted μ b)).sub
    ((Eval.given (ht.int μ b)).scale (mass μ b))).scale 2)
  have he := integral_mono hl.int hr.int (fun y => by
    unfold weighted
    linarith only [h.point y])
  rw [hl.val,hr.val] at he
  unfold value
  linarith only [he,rank ht μ b,mul_le_mul_of_nonneg_right
    (show 1/4 ≤ cost by linarith [cost_min]) (show 0 ≤ ρ μ by linarith [rho_min hm])]

end Cubic

end Zolotarev.Two
