module

public import Proof.ArcSelect
public import Proof.SevenCut

@[expose] public section

/-! The exact Berry–Esseen constant for four summands. -/

noncomputable section
namespace Zolotarev.Four

open MeasureTheory Set Real BerryEsseen Match Cut Bridge SplitAt

variable {P : ProbabilityMeasure ℝ} {x : ℝ}

theorem fixed_cut (hP : StandardizedLaw P) (he : 0 < excess P) (hw : Tight P (x*√4)) :
    HasCut P 4 x := by
  have hm := standard_iff.mp hP
  have h : Zone P := ⟨hm,hw.1⟩
  have hp := masses h hw
  have v : Valid 0.42 P :=
    ⟨hP,by norm_num,by linarith [hp.1],by linarith [hp.2]⟩
  have hv := v.variance_pos he
  obtain ⟨hl,hu⟩ := raw_position hm hw
  obtain ⟨d,hd,hf⟩ := select (control h hw v) v.total hv hl hu
  apply v.realize hv hd
  simpa only [Nat.cast_ofNat] using hf

theorem four_scale : 99/100 ≤ normalScale * CQ 4 := by
  have hs : (2.506:ℝ) ≤ normalScale := by
    apply le_sqrt_of_sq_le
    linarith [Real.pi_gt_d4]
  have he := mul_le_mul hs lower4.le (by norm_num) normalScale_pos.le
  linarith only [he]

theorem four : BerryEsseen.optimalConstant 4 = Zolotarev.Bridge.CQ 4 := by
  apply equality_of_no_beats (by decide)
  intro P hP x hb
  exact hb.not_ge ((fixed_cut hP (hb.excess_pos hP) (tight P hP x hb)).strict four_scale).le

end Zolotarev.Four
