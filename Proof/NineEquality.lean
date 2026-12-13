module

public import Proof.NineLocate
public import Proof.NineChoice
public import Proof.SevenCut

@[expose] public section

/-! The exact Berry–Esseen constant for nine summands. -/

noncomputable section
namespace Zolotarev.Nine

open MeasureTheory Set Real BerryEsseen Match Cut Bridge SplitAt

variable {P : ProbabilityMeasure ℝ} {x : ℝ}

theorem fixed_cut (hP : StandardizedLaw P) (he : 0 < excess P) (hw : Window P (x*√9)) :
    HasCut P 9 x := by
  have hm := standard_iff.mp hP
  have h : Zone P := ⟨hm,hw.1.1,by linarith [hw.1.2]⟩
  have hp := (masses h hw).1
  have v : Valid 0.32 P :=
    ⟨hP,by norm_num,by linarith [hp.1],by linarith [hp.2]⟩
  have hv := v.variance_pos he
  obtain ⟨hl,hu⟩ := raw_position hm hw
  obtain ⟨d,hd,hf⟩ := select (control h hw v) v.total hv hl hu
  apply v.realize hv hd
  simpa only [Nat.cast_ofNat] using hf

theorem nine_scale : 99/100 ≤ normalScale * CQ 9 := by
  have he := mul_le_mul normalScale_window.1 lower9.le (by norm_num) normalScale_pos.le
  linarith only [he]

theorem nine : BerryEsseen.optimalConstant 9 = Zolotarev.Bridge.CQ 9 := by
  apply equality_of_no_beats (by decide)
  intro P hP x hb
  exact hb.not_ge ((fixed_cut hP (hb.excess_pos hP) (window P hP x hb)).strict nine_scale).le

end Zolotarev.Nine
