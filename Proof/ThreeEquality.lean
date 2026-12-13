module

public import Proof.ArcSelect
public import Proof.SevenCut

@[expose] public section

/-! The exact Berry–Esseen constant for three summands. -/

noncomputable section
namespace Zolotarev.Three

open MeasureTheory Set Real BerryEsseen Match Cut Bridge SplitAt

variable {P : ProbabilityMeasure ℝ} {x : ℝ}

theorem fixed_cut (hP : StandardizedLaw P) (he : 0 < excess P) (hw : Tight P (x*√3)) :
    HasCut P 3 x := by
  have hm := standard_iff.mp hP
  have h : Zone P := ⟨hm,hw.1⟩
  have hp := masses h hw
  have v : Valid 0.28 P :=
    ⟨hP,by norm_num,by linarith [hp.1],by linarith [hp.2]⟩
  have hv := v.variance_pos he
  obtain ⟨hl,hu⟩ := raw_position hm hw
  obtain ⟨d,hd,hf⟩ := select (control h hw v) v.total hv hl hu
  apply v.realize hv hd
  simpa only [Nat.cast_ofNat] using hf

theorem three_scale : 99/100 ≤ normalScale * CQ 3 := by
  have he := mul_le_mul normalScale_window.1 lower3.le (by norm_num) normalScale_pos.le
  linarith only [he]

theorem three : BerryEsseen.optimalConstant 3 = Zolotarev.Bridge.CQ 3 := by
  apply equality_of_no_beats (by decide)
  intro P hP x hb
  exact hb.not_ge ((fixed_cut hP (hb.excess_pos hP) (tight P hP x hb)).strict three_scale).le

end Zolotarev.Three
