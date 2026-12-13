module

public import Proof.FamilyChoice
public import Proof.ScaleRow
public import Proof.SevenCut

@[expose] public section

/-! A common local argument for all n ≥ 8. The window uses the raw
threshold H of the unnormalised sum. -/

noncomputable section
namespace Zolotarev.Family

open MeasureTheory Set Real BerryEsseen Match Cut Bridge SplitAt

variable {P : ProbabilityMeasure ℝ} {x : ℝ} {n : ℕ}

theorem fixed_cut (hn : 8 ≤ n) (hP : StandardizedLaw P) (he : 0 < excess P)
    (hw : Window P (x*√n)) : HasCut P n x := by
  have hm := standard_iff.mp hP
  have h : Six.Zone P := ⟨hm,hw.1⟩
  have hp := (masses h hw).1
  have v : Valid 0.30 P :=
    ⟨hP,by norm_num,by linarith [hp.1],by linarith [hp.2]⟩
  have hv := v.variance_pos he
  obtain ⟨hl,hu⟩ := raw_position hm hw
  obtain ⟨d,hd,hf⟩ := select (control h hw v) v.total hv hl hu
  obtain ⟨e,a,ha,ht⟩ := LocalRow.enlarge_to hd hf hn
  exact v.realize hv ha ht

theorem equality (hn : 8 ≤ n) (hc : 0.4 ≤ CQ n)
    (locate : ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P → ∀ x : ℝ,
      Beats P n x → Window P (x*√n)) : optimalConstant n = CQ n := by
  have hs : 99/100 ≤ normalScale * CQ n := by
    have he := mul_le_mul normalScale_window.1 hc (by norm_num) normalScale_pos.le
    linarith only [he]
  apply equality_of_no_beats (by omega)
  intro P hP x hb
  exact hb.not_ge ((fixed_cut hn hP (hb.excess_pos hP) (locate P hP x hb)).strict hs).le

end Zolotarev.Family
