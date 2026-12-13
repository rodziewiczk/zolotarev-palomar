module

public import Proof.UniformControl
public import Proof.UniformCutRows
public import Proof.ScaleRow
public import Proof.SevenCut

@[expose] public section

noncomputable section
namespace Zolotarev.Uniform
open MeasureTheory Set Real Cut LocalRow LocalRow.AtUniform Match BerryEsseen Bridge SplitAt

variable {μ ν : Measure ℝ} {s w H : ℝ} {P : ProbabilityMeasure ℝ} {x : ℝ} {n : ℕ}

theorem select (h : Control μ ν s w)
    (hw : w = s*(1-s)+variance μ ν s) (hv : 0 < variance μ ν s)
    (hh : H ≤ 0) (hh' : H^2 ≤ 1.25) :
    ∃ d : LocalRow, d.Safe 19 LocalRow.AtUniform.m ∧ d.Fits 19 μ ν s (√w*0.30) (H*√w) := by
  rcases le_total (second μ) (second ν) with h₀|h₀
  · rcases le_total s 0.39 with hu0|hl0
    · refine ⟨row0,checked0.toSafe,checked0.fit
        ⟨h.range.1,hu0⟩ hw hv hh hh' h₀ h.total⟩
    rcases le_total s 0.45 with hu1|hl1
    · exact ⟨row1,checked1.toSafe,checked1.fit
        ⟨hl0,hu1⟩ hw hv hh hh' h₀ h.total⟩
    exact ⟨row2,checked2.toSafe,checked2.fit
        ⟨hl1,h.range.2⟩ hw hv hh hh' h₀ h.total⟩
  · rcases le_total s 0.42 with hu3|hl3
    · exact ⟨row3,checked3.toSafe,checked3.fit
        ⟨h.range.1,hu3⟩ hw hv hh hh' h₀ h.lower⟩
    exact ⟨row4,checked4.toSafe,checked4.fit
        ⟨hl3,h.range.2⟩ hw hv hh hh' h₀ h.lower⟩

theorem fixed_cut (hn : 19 ≤ n) (hP : StandardizedLaw P) (he : 0 < excess P)
    (hw : Window P (x*√n)) : HasCut P n x := by
  have hm := standard_iff.mp hP
  have h : Zone P := ⟨hm,hw.1⟩
  have hp := masses h hw
  have v : Valid 0.30 P :=
    ⟨hP,by norm_num,by linarith [hp.1],by linarith [hp.2]⟩
  have hv := v.variance_pos he
  obtain ⟨hl,hu⟩ := raw_position hm hw
  obtain ⟨d,hd,hf⟩ := select (control h hw v) v.total hv hl hu
  obtain ⟨e,a,ha,ht⟩ := LocalRow.enlarge_to hd hf hn
  exact v.realize hv ha ht

theorem equality_of_window (hn : 19 ≤ n) (hc : 0.4 ≤ CQ n)
    (locate : ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P → ∀ x : ℝ,
      Beats P n x → Window P (x*√n)) : optimalConstant n = CQ n := by
  have hs : 99/100 ≤ normalScale * CQ n := by
    have he := mul_le_mul normalScale_window.1 hc (by norm_num) normalScale_pos.le
    linarith only [he]
  apply equality_of_no_beats (by omega)
  intro P hP x hb
  exact hb.not_ge ((fixed_cut hn hP (hb.excess_pos hP) (locate P hP x hb)).strict hs).le

end Zolotarev.Uniform
