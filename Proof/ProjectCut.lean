module

public import Proof.ProjectControl
public import Proof.ProjectCutRows
public import Proof.ScaleRow
public import Proof.SevenCut

@[expose] public section

/-! A comparison with two-point laws using a cut at -0.26.
The projected envelope is the only remaining hypothesis. -/
noncomputable section
namespace Zolotarev.Projection
open MeasureTheory Set Real Cut LocalRow Match BerryEsseen Bridge SplitAt
open Zolotarev.Uniform (Zone)

variable {μ ν : Measure ℝ} {s w H : ℝ} {P : ProbabilityMeasure ℝ} {x : ℝ} {n : ℕ}
open LocalRow.AtProjected

theorem select (h : Control μ ν s w)
    (hw : w = s*(1-s)+variance μ ν s) (hv : 0 < variance μ ν s)
    (hh : H ≤ 0) (hh' : H^2 ≤ 1.9) :
    ∃ d : LocalRow, d.Safe 19 LocalRow.AtProjected.m ∧ d.Fits 19 μ ν s (√w*0.26) (H*√w) := by
  rcases le_total (second μ) (second ν) with h₀|h₀
  · rcases le_total s 0.385 with hu0|hl0
    · exact ⟨row0,checked0.toSafe,checked0.fit
        ⟨h.range.1,hu0⟩ hw hv hh hh' h₀ (h.first hu0)⟩
    rcases le_total s 0.399 with hu1|hl1
    · exact ⟨row1,checked1.toSafe,checked1.fit
        ⟨hl0,hu1⟩ hw hv hh hh' h₀ h.total⟩
    rcases le_total s 0.422 with hu2|hl2
    · exact ⟨row2,checked2.toSafe,checked2.fit
        ⟨hl1,hu2⟩ hw hv hh hh' h₀ h.total⟩
    rcases le_total s 0.443 with hu3|hl3
    · exact ⟨row3,checked3.toSafe,checked3.fit
        ⟨hl2,hu3⟩ hw hv hh hh' h₀ h.total⟩
    rcases le_total s 0.461 with hu4|hl4
    · exact ⟨row4,checked4.toSafe,checked4.fit
        ⟨hl3,hu4⟩ hw hv hh hh' h₀ h.total⟩
    rcases le_total s 0.474 with hu5|hl5
    · exact ⟨row5,checked5.toSafe,checked5.fit
        ⟨hl4,hu5⟩ hw hv hh hh' h₀ h.total⟩
    exact ⟨row6,checked6.toSafe,checked6.fit
        ⟨hl5,h.range.2⟩ hw hv hh hh' h₀ h.total⟩
  · rcases le_total s 0.385 with hu7|hl7
    · exact ⟨row7,checked7.toSafe,checked7.fit
        ⟨h.range.1,hu7⟩ hw hv hh hh' h₀ (h.other hu7)⟩
    rcases le_total s 0.39 with hu8|hl8
    · exact ⟨row8,checked8.toSafe,checked8.fit
        ⟨hl7,hu8⟩ hw hv hh hh' h₀ (h.middle hu8)⟩
    rcases le_total s 0.404 with hu9|hl9
    · exact ⟨row9,checked9.toSafe,checked9.fit
        ⟨hl8,hu9⟩ hw hv hh hh' h₀ h.lower⟩
    exact ⟨row10,checked10.toSafe,checked10.fit
        ⟨hl9,h.range.2⟩ hw hv hh hh' h₀ h.lower⟩

theorem fixed_cut (hn : 19 ≤ n) (hP : StandardizedLaw P) (he : 0 < excess P)
    (hw : Near P (x*√n)) : HasCut P n x := by
  have hm := standard_iff.mp hP
  have h : Zone P := ⟨hm,hw.1⟩
  have hp := (masses h hw).1
  have v : Valid 0.26 P :=
    ⟨hP,by norm_num,by linarith [hp.1],by linarith [hp.2]⟩
  have hv := v.variance_pos he
  obtain ⟨hl,hu⟩ := position hm hw
  obtain ⟨d,hd,hf⟩ := select (control h hw v) v.total hv hl hu
  obtain ⟨e,a,ha,ht⟩ := LocalRow.enlarge_to hd hf hn
  exact v.realize hv ha ht

open Zolotarev.Uniform (target_floor target_le)
open Seven.Comparison (sampleSize)

theorem equality (hn : 19 ≤ n) (h : Bound n) : optimalConstant n = CQ n := by
  have hc := (target_floor hn).trans (target_le hn)
  have hs : 99/100 ≤ normalScale * CQ n := by
    have he := mul_le_mul normalScale_window.1 hc (by norm_num) normalScale_pos.le
    linarith only [he]
  apply equality_of_no_beats (by omega)
  intro P hP x hb
  have hw : Near P (x*√n) := by
    have hd : n = sampleSize (n-3) := by unfold sampleSize;omega
    rw [hd] at hn h hb ⊢
    exact near hn h hP hb
  exact hb.not_ge ((fixed_cut hn hP (hb.excess_pos hP) hw).strict hs).le

end Zolotarev.Projection
