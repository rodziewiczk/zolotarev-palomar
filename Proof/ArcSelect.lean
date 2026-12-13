module

public import Proof.ThreeCutRows
public import Proof.FourCutRows
public import Proof.ArcControls

@[expose] public section

noncomputable section
namespace Zolotarev
open MeasureTheory Set Real Cut LocalRow

variable {μ ν : Measure ℝ} {s w H : ℝ}

namespace Three
open LocalRow.AtThree

theorem select (h : Control μ ν s w)
    (hw : w = s*(1-s)+variance μ ν s) (hv : 0 < variance μ ν s)
    (hh : H ≤ 0) (hh' : H^2 ≤ 0.581) :
    ∃ d : LocalRow, d.Safe 3 m ∧ d.Fits 3 μ ν s (√w*0.28) (H*√w) := by
  have hw' : 0 ≤ w := by nlinarith [h.range.1,h.range.2]
  rcases le_total (second μ) (second ν) with h₀|h₀
  · rcases le_total s 0.44 with hu0|hl0
    · refine ⟨row0,checked0.toSafe,checked0.fit (by norm_num [row0])
        ⟨h.range.1,hu0⟩ hw hv hh hh' h₀ h.total⟩
    rcases le_total s 0.456 with hu1|hl1
    · exact ⟨row1,checked1.toSafe,checked1.fit (by norm_num [row1])
        ⟨hl0,hu1⟩ hw hv hh hh' h₀ h.total⟩
    exact ⟨row2,checked2.toSafe,checked2.fit (by norm_num [row2])
        ⟨hl1,h.range.2⟩ hw hv hh hh' h₀ h.total⟩
  · rcases le_total s 0.417 with hu3|hl3
    · exact ⟨row3,checked3.toSafe,checked3.fit (by norm_num [row3])
        ⟨h.range.1,hu3⟩ hw hv hh hh' h₀ h.lower⟩
    exact ⟨row4,checked4.toSafe,checked4.fit (by norm_num [row4])
        ⟨hl3,h.range.2⟩ hw hv hh hh' h₀ h.lower⟩

end Three

namespace Four
open LocalRow.AtFour

theorem select (h : Control μ ν s w)
    (hw : w = s*(1-s)+variance μ ν s) (hv : 0 < variance μ ν s)
    (hh : H ≤ 0) (hh' : H^2 ≤ 0.857) :
    ∃ d : LocalRow, d.Safe 4 m ∧ d.Fits 4 μ ν s (√w*0.42) (H*√w) := by
  have hw' : 0 ≤ w := by nlinarith [h.range.1,h.range.2]
  rcases le_total (second μ) (second ν) with h₀|h₀
  · rcases le_total s 0.3605 with hu0|hl0
    · refine ⟨row0,checked0.toSafe,checked0.fit (by norm_num [row0])
        ⟨h.range.1,hu0⟩ hw hv hh hh' h₀ ?_⟩
      exact h.tilted.trans (mul_le_mul_of_nonneg_right
        (show 4*(s-0.3552) ≤ 0.0212 by linarith only [hu0]) hw')
    rcases le_total s 0.363 with hu1|hl1
    · exact ⟨row1,checked1.toSafe,checked1.fit (by norm_num [row1])
        ⟨hl0,hu1⟩ hw hv hh hh' h₀ h.total⟩
    exact ⟨row2,checked2.toSafe,checked2.fit (by norm_num [row2])
        ⟨hl1,h.range.2⟩ hw hv hh hh' h₀ h.total⟩
  · rcases le_total s 0.365 with hu3|hl3
    · exact ⟨row3,checked3.toSafe,checked3.fit (by norm_num [row3])
        ⟨h.range.1,hu3⟩ hw hv hh hh' h₀ h.lower⟩
    exact ⟨row4,checked4.toSafe,checked4.fit (by norm_num [row4])
        ⟨hl3,h.range.2⟩ hw hv hh hh' h₀ h.lower⟩

end Four

end Zolotarev
