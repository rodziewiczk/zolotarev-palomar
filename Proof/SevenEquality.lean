module

public import Proof.SevenDirectPhase

@[expose] public section

/-!
Sharp Berry–Esseen constant for seven i.i.d. summands.
Both sides use their original definitions. The proof uses the direct
two-variable interpolation route and the fixed cut at -1/4.
-/

noncomputable section
namespace Zolotarev.Seven.Direct

open Frequency MeasureTheory ProbabilityTheory Set Real BerryEsseen Comparison Phase Match Filter Bridge
open scoped Topology
variable {s x y t : ℝ}

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H U : ℝ}

theorem window (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P) (x : ℝ)
    (hb : Beats P 7 x) : SevenWindow P x := by
  have hm := standard_iff.mp hP
  have ha := above_of_beats hP hb
  have hρ := large_excluded P hP _ ha
  have hc := (rates hP hρ _).costs hm ha
  have hU := actual_net hm (wide_range hm hρ) (x*√7)
  obtain ⟨hl,hr,ht,ht',he⟩ := direct_bootstrap hm ha hρ hc hU
  exact ⟨⟨by linarith only [hl],by linarith only [hr]⟩,
    ⟨by linarith only [ht'],by linarith only [ht]⟩,by linarith only [he]⟩

end Zolotarev.Seven.Direct

namespace Zolotarev.Seven

theorem seven : BerryEsseen.optimalConstant 7 = Zolotarev.Bridge.CQ 7 :=
  Quarter.seven_of_window fun P hP x hb _ => Direct.window P hP x hb

end Zolotarev.Seven
