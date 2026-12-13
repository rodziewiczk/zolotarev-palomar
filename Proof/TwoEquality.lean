module

public import Proof.TwoFixed

@[expose] public section

noncomputable section
namespace Zolotarev.Two
open MeasureTheory Set Real BerryEsseen Bridge Cut Truncation Match

lemma intermediate {b : ℝ} (hb : b ∈ Icc (0.28:ℝ) 1.04) : Lower cost b := by
  intro P hP
  have hm := standard_iff.mp hP
  rcases le_total (1/2) (mass P b) with hp|hp
  · exact right hm hb hp
  have h := Cubic.mass_pos hm (show 0 < b by linarith [hb.1])
  rcases le_total (Cubic.affine b (mass P b)) 2.2 with hx|hx
  · exact (Cubic.affine_value hb h hp hx).trans (Cubic.compare hm (Cubic.good_affine hb h hp hx))
  exact (Cubic.fixed_value hb _).trans (Cubic.compare hm (Cubic.good_fixed hb h hp hx))

theorem all_thresholds (b : ℝ) : Lower cost b := by
  rcases le_total b 0 with h|h
  · exact negative h
  rcases le_total b 0.28 with hl|hl
  · exact central ⟨h,hl⟩
  rcases le_total b 1.04 with hu|hu
  · exact intermediate ⟨hl,hu⟩
  exact far hu

theorem two : BerryEsseen.optimalConstant 2 = Zolotarev.Bridge.CQ 2 :=
  equality_of_tests cost_CQ all_thresholds

end Zolotarev.Two
