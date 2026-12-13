module

public import Proof.ArcFourReal

@[expose] public section

/-! The two real surfaces dominate the two actual Fourier
quantities for every law in the initial fourfold window. -/

noncomputable section
namespace Zolotarev.Arc

open MeasureTheory Set Real BerryEsseen Seven.Direct Seven.Comparison
open Seven.Direct.Grid

variable {s x : ℝ} {a k : ℕ}


open Match Phase Band
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H : ℝ}

open Frequency

theorem budget4 (hm : Standard μ) (H : ℝ) (hw : Four.FirstWindow μ H) (b : Bool) :
    Short.major μ H ≤ 8*surface (main b) false (p μ) (position model4 μ H) := by
  have hh : tail 4 μ H + quadratic (main b) (p μ) ≤ 0.19754*B μ := by
    have hx : (p μ-1/2)^2 ≤ 0.04 := by nlinarith [hw.1.1,hw.1.2]
    cases b
    · exact left_price hm H hx
    · exact right_price hm H hx
  have he : level (main b) false (p μ) (position model4 μ H) =
      level model4 false (p μ) (position model4 μ H) := by cases b <;> rfl
  have hn : normalAt (main b) (p μ) (position model4 μ H) =
      normalAt model4 (p μ) (position model4 μ H) := by cases b <;> rfl
  rw [major_eq hm,surface,he,hn,normal_actual model4 hm,show model4.n=4 from rfl,
    Nat.cast_ofNat,show √(4:ℝ)=2 by rw [show (4:ℝ)=2^2 by norm_num,sqrt_sq (by norm_num)]]
  linarith only [hh]

theorem budgetV (hm : Standard μ) (H : ℝ) (b : Bool) :
    Short.full μ H ≤ 8*surface (other b) true (p μ) (position model4 μ H) := by
  have hh : quadratic (other b) (p μ) ≤ 0.19754*B μ := by
    cases b
    · exact left_full hm
    · exact right_full hm
  have he : level (other b) true (p μ) (position model4 μ H) =
      level model4 true (p μ) (position model4 μ H) := by cases b <;> rfl
  have hn : normalAt (other b) (p μ) (position model4 μ H) =
      normalAt model4 (p μ) (position model4 μ H) := by cases b <;> rfl
  rw [Short.full,Band.V,surface,he,level_long hm,hn,normal_actual model4 hm,
    show model4.n=4 from rfl,Nat.cast_ofNat,show √(4:ℝ)=2 by rw [show (4:ℝ)=2^2 by norm_num,sqrt_sq (by norm_num)]]
  linarith only [hh]

lemma excludes {b : Bool} (hm : Standard μ) (hw : Four.FirstWindow μ H) {q : Test}
    (ho : out b q (p μ) (position model4 μ H)) :
    Joint.test q.low q.tau (Short.major μ H) (Short.full μ H) < 0 :=
  (Joint.monotone q.pos (budget4 hm H hw b) (budgetV hm H b)).trans_lt ho

end Zolotarev.Arc
