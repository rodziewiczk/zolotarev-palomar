module

public import Proof.ArcFourBudget

@[expose] public section

/-! First narrow p, then control the excess. This permits the
stronger last pair of tests with their sharper costs. -/

noncomputable section
namespace Zolotarev.Arc

open MeasureTheory Set Real BerryEsseen Seven.Direct Seven.Comparison
open Seven.Direct.Grid

variable {s x : ℝ} {a k : ℕ}


open Match Phase Band
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H : ℝ}

open Frequency Bridge

theorem restrict4 (hm : Standard μ) (hw : Four.FirstWindow μ H) (ha : Four.Above μ H) :
    p μ ∈ Icc (0.355:ℝ) 0.365 ∧ H*r μ ∈ Icc (-0.45:ℝ) 0 ∧ excess μ ≤ 0.01 := by
  have hu : position model4 μ H = 4*p μ+H*r μ := by
    rw [position,show model4.n = 4 from rfl,Nat.cast_ofNat]
  obtain ⟨b,hb⟩ := four_real hw.1 (t := position model4 μ H)
    ⟨by linarith [hw.1.1,hw.2.1.1],by linarith [hw.1.2,hw.2.1.2]⟩
  rcases hb with ho|⟨hp,hi,hb⟩
  · have hh := (Short.outer hm hw ha).test (t := 1) (x := 0)
      (by norm_num) (by norm_num) (by constructor <;> norm_num)
      (by linarith [hm.excess_nonneg]) le_rfl
    apply False.elim
    apply not_le.mpr (excludes hm hw ho)
    convert hh using 2 <;> norm_num [Test.low,Test.tau,outer,rule,Joint.floor,Joint.threshold]
  have hd : excess μ ≤ 0.055 := by
    by_contra! h
    have hh := (Short.inner_bound hm hw ha hp).test (t := 0.8) (x := 0.22)
      (by norm_num) (by norm_num) (by constructor <;> norm_num)
      (by linarith) (by norm_num)
    apply not_le.mpr (excludes hm hw hi)
    convert hh using 2 <;> norm_num [Test.low,Test.tau,inner,rule,Joint.floor,Joint.threshold]
  have hz := Short.final_bound hm hw ha hp hd
  rcases hb with ho|⟨hp',ht,hl⟩
  · have hh := hz.test (t := 1) (x := 0)
      (by norm_num) (by norm_num) (by constructor <;> norm_num)
      (by linarith [hm.excess_nonneg]) le_rfl
    apply False.elim
    apply not_le.mpr (excludes hm hw ho)
    convert hh using 2 <;> norm_num [Test.low,Test.tau,narrow,rule,Joint.floor,Joint.threshold]
  refine ⟨hp',⟨by linarith,hw.2.1.2⟩,?_⟩
  by_contra! h
  have hh := hz.test (t := 0.85) (x := 0.04)
    (by norm_num) (by norm_num) (by constructor <;> norm_num)
    (by linarith) (by norm_num)
  apply not_le.mpr (excludes hm hw hl)
  convert hh using 2 <;> norm_num [Test.low,Test.tau,last,rule,Joint.floor,Joint.threshold]

end Zolotarev.Arc

namespace Zolotarev.Four
open MeasureTheory Match Bridge Phase Set Real BerryEsseen Seven.Comparison

theorem window (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P) (x : ℝ)
    (hb : Beats P 4 x) :
    p P ∈ Icc (0.355:ℝ) 0.365 ∧ (x*√4)*r P ∈ Icc (-0.45:ℝ) 0 ∧ excess P ≤ 0.01 := by
  refine Arc.restrict4 (standard_iff.mp hP) (first_window P hP x hb) ?_
  simpa only [Above,Small.Above,lowConstant,show sampleSize 1 = 4 from rfl,Nat.cast_ofNat] using
    Small.above_raw (d := 1) hP lower4.le hb

end Zolotarev.Four
