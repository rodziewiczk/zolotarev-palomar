module

public import Proof.ArcVerify

@[expose] public section

/-! Any violation for three observations has to lie inside the
short-sample cut window. -/

noncomputable section
namespace Zolotarev.Arc

open MeasureTheory Set Real BerryEsseen Seven.Direct Seven.Comparison
open Seven.Direct.Grid

variable {s x : ℝ} {a k : ℕ}


open Match Phase Band
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H : ℝ}

open Frequency Bridge

lemma budget3 (hm : Standard μ) (H : ℝ) (hw : Three.FirstWindow μ H) :
    Short.roomThree μ H ≤ √3 * surface three false (p μ) (position three μ H) := by
  have hh := three_price hm H (by nlinarith [hw.1.1,hw.1.2])
  have hs : √3 ≤ (1.732051:ℝ) := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hb : 0 ≤ B μ := by
    apply nonneg_of_mul_nonneg_left _ hm.r_pos
    rw [binary_identity hm]
    positivity
  have ht := mul_le_mul_of_nonneg_right
    (show √3*0.229871 ≤ 0.39815 by linarith) hb
  rw [surface,normal_actual three hm,level_short three 0 rfl hm,show three.n=3 from rfl,
    Nat.cast_ofNat,Short.roomThree,Three.lowConstant]
  change √3*(1/2+(∫ s, Short.term 3 μ H (F μ) s ∂lower)+tail 3 μ H-
    gaussianCDF (H/√3)) - 39815/100000*B μ ≤ _
  linarith only [mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg 3),ht]

theorem restrict3 (hm : Standard μ) (hw : Three.FirstWindow μ H) (ha : Three.Above μ H) :
    p μ ∈ Icc (0.41:ℝ) 0.45 ∧ H*r μ ∈ Icc (-0.40:ℝ) 0 ∧ excess μ ≤ 0.01 := by
  have hh := (Short.three_cost hm hw ha).trans (budget3 hm H hw)
  have hz := nonneg_of_mul_nonneg_right
    ((mul_nonneg (by norm_num) hm.excess_nonneg).trans hh) (by positivity)
  have hu : position three μ H = 3*p μ+H*r μ := by
    rw [position,show three.n = 3 from rfl,Nat.cast_ofNat]
  have hw' := three_real (u := p μ) (t := position three μ H)
    ⟨by linarith [hw.1.1],hw.1.2⟩
    ⟨by linarith [hw.1.1,hw.2.1.1],by linarith [hw.1.2,hw.2.1.2]⟩ hz
  have hs : √3 ≤ (1.732051:ℝ) := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have he := mul_le_mul hs hw'.2.2.le hz (by norm_num)
  exact ⟨hw'.1,⟨by linarith [hw'.2.1],hw.2.1.2⟩,by linarith only [hh,he]⟩

end Zolotarev.Arc

namespace Zolotarev.Three
open MeasureTheory Match Bridge Phase Set Real BerryEsseen Seven.Comparison

theorem window (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P) (x : ℝ)
    (hb : Beats P 3 x) :
    p P ∈ Icc (0.41:ℝ) 0.45 ∧ (x*√3)*r P ∈ Icc (-0.40:ℝ) 0 ∧ excess P ≤ 0.01 := by
  refine Arc.restrict3 (standard_iff.mp hP) (first_window P hP x hb) ?_
  simpa only [Above,Small.Above,lowConstant,show sampleSize 0 = 3 from rfl,Nat.cast_ofNat] using
    Small.above_raw (d := 0) hP lower3.le hb

end Zolotarev.Three
