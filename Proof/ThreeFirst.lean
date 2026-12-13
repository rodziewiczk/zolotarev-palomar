module

public import Proof.ThreePrices
public import Proof.ThreeAllowance
public import Proof.ThreeCover
public import Proof.ShortLocate

@[expose] public section

/-! Initial restrictions before the comparison on the longer interval. -/

noncomputable section
namespace Zolotarev.Three
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Bridge Seven.Direct
open Seven.Comparison Seven.FP
open Grid (model3)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H : ℝ}

def FirstWindow (μ : Measure ℝ) (H : ℝ) :=
  p μ ∈ Icc (0.326:ℝ) 0.475 ∧ H*r μ ∈ Icc (-0.52:ℝ) 0 ∧ excess μ ≤ 0.06

lemma shape (hm : Standard μ) (hr : ρ μ ≤ 2.13) (ha : Above μ H)
    (hu : 0 ≤ Small.room 0 lowConstant μ H) :
    p μ ∈ Icc (0.326:ℝ) 0.475 ∧ H*r μ ∈ Icc (-0.52:ℝ) 0 ∧
    Small.room 0 lowConstant μ H ≤ 0.00533 := by
  have hq : quadratic model3 (p μ) = penalty (p μ) := by
    norm_num [quadratic,model3,Grid.output,penalty]
    ring
  obtain ⟨hv,hz,hg⟩ := Short.locate (m := model3) (g := Grid.test3) rfl rfl
    (by norm_num [lowConstant]) hm hr ha hu (by
      intro hp
      rw [hq]
      simpa only [show model3.n = 3 from rfl,Nat.cast_ofNat] using allowance_net hm hp) Grid.cover3
  obtain ⟨_,hr',hx,hy,_,hs,_⟩ := hg hv
  have hsqrt : √(model3.n:ℝ) ≤ 1.733 :=
    sqrt_le_iff.mpr ⟨by norm_num,by norm_num [model3]⟩
  have hU := hz.trans (mul_le_mul_of_nonneg_right hsqrt hv)
  norm_num [Grid.Safe,Grid.axis,Grid.test3] at hs hr' hx hy
  obtain ⟨s₁,s₂,_⟩ := hs
  norm_num [position,model3] at hx hy
  exact ⟨⟨by linarith only [hu,hU,s₂],by linarith only [hr']⟩,
    ⟨by linarith only [hy],by linarith only [hx]⟩,by linarith only [hU,s₁]⟩

set_option maxHeartbeats 2400000 in
lemma localize (hm : Standard μ) (hr : ρ μ ≤ 2.13) (ha : Above μ H) :
    FirstWindow μ H := by
  have hp := Seven.wide_range hm hr
  obtain ⟨hv0,hd0⟩ := first_scale hm ⟨by linarith [hp.1],by linarith [hp.2]⟩ hr
  have a0 := Short.at_rule hm ha prices (t := ⟨94,31300000000,376150000000⟩) (fee := 0.022)
    (by simp [rules]) hv0 (zone_start hm hr) hd0 (by norm_num)
    (by norm_num [val,Seven.FP.M]) (by norm_num) (by norm_num [lowConstant,Seven.FP.M])
  obtain ⟨hP,hH,hU⟩ := shape hm hr ha ((mul_nonneg (by norm_num) hm.excess_nonneg).trans a0)
  have region : Short.Region μ 0.4687 2.134 0.674 :=
    Short.region hm hP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hv1,hz1,hd1⟩ := Short.allowed hm region (u := 0.242273) (lam := 0.81)
    (b := 2.332) (y := 0.377292) (by linarith only [hU,a0])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have a1 := Short.at_rule hm ha prices (t := ⟨81,23320000000,345150000000⟩) (fee := 0.053)
    (by simp [rules]) hv1 hz1 hd1 (by norm_num)
    (by norm_num [val,Seven.FP.M]) (by norm_num) (by norm_num [lowConstant,Seven.FP.M])
  obtain ⟨hv2,hz2,hd2⟩ := Short.allowed hm region (u := 0.100567) (lam := 0.77)
    (b := 2.212) (y := 0.425871) (by linarith only [hU,a1])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have a2 := Short.at_rule hm ha prices (t := ⟨77,22120000000,319150000000⟩) (fee := 0.079)
    (by simp [rules]) hv2 hz2 hd2 (by norm_num)
    (by norm_num [val,Seven.FP.M]) (by norm_num) (by norm_num [lowConstant,Seven.FP.M])
  obtain ⟨hv3,hz3,hd3⟩ := Short.allowed hm region (u := 0.067469) (lam := 0.75)
    (b := 2.185) (y := 0.439075) (by linarith only [hU,a2])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have a3 := Short.at_rule hm ha prices (t := ⟨75,21850000000,309150000000⟩) (fee := 0.089)
    (by simp [rules]) hv3 hz3 hd3 (by norm_num)
    (by norm_num [val,Seven.FP.M]) (by norm_num) (by norm_num [lowConstant,Seven.FP.M])
  exact ⟨hP,hH,by linarith only [hU,a3]⟩

theorem first_window (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P) (x : ℝ)
    (hb : Beats P 3 x) : FirstWindow P (x*√3) := by
  have ha : Above P (x*√3) := by
    simpa only [Above,Small.Above,lowConstant,show sampleSize 0 = 3 from rfl,Nat.cast_ofNat] using
      Small.above_raw (d := 0) hP lower3.le hb
  exact localize (standard_iff.mp hP) (large_excluded P hP _ ha) ha

end Zolotarev.Three
