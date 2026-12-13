module

public import Proof.FourPrices
public import Proof.FourAllowance
public import Proof.FourCover
public import Proof.ShortLocate

@[expose] public section

/-! Initial restrictions before the comparison on the longer interval. -/

noncomputable section
namespace Zolotarev.Four
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Bridge Seven.Direct
open Seven.Comparison Seven.FP
open Grid (model4)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H : ℝ}

def FirstWindow (μ : Measure ℝ) (H : ℝ) :=
  p μ ∈ Icc (0.31:ℝ) 0.495 ∧ H*r μ ∈ Icc (-0.58:ℝ) 0 ∧ excess μ ≤ 0.11 ∧
  (p μ ≤ 0.324 → excess μ ≤ 0.09)

lemma shape (hm : Standard μ) (hr : ρ μ ≤ 2.13) (ha : Above μ H)
    (hu : 0 ≤ Small.room 1 lowConstant μ H) :
    p μ ∈ Icc (0.31:ℝ) 0.495 ∧ H*r μ ∈ Icc (-0.58:ℝ) 0 ∧
    Small.room 1 lowConstant μ H ≤ 0.0098 ∧
    Small.room 1 lowConstant μ H ≤ 0.14*(p μ-0.31) := by
  have hq : quadratic model4 (p μ) = penalty (p μ) := by
    norm_num [quadratic,model4,Grid.output,penalty]
    ring
  obtain ⟨hv,hz,hg⟩ := Short.locate (m := model4) (g := Grid.test4) rfl rfl
    (by norm_num [lowConstant]) hm hr ha hu (by
      intro hp
      rw [hq]
      simpa only [show model4.n = 4 from rfl,Nat.cast_ofNat] using allowance_net hm hp) Grid.cover4
  obtain ⟨_,hr',hx,hy,_,hs,_⟩ := hg hv
  have hsqrt : √(model4.n:ℝ) ≤ 2 :=
    sqrt_le_iff.mpr ⟨by norm_num,by norm_num [model4]⟩
  have hU := hz.trans (mul_le_mul_of_nonneg_right hsqrt hv)
  norm_num [Grid.Safe,Grid.axis,Grid.test4] at hs hr' hx hy
  obtain ⟨s₁,s₂,_⟩ := hs
  norm_num [position,model4] at hx hy
  exact ⟨⟨by linarith only [hu,hU,s₂],by linarith only [hr']⟩,
    ⟨by linarith only [hy],by linarith only [hx]⟩,by linarith only [hU,s₁],
    by linarith only [hU,s₂]⟩

set_option maxHeartbeats 2400000 in
lemma localize (hm : Standard μ) (hr : ρ μ ≤ 2.13) (ha : Above μ H) :
    FirstWindow μ H := by
  have hp := Seven.wide_range hm hr
  obtain ⟨hv0,hd0⟩ := first_scale hm ⟨by linarith [hp.1],by linarith [hp.2]⟩ hr
  have a0 := Short.at_rule hm ha prices (t := ⟨94,31300000000,382080000000⟩) (fee := 0.013)
    (by simp [rules]) hv0 (zone_start hm hr) hd0 (by norm_num)
    (by norm_num [val,Seven.FP.M]) (by norm_num) (by norm_num [lowConstant,Seven.FP.M])
  obtain ⟨hP,hH,hU,hL⟩ := shape hm hr ha ((mul_nonneg (by norm_num) hm.excess_nonneg).trans a0)
  have region : Short.Region μ 0.4624 2.163 0.69 :=
    Short.region hm hP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hv1,hz1,hd1⟩ := Short.allowed hm region (u := 0.753847) (lam := 0.93)
    (b := 2.865) (y := 0.263648) (by linarith only [hU,a0])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have a1 := Short.at_rule hm ha prices (t := ⟨93,28650000000,378880000000⟩) (fee := 0.0162)
    (by simp [rules]) hv1 hz1 hd1 (by norm_num)
    (by norm_num [val,Seven.FP.M]) (by norm_num) (by norm_num [lowConstant,Seven.FP.M])
  obtain ⟨hv2,hz2,hd2⟩ := Short.allowed hm region (u := 0.604939) (lam := 0.91)
    (b := 2.714) (y := 0.28811) (by linarith only [hU,a1])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have a2 := Short.at_rule hm ha prices (t := ⟨91,27140000000,373580000000⟩) (fee := 0.0215)
    (by simp [rules]) hv2 hz2 hd2 (by norm_num)
    (by norm_num [val,Seven.FP.M]) (by norm_num) (by norm_num [lowConstant,Seven.FP.M])
  obtain ⟨hv3,hz3,hd3⟩ := Short.allowed hm region (u := 0.455814) (lam := 0.88)
    (b := 2.584) (y := 0.317622) (by linarith only [hU,a2])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have a3 := Short.at_rule hm ha prices (t := ⟨88,25840000000,368580000000⟩) (fee := 0.0265)
    (by simp [rules]) hv3 hz3 hd3 (by norm_num)
    (by norm_num [val,Seven.FP.M]) (by norm_num) (by norm_num [lowConstant,Seven.FP.M])
  obtain ⟨hv4,hz4,hd4⟩ := Short.allowed hm region (u := 0.369812) (lam := 0.86)
    (b := 2.482) (y := 0.337564) (by linarith only [hU,a3])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have a4 := Short.at_rule hm ha prices (t := ⟨86,24820000000,361680000000⟩) (fee := 0.0334)
    (by simp [rules]) hv4 hz4 hd4 (by norm_num)
    (by norm_num [val,Seven.FP.M]) (by norm_num) (by norm_num [lowConstant,Seven.FP.M])
  obtain ⟨hv5,hz5,hd5⟩ := Short.allowed hm region (u := 0.293414) (lam := 0.83)
    (b := 2.407) (y := 0.357503) (by linarith only [hU,a4])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have a5 := Short.at_rule hm ha prices (t := ⟨83,24070000000,352080000000⟩) (fee := 0.043)
    (by simp [rules]) hv5 hz5 hd5 (by norm_num)
    (by norm_num [val,Seven.FP.M]) (by norm_num) (by norm_num [lowConstant,Seven.FP.M])
  obtain ⟨hv6,hz6,hd6⟩ := Short.allowed hm region (u := 0.227907) (lam := 0.81)
    (b := 2.348) (y := 0.376575) (by linarith only [hU,a5])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have a6 := Short.at_rule hm ha prices (t := ⟨81,23480000000,342080000000⟩) (fee := 0.053)
    (by simp [rules]) hv6 hz6 hd6 (by norm_num)
    (by norm_num [val,Seven.FP.M]) (by norm_num) (by norm_num [lowConstant,Seven.FP.M])
  obtain ⟨hv7,hz7,hd7⟩ := Short.allowed hm region (u := 0.184906) (lam := 0.79)
    (b := 2.31) (y := 0.390241) (by linarith only [hU,a6])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have a7 := Short.at_rule hm ha prices (t := ⟨79,23100000000,332080000000⟩) (fee := 0.063)
    (by simp [rules]) hv7 hz7 hd7 (by norm_num)
    (by norm_num [val,Seven.FP.M]) (by norm_num) (by norm_num [lowConstant,Seven.FP.M])
  obtain ⟨hv8,hz8,hd8⟩ := Short.allowed hm region (u := 0.155556) (lam := 0.79)
    (b := 2.286) (y := 0.400153) (by linarith only [hU,a7])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have a8 := Short.at_rule hm ha prices (t := ⟨79,22860000000,327080000000⟩) (fee := 0.068)
    (by simp [rules]) hv8 hz8 hd8 (by norm_num)
    (by norm_num [val,Seven.FP.M]) (by norm_num) (by norm_num [lowConstant,Seven.FP.M])
  obtain ⟨hv9,hz9,hd9⟩ := Short.allowed hm region (u := 0.144118) (lam := 0.78)
    (b := 2.276) (y := 0.404154) (by linarith only [hU,a8])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have a9 := Short.at_rule hm ha prices (t := ⟨78,22760000000,324080000000⟩) (fee := 0.071)
    (by simp [rules]) hv9 hz9 hd9 (by norm_num)
    (by norm_num [val,Seven.FP.M]) (by norm_num) (by norm_num [lowConstant,Seven.FP.M])
  refine ⟨hP,hH,?_,fun hp => by linarith only [hp,hL,a9]⟩
  rcases le_total (p μ) 0.365 with hp'|hp'
  · linarith only [hp',hL,a9]
  have sub : Short.Region μ 0.4814 2.078 0.635 :=
    Short.region hm (show p μ ∈ Icc (0.365:ℝ) 0.495 from ⟨hp',hP.2⟩)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hv10,hz10,hd10⟩ := Short.allowed hm sub (u := 0.139) (lam := 0.76)
    (b := 2.184) (y := 0.4225) (by linarith only [hU,a9])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have a10 := Short.at_rule hm ha prices (t := ⟨76,21840000000,305880000000⟩) (fee := 0.0892)
    (by simp [rules]) hv10 hz10 hd10 (by norm_num)
    (by norm_num [val,Seven.FP.M]) (by norm_num) (by norm_num [lowConstant,Seven.FP.M])
  linarith only [hU,a10]

theorem first_window (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P) (x : ℝ)
    (hb : Beats P 4 x) : FirstWindow P (x*√4) := by
  have ha : Above P (x*√4) := by
    simpa only [Above,Small.Above,lowConstant,show sampleSize 1 = 4 from rfl,Nat.cast_ofNat] using
      Small.above_raw (d := 1) hP lower4.le hb
  exact localize (standard_iff.mp hP) (large_excluded P hP _ ha) ha

end Zolotarev.Four
