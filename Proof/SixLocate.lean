module

public import Proof.SevenThreshold
public import Proof.SixMeshCover
public import Proof.SixAllowance
public import Proof.SixPrices

@[expose] public section

/-! No lattice phase estimate is needed. The two sloping sides are affine in
the negative second moment itself. -/

noncomputable section
namespace Zolotarev.Six

open MeasureTheory Set Real BerryEsseen Match Bridge Phase Seven.Direct
open Seven.Comparison (sampleSize)
open Grid (atSix)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {x t H u : ℝ} {b : Bool}

def Window (μ : Measure ℝ) (H : ℝ) : Prop :=
  p μ ∈ Icc (0.378:ℝ) 0.451 ∧ H*r μ ∈ Icc (-0.46:ℝ) 0 ∧ excess μ ≤ 0.012 ∧
  excess μ ≤ 0.68*(p μ-0.378) ∧ excess μ ≤ 0.68*(0.452-p μ)

lemma actual_six (hm : Standard μ) (hp : Seven.Wide μ) (H : ℝ) :
    6*Small.room 3 lowConstant μ H ≤ 6*√6*net atSix (p μ) (position atSix μ H) := by
  have hq : quadratic atSix (p μ) = penalty (p μ) := by
    norm_num [quadratic,atSix,Grid.output,penalty]
    ring
  have ha := allowance_net hm hp
  rw [← hq] at ha
  have hh := actual_at atSix 3 rfl hm H (c := lowConstant)
    (by simpa only [show atSix.n = 6 from rfl,Nat.cast_ofNat] using ha)
  simpa only [show atSix.n = 6 from rfl,show sampleSize 3 = 6 from rfl,Nat.cast_ofNat,Small.room] using hh

lemma locate (hm : Standard μ) (ha : Above μ H) (hr : ρ μ ≤ 2.13) : Window μ H := by
  have hp := Seven.wide_range hm hr
  have hc : 0.40367 ≤ lowConstant := by norm_num [lowConstant]
  have hU := actual_six hm hp H
  have hh := Small.start hm ha hc hr prices
  have hu : 0 ≤ Small.room 3 lowConstant μ H :=
    (mul_nonneg (by norm_num) hm.excess_nonneg).trans hh
  have hv := nonneg_of_mul_nonneg_right ((mul_nonneg (by norm_num) hu).trans hU) (by positivity)
  have he := within_at atSix hm hp (H := H)
    ((mul_le_mul_of_nonneg_right (show 0.4 ≤ lowConstant by linarith)
      (by linarith [rho_min hm] : 0 ≤ ρ μ)).trans_lt ha)
  obtain ⟨hl,hr',hx,hy,b,hs,_⟩ :=
    Grid.locate_six (u := p μ) ⟨by linarith [hp.1],by linarith [hp.2]⟩ he hv
  have ht : 6*√(6:ℝ) ≤ 14.697 := by
    have hh : √(6:ℝ) ≤ 2.4495 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    linarith
  have hz := hU.trans (mul_le_mul_of_nonneg_right ht hv)
  norm_num [Grid.Safe,Grid.axis,Grid.sixTests] at hs hr' hx hy
  obtain ⟨s₁,s₂,s₃⟩ := hs
  have hf := Small.final_rate hm ha hc hr prices ⟨hl.le,by linarith only [hr']⟩
    (by linarith only [hz,s₁])
  norm_num [position,atSix] at hx hy
  exact ⟨⟨by linarith only [hu,hz,s₂],by linarith only [hr']⟩,
    ⟨by linarith only [hy],by linarith only [hx]⟩,by linarith only [hf,hz,s₁],
    by linarith only [hf,hz,s₂],by linarith only [hf,hz,s₃]⟩

theorem window (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P) (x : ℝ)
    (hb : Beats P 6 x) : Window P (x*√6) := by
  have ha : Above P (x*√6) := by
    simpa only [Above,lowConstant,show sampleSize 3 = 6 from rfl,Nat.cast_ofNat] using
      Small.above_raw (d := 3) hP lower6.le hb
  exact locate (standard_iff.mp hP) ha (large_excluded P hP _ ha)

end Zolotarev.Six
