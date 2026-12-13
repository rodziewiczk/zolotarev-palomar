module

public import Proof.SevenThreshold
public import Proof.NinePhase
public import Proof.NineBounds
public import Proof.NineMCover
public import Proof.NineTCover
public import Proof.NineAllowance
public import Proof.NinePrices

@[expose] public section

/-! The two covers control the very same surplus, first in the second
moment variable and then in the position variable. -/

noncomputable section
namespace Zolotarev.Nine

open MeasureTheory Set Real BerryEsseen Match Bridge Phase Seven.Direct
open Seven.Comparison (sampleSize)
open Grid (model9)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {x t H u : ℝ} {b : Bool}

lemma actual_nine (hm : Standard μ) (hp : Seven.Wide μ) (H : ℝ) :
    9*Small.room 6 lowConstant μ H ≤ 9*√9*net model9 (p μ) (position model9 μ H) := by
  have hq : quadratic model9 (p μ) = penalty (p μ) := by
    norm_num [quadratic,model9,Grid.output,penalty]
    ring
  have ha := allowance_net hm hp
  rw [← hq] at ha
  have hh := actual_at model9 6 rfl hm H (c := lowConstant)
    (by simpa only [show model9.n = 9 from rfl,Nat.cast_ofNat] using ha)
  simpa only [show model9.n = 9 from rfl,show sampleSize 6 = 9 from rfl,Nat.cast_ofNat,Small.room] using hh

omit [IsProbabilityMeasure μ] in
lemma on_grid {g : Grid.Tests} (hg : g.model = model9)
    (h : Grid.Covers g 917504 5636096 0 85196800)
    (hp : Seven.Wide μ) (ht : position model9 μ H ∈ Icc (-3:ℝ) (model9.n+1))
    (hw : H*r μ ∈ Icc (-7:ℝ) 5) : Grid.Located g (p μ) (position model9 μ H) := by
  apply h
  · norm_num [Grid.point,Grid.unit]
    exact ⟨by linarith [hp.1],by linarith [hp.2]⟩
  · norm_num [Grid.time,Grid.point,Grid.unit,model9] at ht ⊢
    exact ht
  · exact Or.inr (by rw [hg,position,add_sub_cancel_left]; exact hw)

set_option maxHeartbeats 800000 in
lemma locate (hm : Standard μ) (ha : Above μ H) (hr : ρ μ ≤ 2.13) : Window μ H := by
  have hp := Seven.wide_range hm hr
  have hc : 0.40367 ≤ lowConstant := by norm_num [lowConstant]
  have hU := actual_nine hm hp H
  have hh := Small.start hm ha hc hr prices
  have hu : 0 ≤ Small.room 6 lowConstant μ H :=
    (mul_nonneg (by norm_num) hm.excess_nonneg).trans hh
  have hv := nonneg_of_mul_nonneg_right ((mul_nonneg (by norm_num) hu).trans hU) (by positivity)
  have he : 0.4*ρ μ < √(model9.n)*((iid μ model9.n).real {x | S x ≤ H}-gaussianCDF (H/√(model9.n))) :=
    (mul_le_mul_of_nonneg_right (show 0.4 ≤ lowConstant by linarith)
      (by linarith [rho_min hm] : 0 ≤ ρ μ)).trans_lt ha
  obtain ⟨ht,hw⟩ := position_range model9 hm he
  obtain ⟨hl,hr',hx,hy,_,hs,_⟩ := on_grid rfl Grid.cover9M hp ht hw hv
  obtain ⟨_,_,_,_,_,hs',_⟩ := on_grid rfl Grid.cover9T hp ht hw hv
  have hz := hU.trans (mul_le_mul_of_nonneg_right (show 9*√(9:ℝ) ≤ 27 by
    have hh : √(9:ℝ) ≤ 3 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    linarith) hv)
  norm_num [Grid.Safe,Grid.axis,Grid.test9M,Grid.test9T] at hs hs' hr' hx hy
  obtain ⟨s₁,s₂,_⟩ := hs
  obtain ⟨_,s₃,s₄⟩ := hs'
  have hf := Small.final_rate hm ha hc hr prices ⟨hl.le,by linarith only [hr']⟩
    (by linarith only [hz,s₁])
  norm_num [position,model9] at hx hy
  have hP : p μ ∈ Icc (0.367:ℝ) 0.463 := ⟨by linarith only [hu,hz,s₂],by linarith only [hr']⟩
  have hH : H*r μ ∈ Icc (-0.525:ℝ) 0 := ⟨by linarith only [hy],by linarith only [hx]⟩
  have hF := to_phase hm ha hP (by linarith only [hf,hz,s₁]) hH
  have hR : surplus μ H = 9*Small.room 6 lowConstant μ H := by
    simp only [surplus,Small.room,show sampleSize 6 = 9 from rfl,Nat.cast_ofNat]
  have hT : position model9 μ H = 9*p μ+H*r μ := by norm_num [position,model9]
  rw [← hR] at hz
  rw [hT] at hz s₁ s₃ s₄
  obtain ⟨hN,hp'⟩ := localize hF (by linarith [hm.excess_nonneg])
    (by linarith only [hz,s₁]) (by linarith only [hz,s₃]) (by linarith only [hz,s₄])
  rw [hR,← hT] at hz
  exact ⟨⟨hP.1,by linarith only [hp',hH.1]⟩,hH,by linarith only [hN],
    by linarith only [hf,hz,s₂]⟩

theorem window (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P) (x : ℝ)
    (hb : Beats P 9 x) : Window P (x*√9) := by
  have ha : Above P (x*√9) := by
    simpa only [Above,Small.Above,lowConstant,show sampleSize 6 = 9 from rfl,Nat.cast_ofNat] using
      Small.above_raw (d := 6) hP lower9.le hb
  exact locate (standard_iff.mp hP) ha (large_excluded P hP _ ha)

end Zolotarev.Nine
