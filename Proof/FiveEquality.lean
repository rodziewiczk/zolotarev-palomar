module

public import Proof.SevenThreshold
public import Proof.FiveMeshCover
public import Proof.FiveLocate
public import Proof.FiveAllowance

@[expose] public section

/-! Sharp Berry–Esseen constant for five independent identically distributed
summands. The affine localization and the fixed cut use the same physical
threshold. There is no auxiliary projection. -/

noncomputable section
namespace Zolotarev.Five
open MeasureTheory Set Real BerryEsseen Match Bridge Phase Seven.Direct

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {x t H u : ℝ} {b : Bool}

lemma safe_five (h : Grid.Safe Grid.fiveTests b x t) : Safe b x t := by
  cases b <;> norm_num [Grid.Safe,Grid.fiveTests,Safe,slope,level] at h ⊢ <;>
    exact ⟨by linarith [h.1],by linarith [h.2.1],by linarith [h.2.2]⟩

lemma grid_window (hp : u ∈ band) (ht : t ∈ Icc (-3:ℝ) 10) (hn : 0 ≤ net atFive u t) :
    Located u t (net atFive u t) := by
  obtain ⟨ha,hb,hc,hd,b,hs,hh⟩ := Grid.locate_five hp ht hn
  norm_num [Grid.fiveTests,atFive] at hb hc hd hh
  refine ⟨ha,by linarith only [hb],sub_pos.mpr hc,by linarith only [hd],b,safe_five hs,?_⟩
  intro he
  obtain ⟨hl,hr⟩ := hh he
  exact ⟨by linarith only [hl],by linarith only [hr]⟩

lemma actual_five (hm : Standard μ) (hp : Seven.Wide μ) (H : ℝ) :
    surplus μ H ≤ 5*√5*net atFive (p μ) (location μ H) := by
  have hq : quadratic atFive (p μ) = penalty (p μ) := by
    norm_num [quadratic,atFive,Grid.output,penalty]
    ring
  have ha := allowance_net hm hp
  rw [← hq] at ha
  have hh := actual_at atFive 2 rfl hm H (c := lowConstant)
    (by simpa only [show atFive.n = 5 from rfl,Nat.cast_ofNat] using ha)
  simpa only [show atFive.n = 5 from rfl,Nat.cast_ofNat,position,location,surplus] using hh

lemma within_five (hm : Standard μ) (ha : Above μ H) (hp : Seven.Wide μ) :
    location μ H ∈ Icc (-3:ℝ) 10 := by
  have h : 0.4*ρ μ < √5*((iid μ 5).real {x | S x ≤ H}-gaussianCDF (H/√5)) := by
    rw [Above,lowConstant] at ha
    linarith only [ha,rho_min hm]
  have hh := within_at atFive hm hp (H := H)
    (by simpa only [show atFive.n = 5 from rfl,Nat.cast_ofNat] using! h)
  simpa only [position,location,show atFive.n = 5 from rfl,Nat.cast_ofNat] using hh

theorem window (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P) (x : ℝ)
    (hb : Beats P 5 x) : Window P x := by
  have hm := standard_iff.mp hP
  have ha := above_of_beats hP hb
  have hr := large_excluded P hP _ ha
  have hp := Seven.wide_range hm hr
  have hU := actual_five hm hp (x*√5)
  have he := first_rate hm ha hr
  have hn := (mul_nonneg (start_pos _).le (mul_nonneg (by norm_num) hm.excess_nonneg)).trans he
  have hv := nonneg_of_mul_nonneg_right (hn.trans hU) (by positivity)
  have hs : 5*√(5:ℝ) ≤ 11.181 := by
    have hh : √(5:ℝ) ≤ 2.2361 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    linarith
  have hw := grid_window (u := p P) ⟨by linarith [hp.1],by linarith [hp.2]⟩
    (within_five hm ha hp) hv
  exact localize hm ha hr hw (hU.trans (mul_le_mul_of_nonneg_right hs hv))

theorem five : BerryEsseen.optimalConstant 5 = Zolotarev.Bridge.CQ 5 :=
  five_of_window window

end Zolotarev.Five
