module

public import Proof.FiveLower
public import Proof.FiveChoice

@[expose] public section

/-!
Comparison for five summands at a common threshold of -1/4. The tighter
bound on the raw displacement is used in the five scalar rows.
-/

noncomputable section
namespace Zolotarev.Five

open SplitAt MeasureTheory Set Real BerryEsseen Match Cut Bridge Quarter

variable {P : ProbabilityMeasure ℝ} {x : ℝ}

def Window (P : ProbabilityMeasure ℝ) (x : ℝ) : Prop :=
  p P ∈ Icc (0.427:ℝ) 0.462 ∧ x*√5*r P ∈ Icc (-0.36:ℝ) 0 ∧ excess P ≤ 0.0157

theorem fixed_cut (hP : StandardizedLaw P) (he : 0 < excess P) (hw : Window P x) :
    HasCut P 5 x := by
  obtain ⟨hp,hz,hd⟩ := hw
  have hm := standard_iff.mp hP
  have h : Input P :=
    ⟨hP,⟨hm,⟨by linarith [hp.1],by linarith [hp.2]⟩⟩,by linarith⟩
  have hv := h.valid.variance_pos he
  have hr : 0.24 ≤ r P^2 := by
    rw [hm.r_sq, show q P = 1-p P by linarith [hm.p_add_q]]
    nlinarith [hp.1,hp.2]
  have hs : (x*√5*r P)^2 ≤ (0.36:ℝ)^2 := by nlinarith [hz.1,hz.2]
  rw [mul_pow] at hs
  have ht : (x*√5)^2 ≤ 0.56 := by
    linarith only [hs,mul_le_mul_of_nonneg_left hr (sq_nonneg (x*√5))]
  have hl : prob (1/4) P ∈ Icc (0.417:ℝ) 0.50 := by
    obtain ⟨a,b⟩ := h.near.mass_cost
    change 0.68*(p P-prob (1/4) P) ≤ p P*excess P at a
    change prob (1/4) P - p P ≤ 2.4*excess P at b
    exact ⟨by linarith only [hp.1,a,mul_le_mul_of_nonneg_left hd hm.p_pos.le],
      by linarith only [hp.2,b,hd]⟩
  obtain ⟨d,hgood,hf⟩ := LocalRow.AtFive.select hl h.valid.total hv h.overall_bound h.low_bound
    (nonpos_of_mul_nonpos_left hz.2 hm.r_pos) ht
  apply h.valid.realize hv hgood
  simpa only [Nat.cast_ofNat,div_eq_mul_inv,one_mul] using hf

theorem strict_on_window (hP : StandardizedLaw P) (he : 0 < excess P) (hw : Window P x) :
    √5*(closedCDF (normalizedSumLaw P 5) x - gaussianCDF x) < CQ 5*thirdAbsoluteMoment P := by
  simpa only [Nat.cast_ofNat] using (fixed_cut hP he hw).strict five_scale

theorem five_of_window
    (locate : ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P → ∀ x : ℝ, Beats P 5 x → Window P x) :
    optimalConstant 5 = CQ 5 := by
  apply equality_of_no_beats (by decide)
  intro P hP x hb
  exact hb.not_ge ((fixed_cut hP (hb.excess_pos hP) (locate P hP x hb)).strict five_scale).le

end Zolotarev.Five
