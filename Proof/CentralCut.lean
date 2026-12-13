module

public import Proof.SevenCut
public import Proof.Zolotarev.CentralChoice

@[expose] public section

/-!
For all n ≥ 100 it suffices to localize to a fixed neighborhood
in the standardized threshold, the signed second moment and the
moment excess. In particular we need no upper bound on n times
the excess and no information on the phase of the threshold.
-/

noncomputable section
namespace Zolotarev.Central

open SplitAt MeasureTheory Set Real BerryEsseen Match Cut Bridge Quarter

variable {P : ProbabilityMeasure ℝ} {x : ℝ} {n : ℕ}

def Window (P : ProbabilityMeasure ℝ) (x : ℝ) : Prop :=
  p P ∈ Icc (0.41865:ℝ) 0.43 ∧ excess P ≤ 0.004 ∧ |x| ≤ 0.04

lemma prediction (h : Input P) (hd : excess P ≤ 0.004) :
    variance (left (1/4) P) (right (1/4) P) (prob (1/4) P) ≤ 0.025*width (1/4) P := by
  apply h.valid.scale_variance
  have hl : gap (1/4) P^2*second (left (1/4) P) ≤ 6.04*cost P (ray (1/4))ᶜ := by
    linarith only [h.low_prediction,h.valid.cost_nonneg (ray (1/4))ᶜ]
  unfold variance
  linarith only [h.valid.cost_sum,hd,mul_le_mul_of_nonneg_left hl h.valid.neg.le,
    mul_le_mul_of_nonneg_left h.high_prediction h.valid.pos.le]

theorem fixed_cut (hn : 100 ≤ n) (hP : StandardizedLaw P) (he : 0 < excess P)
    (hw : Window P x) : HasCut P n x := by
  obtain ⟨hp,hd,hx⟩ := hw
  have hm := standard_iff.mp hP
  have h : Input P := ⟨hP,⟨hm,⟨hp.1,by linarith [hp.2]⟩⟩,by linarith⟩
  have hl : prob (1/4) P ∈ Icc (0.41:ℝ) 0.44 := by
    obtain ⟨a,b⟩ := h.near.mass_cost
    change 0.68*(p P-prob (1/4) P) ≤ p P*excess P at a
    change prob (1/4) P - p P ≤ 2.4*excess P at b
    exact ⟨by linarith only [hp.1,a,mul_le_mul_of_nonneg_left hd hm.p_pos.le],
      by linarith only [hp.2,b,hd]⟩
  have hv := h.valid.variance_pos he
  obtain ⟨d,hgood,hf⟩ := LocalRow.Central.select hn hl h.valid.total hv (prediction h hd) hx
  apply h.valid.realize hv hgood
  simpa only [div_eq_mul_inv,one_mul] using hf

theorem strict_on_window (hn : 100 ≤ n) (hs : 99/100 ≤ normalScale * CQ n)
    (hP : StandardizedLaw P) (he : 0 < excess P) (hw : Window P x) :
    √n*(closedCDF (normalizedSumLaw P n) x - gaussianCDF x) < CQ n*thirdAbsoluteMoment P :=
  (fixed_cut hn hP he hw).strict hs

theorem equality (hn : 100 ≤ n) (hs : 99/100 ≤ normalScale * CQ n)
    (locate : ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P → ∀ x : ℝ,
      Beats P n x → Window P x) : optimalConstant n = CQ n := by
  apply equality_of_no_beats (by omega)
  intro P hP x hb
  exact hb.not_ge (strict_on_window hn hs hP (hb.excess_pos hP) (locate P hP x hb)).le

end Zolotarev.Central
