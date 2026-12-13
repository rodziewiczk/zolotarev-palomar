module

public import Proof.ThreePredict
public import Proof.FourPredict
public import Proof.ArcTight

@[expose] public section

/-! Conditional variance budgets after relabelling. The fourfold
window needs the extra tilted bound at its lower edge. -/

noncomputable section
namespace Zolotarev
open MeasureTheory Set Real Match SplitAt Cut BerryEsseen Bridge

variable {P : ProbabilityMeasure ℝ} {H : ℝ}

namespace Three

lemma raw_position (hm : Standard P) (hw : Tight P H) :
    H ≤ 0 ∧ H^2 ≤ 0.581 := by
  obtain ⟨hp,hz,_⟩ := hw
  have hr : 0.2425 ≤ r P^2 := by
    rw [hm.r_sq, show q P = 1-p P by linarith [hm.p_add_q]]
    nlinarith [hp.1,hp.2]
  have hs : (H*r P)^2 ≤ (0.375:ℝ)^2 := by nlinarith [hz.1,hz.2]
  rw [mul_pow] at hs
  exact ⟨nonpos_of_mul_nonpos_left hz.2 hm.r_pos,
    by linarith only [hs,mul_le_mul_of_nonneg_left hr (sq_nonneg H)]⟩

lemma masses (h : Zone P) (hw : Tight P H) :
    prob 0.28 P ∈ Icc (0.4085:ℝ) 0.46 := by
  obtain ⟨a,b⟩ := h.costs.mass_cost
  change 0.697*(p P-prob 0.28 P) ≤ p P*excess P at a
  change prob 0.28 P-p P ≤ 2.64*excess P at b
  obtain ⟨hp,_,hd,he⟩ := hw
  have ha := mul_le_mul_of_nonneg_right hp.2 h.toStandard.excess_nonneg
  constructor
  · linarith only [a,ha,hd,hp.1]
  · rcases le_or_gt (p P) 0.437 with hl|hl
    · linarith only [b,hd,hl]
    · linarith only [b,hp.2,he hl]

structure Control (μ ν : Measure ℝ) (s w : ℝ) : Prop where
  range : s ∈ Icc (0.4085:ℝ) 0.46
  total : variance μ ν s ≤ 0.056*w
  lower : second μ ≤ 0.0164*w

theorem control (h : Zone P) (hw : Tight P H) (v : Valid 0.28 P) :
    Control (left 0.28 P) (right 0.28 P) (prob 0.28 P) (width 0.28 P) := by
  have hp := masses h hw
  have hd := hw.2.2.1
  have h₀ : 0 ≤ width 0.28 P := sq_nonneg _
  have hs : 0 ≤ second (left 0.28 P) := integral_nonneg fun _ => sq_nonneg _
  have hb : 0.488700*(gap 0.28 P^2*second (left 0.28 P)) ≤ excess P := by
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [hp.2])
      (mul_nonneg (sq_nonneg _) hs)) (h.costs.low_bound v)
  refine ⟨hp,(h.costs.total_bound v).trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith only [hd]) h₀
  · apply v.scale_variance
    linarith only [hb,hd]

end Three

namespace Four

lemma raw_position (hm : Standard P) (hw : Tight P H) :
    H ≤ 0 ∧ H^2 ≤ 0.857 := by
  obtain ⟨hp,hz,_⟩ := hw
  have hr : 0.2293 ≤ r P^2 := by
    rw [hm.r_sq, show q P = 1-p P by linarith [hm.p_add_q]]
    nlinarith [hp.1,hp.2]
  have hs : (H*r P)^2 ≤ (0.443:ℝ)^2 := by nlinarith [hz.1,hz.2]
  rw [mul_pow] at hs
  exact ⟨nonpos_of_mul_nonpos_left hz.2 hm.r_pos,
    by linarith only [hs,mul_le_mul_of_nonneg_left hr (sq_nonneg H)]⟩

lemma masses (h : Zone P) (hw : Tight P H) :
    prob 0.42 P ∈ Icc (0.3558:ℝ) 0.371 := by
  obtain ⟨a,b⟩ := h.costs.mass_cost
  change 0.787*(p P-prob 0.42 P) ≤ p P*excess P at a
  change prob 0.42 P-p P ≤ 6.3*excess P at b
  obtain ⟨hp,_,hd⟩ := hw
  have ha := mul_le_mul_of_nonneg_right hp.2 h.toStandard.excess_nonneg
  constructor
  · linarith only [a,ha,hd,hp.1]
  · linarith only [b,hd,hp.2]

structure Control (μ ν : Measure ℝ) (s w : ℝ) : Prop where
  range : s ∈ Icc (0.3558:ℝ) 0.371
  total : variance μ ν s ≤ 0.0273*w
  lower : second μ ≤ 0.0015*w
  tilted : variance μ ν s ≤ 4*(s-0.3552)*w

theorem control (h : Zone P) (hw : Tight P H) (v : Valid 0.42 P) :
    Control (left 0.42 P) (right 0.42 P) (prob 0.42 P) (width 0.42 P) := by
  have hp := masses h hw
  have hd := hw.2.2
  have h₀ : 0 ≤ width 0.42 P := sq_nonneg _
  have hs : 0 ≤ second (left 0.42 P) := integral_nonneg fun _ => sq_nonneg _
  have hb : 0.877455*(gap 0.42 P^2*second (left 0.42 P)) ≤ excess P := by
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [hp.2])
      (mul_nonneg (sq_nonneg _) hs)) (h.costs.low_bound v)
  refine ⟨hp,(h.costs.total_bound v).trans ?_,?_,(h.costs.tilted_bound v).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith only [hd]) h₀
  · apply v.scale_variance
    linarith only [hb,hd]
  · exact mul_le_mul_of_nonneg_right (by linarith only [hd,hw.1.1]) h₀

end Four

end Zolotarev
