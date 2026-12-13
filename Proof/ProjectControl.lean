module

public import Proof.ProjectPredict
public import Proof.ProjectBudget

@[expose] public section

/-! The quadratic constraint simultaneously controls the group
probability and the variance within the two groups. -/
noncomputable section
namespace Zolotarev.Projection
open MeasureTheory Set Real Cut LocalRow Match BerryEsseen Bridge SplitAt
open Zolotarev.Uniform (Zone)

variable {μ ν : Measure ℝ} {s w H : ℝ} {P : ProbabilityMeasure ℝ} {x : ℝ} {n : ℕ}

lemma position (hm : Standard P) (hw : Near P H) :
    H ≤ 0 ∧ H^2 ≤ 1.9 := by
  obtain ⟨hp,hz,_⟩ := hw
  have hr : 0.234 ≤ r P^2 := by
    rw [hm.r_sq, show q P = 1-p P by linarith [hm.p_add_q]]
    nlinarith [hp.1,hp.2]
  have hs : (H*r P)^2 ≤ (2/3:ℝ)^2 := by nlinarith [hz.1,hz.2]
  rw [mul_pow] at hs
  exact ⟨nonpos_of_mul_nonpos_left hz.2 hm.r_pos,
    by linarith only [hs,mul_le_mul_of_nonneg_left hr (sq_nonneg H)]⟩

lemma masses (h : Zone P) (hw : Near P H) :
    prob 0.26 P ∈ Icc (0.379:ℝ) 0.48 ∧
    (prob 0.26 P ≤ 0.385 → excess P ≤ 0.008) ∧
    (prob 0.26 P ≤ 0.39 → excess P ≤ 0.013) := by
  obtain ⟨a,b⟩ := h.costs26.mass_cost
  change 0.656*(p P-prob 0.26 P) ≤ p P*excess P at a
  change prob 0.26 P-p P ≤ 2.88*excess P at b
  obtain ⟨hp,_,hd⟩ := hw
  have hc := h.toStandard.excess_nonneg
  have ha := mul_le_mul_of_nonneg_right hp.2 hc
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · linarith only [a,ha,hd,hc,sq_nonneg (p P-0.379)]
  · linarith only [b,hd,sq_nonneg (p P-0.436),hp.2]
  · intro hs
    linarith only [a,ha,hd,hs,sq_nonneg (p P-0.391)]
  · intro hs
    linarith only [a,ha,hd,hs,sq_nonneg (p P-0.398)]

structure Control (μ ν : Measure ℝ) (s w : ℝ) : Prop where
  range : s ∈ Icc (0.379:ℝ) 0.48
  total : variance μ ν s ≤ 0.133*w
  lower : second μ ≤ 0.038*w
  first : s ≤ 0.385 → variance μ ν s ≤ 0.083*w
  other : s ≤ 0.385 → second μ ≤ 0.0165*w
  middle : s ≤ 0.39 → second μ ≤ 0.027*w

theorem control (h : Zone P) (hw : Near P H) (v : Valid 0.26 P) :
    Control (left 0.26 P) (right 0.26 P) (prob 0.26 P) (SplitAt.width 0.26 P) := by
  obtain ⟨hp,hf,hg⟩ := masses h hw
  have hd : excess P ≤ 0.016 := by linarith [hw.2.2,sq_nonneg (p P-0.419)]
  have h₀ : 0 ≤ SplitAt.width 0.26 P := sq_nonneg _
  have hs : 0 ≤ second (left 0.26 P) := integral_nonneg fun _ => sq_nonneg _
  have hb := h.costs26.low_bound v
  have hi := mul_nonneg (sq_nonneg (gap 0.26 P)) hs
  refine ⟨hp,(h.costs26.total_bound v).trans ?_,?_,fun ha =>
    (h.costs26.total_bound v).trans ?_,fun ha => ?_,fun ha => ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith only [hd]) h₀
  · apply v.scale_variance
    linarith only [hb,hd,hi,mul_le_mul_of_nonneg_right hp.2 hi]
  · exact mul_le_mul_of_nonneg_right (by linarith only [hf ha]) h₀
  · apply v.scale_variance
    linarith only [hb,hf ha,hi,mul_le_mul_of_nonneg_right ha hi]
  · apply v.scale_variance
    linarith only [hb,hg ha,hi,mul_le_mul_of_nonneg_right ha hi]

end Zolotarev.Projection
