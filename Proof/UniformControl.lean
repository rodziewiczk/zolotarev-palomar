module

public import Proof.UniformPredict

@[expose] public section

noncomputable section
namespace Zolotarev.Uniform
open MeasureTheory Set Real Match SplitAt Cut BerryEsseen Bridge

variable {P : ProbabilityMeasure ℝ} {H : ℝ}

def Window (μ : Measure ℝ) (H : ℝ) : Prop :=
  p μ ∈ Icc (0.376:ℝ) 0.46 ∧ H*r μ ∈ Icc (-0.54:ℝ) 0 ∧ excess μ ≤ 0.0098

lemma raw_position (hm : Standard P) (hw : Window P H) :
    H ≤ 0 ∧ H^2 ≤ 1.25 := by
  obtain ⟨hp,hz,_⟩ := hw
  have hr : 0.234 ≤ r P^2 := by
    rw [hm.r_sq, show q P = 1-p P by linarith [hm.p_add_q]]
    nlinarith [hp.1,hp.2]
  have hs : (H*r P)^2 ≤ (0.54:ℝ)^2 := by nlinarith [hz.1,hz.2]
  rw [mul_pow] at hs
  exact ⟨nonpos_of_mul_nonpos_left hz.2 hm.r_pos,
    by linarith only [hs,mul_le_mul_of_nonneg_left hr (sq_nonneg H)]⟩

lemma masses (h : Zone P) (hw : Window P H) :
    prob 0.30 P ∈ Icc (0.3705:ℝ) 0.494 := by
  obtain ⟨a,b⟩ := h.costs.mass_cost
  change 0.68*(p P-prob 0.30 P) ≤ p P*excess P at a
  change prob 0.30 P-p P ≤ 3.36*excess P at b
  obtain ⟨hp,_,hd⟩ := hw
  have ha := mul_le_mul_of_nonneg_left hd h.toStandard.p_pos.le
  constructor
  · linarith only [a,ha,hp.1]
  · linarith only [b,hd,hp.2]

structure Control (μ ν : Measure ℝ) (s w : ℝ) : Prop where
  range : s ∈ Icc (0.3705:ℝ) 0.494
  total : variance μ ν s ≤ 0.098*w
  lower : second μ ≤ 0.022*w

theorem control (h : Zone P) (hw : Window P H) (v : Valid 0.30 P) :
    Control (left 0.30 P) (right 0.30 P) (prob 0.30 P) (width 0.30 P) := by
  have hp := masses h hw
  have hd := hw.2.2
  have h₀ : 0 ≤ width 0.30 P := sq_nonneg _
  have hs : 0 ≤ second (left 0.30 P) := integral_nonneg fun _ => sq_nonneg _
  have hb : 0.4478*(gap 0.30 P^2*second (left 0.30 P)) ≤ excess P := by
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [hp.2])
      (mul_nonneg (sq_nonneg _) hs)) (h.costs.low_bound v)
  refine ⟨hp,(h.costs.total_bound v).trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith only [hd]) h₀
  · apply v.scale_variance
    linarith only [hb,hd]

end Zolotarev.Uniform
