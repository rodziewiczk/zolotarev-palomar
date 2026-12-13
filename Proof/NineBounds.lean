module

public import Proof.NineMass

@[expose] public section

/-! The sloping side of the window compensates exactly for relabelling.
The second column of bounds is useful when the upper group is small. -/

noncomputable section
namespace Zolotarev.Nine

open MeasureTheory Set Real Match SplitAt Cut BerryEsseen Bridge

variable {P : ProbabilityMeasure ℝ} {H : ℝ}

def Window (μ : Measure ℝ) (H : ℝ) : Prop :=
  p μ ∈ Icc (0.367:ℝ) 0.412 ∧ H*r μ ∈ Icc (-0.525:ℝ) 0 ∧ excess μ ≤ 0.011 ∧
  excess μ ≤ 0.8*(p μ-0.367)

lemma raw_position (hm : Standard P) (hw : Window P H) :
    H ≤ 0 ∧ H^2 ≤ 1.19 := by
  obtain ⟨hp,hz,_⟩ := hw
  have hr : 0.232 ≤ r P^2 := by
    rw [hm.r_sq, show q P = 1-p P by linarith [hm.p_add_q]]
    nlinarith [hp.1,hp.2]
  have hs : (H*r P)^2 ≤ (0.525:ℝ)^2 := by nlinarith [hz.1,hz.2]
  rw [mul_pow] at hs
  exact ⟨nonpos_of_mul_nonpos_left hz.2 hm.r_pos,
    by linarith only [hs,mul_le_mul_of_nonneg_left hr (sq_nonneg H)]⟩

lemma masses (h : Zone P) (hw : Window P H) :
    prob 0.32 P ∈ Icc (0.367:ℝ) 0.453 ∧ excess P ≤ 1.52*(prob 0.32 P-0.367) := by
  obtain ⟨a,b⟩ := h.mass_cost
  change 0.70*(p P-prob 0.32 P) ≤ p P*excess P at a
  change prob 0.32 P-p P ≤ 3.71*excess P at b
  obtain ⟨hp,_,hd,hl⟩ := hw
  have hh := h.toStandard.excess_nonneg
  have ha := mul_le_mul_of_nonneg_right hp.2 hh
  exact ⟨⟨by linarith only [a,ha,hl,hh],by linarith only [b,hd,hp.2]⟩,
    by linarith only [a,ha,hl,hh]⟩

structure Control (μ ν : Measure ℝ) (s w : ℝ) : Prop where
  range : s ∈ Icc (0.367:ℝ) 0.453
  total : variance μ ν s ≤ 0.1243*w
  tilted : variance μ ν s ≤ 3.04*(s-0.367)*w
  lower : second μ ≤ 0.0192*w
  sloped : second μ ≤ 2.65*(s-0.367)*w

theorem control (h : Zone P) (hw : Window P H) (v : Valid 0.32 P) :
    Control (left 0.32 P) (right 0.32 P) (prob 0.32 P) (width 0.32 P) := by
  obtain ⟨hp,hδ⟩ := masses h hw
  obtain ⟨_,_,hd,hl⟩ := hw
  have h₀ : 0 ≤ width 0.32 P := sq_nonneg _
  have hs : 0 ≤ second (left 0.32 P) := integral_nonneg fun _ => sq_nonneg _
  have hb : 0.574*(gap 0.32 P^2*second (left 0.32 P)) ≤ excess P := by
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [hp.2])
      (mul_nonneg (sq_nonneg _) hs)) (low_bound h v)
  refine ⟨hp,(total_bound h v).trans ?_,(tilted_bound h v).trans ?_,?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith only [hd]) h₀
  · exact mul_le_mul_of_nonneg_right (by linarith only [hl,h.toStandard.excess_nonneg]) h₀
  · apply v.scale_variance
    linarith only [hb,hd]
  · apply v.scale_variance
    linarith only [hb,hδ,hp.1]

end Zolotarev.Nine
