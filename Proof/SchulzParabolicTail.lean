module

public import Proof.SchulzMills

@[expose] public section

/-! A lower quadratic for the normal tail between zero and two. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

def gap (x : ℝ) := tail x-(1-x/2)^2/2

lemma gap_deriv (x : ℝ) : HasDerivAt gap (-density x+(1-x/2)/2) x := by
  convert (tail_deriv x).sub
    (((((hasDerivAt_id' x).div_const 2).const_sub 1).pow 2).div_const 2) using 1
  · rfl
  · ring

lemma gap_second (x : ℝ) : HasDerivAt (deriv gap) (x*density x-1/4) x := by
  rw [show deriv gap = fun y => -density y+(1-y/2)/2 from funext (fun y => (gap_deriv y).deriv)]
  convert (density_deriv x).neg.add ((((hasDerivAt_id' x).div_const 2).const_sub 1).div_const 2) using 1
  ring

lemma tail_parabola {t : ℝ} (ht : t ∈ Icc (0:ℝ) 2) : (1-t/2)^2/2 ≤ tail t := by
  have hc : ConcaveOn ℝ (Icc 0 2) gap := by
    refine concaveOn_of_deriv2_nonpos (convex_Icc _ _)
      (fun x _ => (gap_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (gap_deriv x).differentiableAt.differentiableWithinAt)
      (fun x _ => (gap_second x).differentiableAt.differentiableWithinAt) ?_
    intro x _
    change deriv (deriv gap) x ≤ 0
    rw [(gap_second x).deriv]
    exact sub_nonpos.mpr (normal_curve x)
  have he := hc.2 (left_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 2))
    (right_mem_Icc.mpr (by norm_num))
    (show 0 ≤ 1-t/2 by linarith only [ht.2]) (show 0 ≤ t/2 by linarith only [ht.1]) (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  unfold gap at he
  rw [tail_zero] at he
  linarith only [he,mul_nonneg ht.1 (tail_nn 2)]

end Zolotarev.Schulz
