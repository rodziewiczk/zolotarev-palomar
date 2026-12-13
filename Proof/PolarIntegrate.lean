module

public import Proof.PolarSlopes

@[expose] public section

/-! Uniform Taylor enclosures for a centered Bernoulli trial. -/
noncomputable section
namespace Zolotarev.Projection
open Real Set
variable {v y p z : ℝ}

lemma integrate_order {f g f' g' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0:ℝ) 2, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ Icc (0:ℝ) 2, HasDerivAt g (g' x) x)
    (he : f 0 = g 0) (hh : ∀ x ∈ Icc (0:ℝ) 2, f' x ≤ g' x)
    (hy : y ∈ Icc (0:ℝ) 2) : f y ≤ g y := by
  have hd {x : ℝ} (hx : x ∈ Icc (0:ℝ) 2) := (hg x hx).sub (hf x hx)
  have hm : MonotoneOn (g-f) (Icc 0 2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
      (fun x hx => (hd hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hd (interior_subset hx)).deriv]
    exact sub_nonneg.mpr (hh x (interior_subset hx))
  have hs := hm (left_mem_Icc.mpr (by norm_num)) hy hy.1
  simpa only [Pi.sub_apply,he,sub_self,sub_nonneg] using hs

theorem damping_bounds (hv : v ∈ Icc (0.13:ℝ) (1/4)) (hy : y ∈ Icc (0:ℝ) 2) :
    damping v y ∈ Icc (y^4*logPoly v (-0.000018) (y^2)) (y^4*logPoly v 0.000016 (y^2)) := by
  have hd : ∀ x ∈ Icc (0:ℝ) 2,
      HasDerivAt (damping v) (sin x/factor v x-x) x := fun _ hx => deriv_damping hv hx
  have hl (a : ℝ) : ∀ x ∈ Icc (0:ℝ) 2,
      HasDerivAt (fun r => r^4*logPoly v a (r^2)) (x*(logSlope v a (x^2)-1)) x :=
    fun x _ => log_deriv v a x
  constructor
  · exact integrate_order (hl _) hd (by simp [damping,factor])
      (fun x hx => by linarith only [(log_bounds hv hx).1]) hy
  · exact integrate_order hd (hl _) (by simp [damping,factor])
      (fun x hx => by linarith only [(log_bounds hv hx).2]) hy

lemma phase_bounds (he : v = p*(1-p)) (hv : v ∈ Icc (0.13:ℝ) (1/4))
    (hd : (1-2*p)*v ≠ 0) (hy : y ∈ Icc (0:ℝ) 2) :
    phase (1-2*p) y/((1-2*p)*v) ∈
      Icc (y^3*(1/6+y^2*argPoly v (-0.00006) (y^2)))
        (y^3*(1/6+y^2*argPoly v 0.00035 (y^2))) := by
  have hf : ∀ x ∈ Icc (0:ℝ) 2, HasDerivAt
      (fun r => phase (1-2*p) r/((1-2*p)*v)) ((1-cos x)/factor v x) x := by
    intro x hx
    convert (deriv_phase he hx).div_const ((1-2*p)*v) using 1
    rw [mul_div_assoc,mul_div_cancel_left₀ _ hd]
  have hl (a : ℝ) : ∀ x ∈ Icc (0:ℝ) 2,
      HasDerivAt (fun r => r^3*(1/6+r^2*argPoly v a (r^2))) (x^2*argSlope v a (x^2)) x :=
    fun x _ => arg_deriv v a x
  constructor
  · exact integrate_order (hl _) hf (by simp [phase]) (fun x hx => (arg_bounds hv hx).1) hy
  · exact integrate_order hf (hl _) (by simp [phase]) (fun x hx => (arg_bounds hv hx).2) hy

end Zolotarev.Projection
