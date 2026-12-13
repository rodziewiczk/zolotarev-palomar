module

public import Proof.PolarIntegrate
public import Proof.PolarTurn

@[expose] public section

/-! Scale by the variance of the count. Both remainder coefficients
stay in fixed intervals even as the sample size increases. -/
noncomputable section
namespace Zolotarev.Projection
open Real Set
variable {v y p z : ℝ}
open Seven.Direct (phaseAt gen)

lemma log_expansion (hv : v ∈ Icc (0.13:ℝ) (1/4)) (hy : y ∈ Ioc (0:ℝ) 2) :
    ∃ a ∈ Icc (-0.000018:ℝ) 0.000016, damping v y = y^4*logPoly v a (y^2) := by
  let a := (damping v y - y^4*logPoly v 0 (y^2))/y^10
  have hp := hy.1
  have ha : damping v y = y^4*logPoly v a (y^2) := by
    unfold a logPoly
    field_simp
    ring
  obtain ⟨hl,hu⟩ := damping_bounds hv (Ioc_subset_Icc_self hy)
  rw [ha] at hl hu
  unfold logPoly at hl hu
  refine ⟨a,⟨?_,?_⟩,ha⟩ <;> apply le_of_mul_le_mul_left _ (pow_pos hp 10) <;>
    linarith only [hl,hu]

lemma phase_expansion (he : v = p*(1-p)) (hv : v ∈ Icc (0.13:ℝ) (1/4))
    (hy : y ∈ Ioc (0:ℝ) 2) :
    ∃ a ∈ Icc (-0.00006:ℝ) 0.00035,
      phase (1-2*p) y = (1-2*p)*v*(y^3*(1/6+y^2*argPoly v a (y^2))) := by
  by_cases hd : 1-2*p = 0
  · exact ⟨0,by constructor <;> norm_num,by simp [hd,phase]⟩
  have hp := hy.1
  have ht := mul_ne_zero hd (show v ≠ 0 by linarith [hv.1])
  let a := (phase (1-2*p) y/((1-2*p)*v) -
    y^3*(1/6+y^2*argPoly v 0 (y^2)))/y^9
  have ha : phase (1-2*p) y/((1-2*p)*v) = y^3*(1/6+y^2*argPoly v a (y^2)) := by
    unfold a argPoly
    generalize phase (1-2*p) y/((1-2*p)*v) = t
    field_simp
    ring
  obtain ⟨hl,hu⟩ := phase_bounds he hv ht (Ioc_subset_Icc_self hy)
  rw [ha] at hl hu
  unfold argPoly at hl hu
  refine ⟨a,⟨?_,?_⟩,by rw [← ha,mul_div_cancel₀ _ ht]⟩ <;>
    apply le_of_mul_le_mul_left _ (pow_pos hp 9) <;> linarith only [hl,hu]

lemma modulus {n : ℕ} {u a : ℝ} (hv : v ∈ Icc (0.13:ℝ) (1/4)) (hy : y ∈ Ioc (0:ℝ) 2)
    (ht : n*v*y^2 = u^2) (ha : damping v y = y^4*a) :
    √(factor v y)^n = exp (-u^2/2)*exp (-(y^2*u^2*a)) := by
  have hh := factor_pos hv.2 (Ioc_subset_Icc_self hy)
  have hc : 0 < v := by linarith [hv.1]
  rw [← exp_log (sqrt_pos.mpr hh),← exp_nat_mul,log_sqrt hh.le,← exp_add]
  congr 1
  rw [← ht]
  unfold damping at ha
  field_simp at ha
  linarith only [congrArg (fun t : ℝ => n*t) ha]

end Zolotarev.Projection
