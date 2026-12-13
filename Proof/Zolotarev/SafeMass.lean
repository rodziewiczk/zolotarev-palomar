module

public import Proof.Zolotarev.Overshoot

@[expose] public section

/-!
One-sided Chebyshev bound with a non-strict good event.
Allowing equality handles zero variance without taking limits.
-/

noncomputable section
namespace Zolotarev.Cut

open MeasureTheory Set

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {c K : ℝ}

theorem one_side {e : ℝ} (he : e^2=1) (hc : 0 ≤ c) (hK : 1 ≤ K)
    (hi : Integrable (fun u => u^2) ν) (hm : (∫ u, u ∂ν) = 0)
    (hs : second ν ≤ (K-1)*c^2) : 1 ≤ K*ν.real {u | e*u ≤ c} := by
  let S := {u : ℝ | e*u ≤ c}
  have hS : MeasurableSet S := measurableSet_le
    (measurable_const.mul measurable_id) measurable_const
  have hp := integral_indicator_one (μ := ν) hS
  have hh : Integrable (S.indicator (1 : ℝ → ℝ)) ν := (integrable_const 1).indicator hS
  have hK' : 0 < K := by linarith
  rcases hc.eq_or_lt with h₀|hc
  · have hz : (∫ u, u^2 ∂ν) = 0 := by
      unfold second at hs
      exact le_antisymm (by rw [← h₀] at hs; simpa using hs)
        (integral_nonneg (fun _ => sq_nonneg _))
    have ha := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall (fun u => sq_nonneg u)) hi).mp hz
    have hg : S.indicator (1 : ℝ → ℝ) =ᵐ[ν] fun _ => 1 := by
      filter_upwards [ha] with u hu
      have hu' : u = 0 := sq_eq_zero_iff.mp hu
      have hs' : u ∈ S := by simp [S,hu',← h₀]
      exact indicator_of_mem hs' _
    change 1 ≤ K*ν.real S
    rw [← hp,integral_congr_ae hg]
    simpa
  let z := (K-1)*c
  have hu (u : ℝ) : (K*c)^2*(1-S.indicator (1:ℝ → ℝ) u) ≤
      u^2+(2*e*z)*u+z^2 := by
    have heq : u^2+(2*e*z)*u+z^2 = (e*u+z)^2 := by
      linear_combination -(u^2)*he
    rw [heq]
    by_cases h : u ∈ S
    · rw [indicator_of_mem h]
      simpa using sq_nonneg (e*u+z)
    rw [indicator_of_notMem h,sub_zero,mul_one]
    apply pow_le_pow_left₀ (by positivity)
    change ¬ e*u ≤ c at h
    unfold z
    linarith
  have hj : Integrable (fun u => u) ν :=
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hi).integrable
      (by norm_num)
  have hg : Integrable (fun u => u^2+(2*e*z)*u) ν := hi.add (hj.const_mul _)
  have hx : Integrable (fun u => 1-S.indicator (1:ℝ → ℝ) u) ν := (integrable_const _).sub hh
  have hl := integral_mono (hx.const_mul ((K*c)^2)) (hg.add (integrable_const (z^2))) hu
  simp only [Pi.add_apply] at hl
  rw [integral_const_mul,integral_sub (integrable_const _) hh,integral_add hg (integrable_const _),
    integral_add hi (hj.const_mul _),integral_const_mul,hm,hp] at hl
  simp only [integral_const,probReal_univ,one_smul,mul_zero,add_zero] at hl
  change 1 ≤ K*ν.real S
  unfold z at hl
  unfold second at hs
  apply le_of_mul_le_mul_left _ (show 0 < K*c^2 by positivity)
  linarith

theorem upper_mass (hc : 0 ≤ c) (hK : 1 ≤ K)
    (hi : Integrable (fun u => u^2) ν) (hm : (∫ u, u ∂ν) = 0)
    (hs : second ν ≤ (K-1)*c^2) : 1 ≤ K*ν.real (Iic c) := by
  change 1 ≤ K*ν.real {u | u ≤ c}
  simpa only [one_mul] using one_side (e := 1) (by norm_num) hc hK hi hm hs

theorem lower_mass (hc : 0 ≤ c) (hK : 1 ≤ K)
    (hi : Integrable (fun u => u^2) ν) (hm : (∫ u, u ∂ν) = 0)
    (hs : second ν ≤ (K-1)*c^2) : 1 ≤ K*ν.real (Ici (-c)) := by
  change 1 ≤ K*ν.real {u | -c ≤ u}
  simpa only [neg_one_mul,neg_le] using one_side (e := -1) (by norm_num) hc hK hi hm hs

end Zolotarev.Cut
