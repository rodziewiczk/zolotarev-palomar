module

public import Proof.LargeMoment

@[expose] public section

noncomputable section
namespace Zolotarev.Large
open MeasureTheory Set Real Filter BerryEsseen Match Phase Frequency Bridge Seven.Smoothing

variable {l : ℝ}

lemma high_total (hl : 16 ≤ l) {H : ℝ → ℝ} (hi : IntegrableOn H (Ioc τ 1))
    (hH : ∀ s ∈ Ioo τ 1, H s ≤ high l s) :
    l*(∫ s in Ioc τ 1, H s) ≤ 1/(2*l) := by
  have hp : 0 < l := by linarith
  let f (s : ℝ) := exp (-2*(l*(1-s))^2)/(2*l^2)
  let g (s : ℝ) := 2*(1-s)*exp (-2*(l*(1-s))^2)
  have he (s : ℝ) : HasDerivAt f (g s) s := by
    have hh := ((((hasDerivAt_id' s).const_sub 1).const_mul l).pow 2).const_mul (-2)
    unfold f g
    convert hh.exp.div_const (2*l^2) using 1
    norm_num
    field_simp
  have hg : IntervalIntegrable g volume τ 1 :=
    (show Continuous g by unfold g;fun_prop).intervalIntegrable _ _
  have hx := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => he s) hg
  rw [intervalIntegral.integral_of_le split_mem.2] at hx
  have hgi := (intervalIntegrable_iff_integrableOn_Ioc_of_le split_mem.2).mp hg
  have hy : (∫ s in Ioc τ 1, H s) ≤ ∫ s in Ioc τ 1, g s := by
    rw [integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_on (hi.mono_set Ioo_subset_Ioc_self) (hgi.mono_set Ioo_subset_Ioc_self)
      measurableSet_Ioo (fun s hs => (hH s hs).trans (high_model l hs))
  rw [hx] at hy
  apply (mul_le_mul_of_nonneg_left (hy.trans (sub_le_self _ (by unfold f;positivity))) hp.le).trans
  simp only [f,sub_self,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),exp_zero]
  exact le_of_eq (by field_simp)

lemma tail_total (hl : 16 ≤ l) : l * tail l ≤ 1/(15*l) := by
  have hp : 0 < l := by linarith
  unfold tail
  have he : exp (-(2.5*l^2)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  apply (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
    (show 0 ≤ 1/(15*l^2) by positivity) he) hp.le).trans
  exact le_of_eq (by field_simp)

theorem analytic (hl : 16 ≤ l) : Estimate l := by
  intro L H hL hH h₁ h₂
  have hh : 1/(2*l) ≤ 1/32 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have he : 1/(15*l) ≤ 1/240 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith only [low_total hl hL h₁,(high_total hl hH h₂).trans hh,(tail_total hl).trans he]

theorem eventual_of_compact (grid : ∀ l ∈ Icc (0.39:ℝ) 16, Estimate l) :
    ∀ᶠ n : ℕ in atTop, optimalConstant n = CQ n := by
  apply eventual
  intro l hl
  rcases le_total l 16 with h|h
  · exact grid l ⟨hl,h⟩
  · exact analytic h

end Zolotarev.Large
