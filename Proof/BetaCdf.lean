module

public import Proof.BetaMass

@[expose] public section

/-! The imbalance of the two branches gives the central binomial CDF
relative to the mass of its jump, with no error from the normalization. -/
noncomputable section
namespace Zolotarev.Beta
open Set Real MeasureTheory Function BerryEsseen
namespace Bias
variable (b : Bias) {n k : ℕ}

lemma shift_integral (hk : k < n) (hp : (n:ℝ)*b.p = k)
    {a c : ℝ} (ha : -b.p ≤ a) (hc : c ≤ b.q) (hac : a ≤ c) :
    bernoulliSumMass b.p n k * (∫ t in Ioo a c, b.density n t) =
      ((n-1).choose k : ℝ)*(∫ s in b.p+a..b.p+c, s^k*(1-s)^(n-1-k)) := by
  rw [← intervalIntegral.integral_comp_add_left (fun s : ℝ => s^k*(1-s)^(n-1-k)) b.p,
    intervalIntegral.integral_of_le hac,integral_Ioc_eq_integral_Ioo,← integral_const_mul,
    ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo
    (fun _ ht => b.weighted hk hp (Ioo_subset_Ioo ha hc ht))

lemma sum_zero (n k : ℕ) :
    (∑ j ∈ Finset.range (k+1), bernoulliSumMass 0 n j) = 1 := by
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp [bernoulliSumMass]
  · intro j _ hj
    simp [bernoulliSumMass,zero_pow hj]

lemma central_identity (hk : k < n) (hp : (n:ℝ)*b.p = k) :
    (∑ j ∈ Finset.range (k+1), bernoulliSumMass b.p n j) - 1/2 =
      bernoulliSumMass b.p n k * (n/2*((∫ t in Ioo 0 b.q, b.density n t) -
        (∫ t in Ioo (-b.p) 0, b.density n t))) := by
  have hr := b.shift_integral hk hp b.center.1.le le_rfl b.qpos.le
  have hl := b.shift_integral hk hp le_rfl b.qpos.le b.center.1.le
  rw [add_zero,b.sum] at hr
  rw [add_neg_cancel,add_zero] at hl
  have h₀ := sum_bernoulliSumMass_eq_beta_integral hk 0
  rw [sum_zero] at h₀
  have hc : Continuous (fun t : ℝ => t^k*(1-t)^(n-1-k)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 b.p) (hc.intervalIntegrable b.p 1)] at h₀
  rw [sum_bernoulliSumMass_eq_beta_integral hk]
  linear_combination ((n:ℝ)/2)*hl - ((n:ℝ)/2)*hr - h₀/2

theorem central_cdf (hk : k < n) (hp : (n:ℝ)*b.p = k) :
    (∑ j ∈ Finset.range (k+1), bernoulliSumMass b.p n j) - 1/2 ∈
      Icc (bernoulliSumMass b.p n k*(b.main-b.loss/n)) (bernoulliSumMass b.p n k*b.main) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he := b.imbalance hn (b.density_integrable hk hp)
  have hw : 0 ≤ bernoulliSumMass b.p n k := by
    have := b.pos
    have := b.qpos
    rw [bernoulliSumMass,b.complement]
    positivity
  rw [b.central_identity hk hp]
  exact ⟨mul_le_mul_of_nonneg_left he.1 hw,mul_le_mul_of_nonneg_left he.2 hw⟩

end Bias
end Zolotarev.Beta
