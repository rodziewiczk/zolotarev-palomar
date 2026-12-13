module

public import Proof.SevenEndpoint
public import BerryEsseen.Analysis.BinomialCentralAsymptotics

@[expose] public section

/-! A single fixed Bernoulli parameter supplies the lower comparison.
Only the leading term of the central binomial CDF is used. -/

noncomputable section
namespace Zolotarev.Central
open Set Real Filter BerryEsseen Bridge Cut
open scoped Topology

def peak : ℝ := (4-√10)/2

lemma peak_bounds : peak ∈ Ioo (0.41865:ℝ) 0.43 := by
  have he : √(10:ℝ)^2 = 10 := Real.sq_sqrt (by norm_num)
  unfold peak
  constructor <;> nlinarith [sqrt_nonneg (10:ℝ)]

lemma peak_mem : peak ∈ Ioo (0:ℝ) 1 :=
  ⟨by linarith [peak_bounds.1],by linarith [peak_bounds.2]⟩

lemma peak_pos : 0 < binaryThird peak := by
  have hp := mul_pos peak_mem.1 (sub_pos.mpr peak_mem.2)
  exact div_pos (by nlinarith [sq_nonneg (peak-1/2)]) (sqrt_pos_of_pos hp)

lemma peak_identity :
    (2-peak)/(3*√(2*π*(peak*(1-peak)))) = esseenConstant * binaryThird peak := by
  have hp := mul_pos peak_mem.1 (sub_pos.mpr peak_mem.2)
  have he : √(10:ℝ)^2 = 10 := Real.sq_sqrt (by norm_num)
  have hd : 1-2*peak*(1-peak) = 10-3*√10 := by unfold peak; linarith only [he]
  rw [esseenConstant,binaryThird,hd,Real.sqrt_mul (by positivity)]
  have hs := Real.sqrt_pos_of_pos hp
  field_simp
  unfold peak
  nlinarith only [he]

theorem eventually_lower {c : ℝ} (hc : c < esseenConstant) :
    ∀ᶠ n : ℕ in atTop, c < CQ n := by
  have ht := tendsto_sqrt_mul_binomialCDF_sub_gaussianCDF peak_mem
  rw [peak_identity] at ht
  have ha := (tendsto_order.mp ht).1 _ (mul_lt_mul_of_pos_right hc peak_pos)
  filter_upwards [ha,eventually_gt_atTop 0] with n hl hn
  have hk : ⌊(n:ℝ)*peak⌋₊ ≤ n := Nat.floor_le_of_le
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left peak_mem.2.le (Nat.cast_nonneg (α := ℝ) n))
  have hh := binary_error peak_mem n (bernoulliSumAtom peak n ⌊(n:ℝ)*peak⌋₊)
  rw [closedCDF_standardizedBernoulli_sum _ _ _ hn _ hk] at hh
  exact lt_of_mul_lt_mul_right (hl.trans_le hh) peak_pos.le

lemma esseen_gt : 0.4 < esseenConstant := by
  have h : (0.4:ℝ)*6*normalScale < 3+√10 := by
    have hh : (3.1:ℝ) ≤ √10 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith [normalScale_window.2]
  rw [esseenConstant,lt_div_iff₀ (by positivity),← mul_assoc]
  exact h

theorem eventually_scale : ∀ᶠ n : ℕ in atTop, 99/100 ≤ normalScale * CQ n := by
  filter_upwards [eventually_lower esseen_gt] with n hn
  exact le_trans (by norm_num : (99:ℝ)/100 ≤ (5/2)*0.4)
    (mul_le_mul normalScale_window.1 hn.le (by norm_num) normalScale_pos.le)

end Zolotarev.Central
