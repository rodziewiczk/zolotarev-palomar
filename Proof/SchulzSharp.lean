module

public import Proof.SchulzShift

@[expose] public section

/-! The exact quadratic slack at the critical skewness. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge

def κ : ℝ := (3+√10)/12
def star : ℝ := √10-3

lemma κhalf : 1/2 < κ := by
  have he : (3:ℝ) < √10 := by
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  unfold κ
  linarith
lemma κpos : 0 < κ := by linarith only [κhalf]
lemma κscale : 2*κ = normalScale*esseenConstant := by
  unfold κ esseenConstant normalScale
  field_simp
  ring
lemma star_lt : star < 1/6 := by
  unfold star
  have he : √(10:ℝ) < 19/6 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith
lemma sharp (u : ℝ) : κ*(1+u^2) = 1/2+u/6+κ*(u-star)^2 := by
  unfold κ star
  linear_combination (2*u+3-√10)/12 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)
lemma sharp_le (u : ℝ) : 1/2+u/6 ≤ κ*(1+u^2) := by
  rw [sharp]
  exact le_add_of_nonneg_right (mul_nonneg κpos.le (sq_nonneg _))

lemma exp2 {u : ℝ} (hu : 0 ≤ u) : 1+u+u^2/2 ≤ exp u := by
  have he := sum_le_exp_of_nonneg hu 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  linarith only [he]

namespace Jump
variable (j : Jump) {p x y : ℝ}
def weight (p : ℝ) := (1+skew p^2)*j.scale p
def a (p : ℝ) := κ*j.weight p
def half (p : ℝ) := j.weight p/2

lemma weight_pos (hp : p ∈ Ico j.s 1) : 0 < j.weight p := by
  have := j.scale_pos hp
  unfold weight
  positivity
lemma a_pos (hp : p ∈ Ico j.s 1) : 0 < j.a p := mul_pos κpos (j.weight_pos hp)
lemma half_lt (hp : p ∈ Ico j.s 1) : j.half p < j.a p := by
  unfold half a
  linarith only [mul_lt_mul_of_pos_right κhalf (j.weight_pos hp)]


end Jump
end Zolotarev.Schulz
