module

public import Proof.SchulzAngleLower
public import Proof.SchulzAngleExp

@[expose] public section

/-! A supporting line of the square at the critical skewness. All
polynomials below retain the factor (1−x)² to avoid division at x=1. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge

def centre (r : ℝ) := 1/2+r/6
def base (r x : ℝ) := centre r*h x-(r+1/3)*x+
  x/4*cross r x-(x+x^2)/24*arc r x
def reserved (r x : ℝ) := base r x/16+r^2*(1-x)^2/96

lemma support (u : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    1/2+u/6+x/4*(u-1/6)-x^2/24 ≤ κ*(1+u^2) := by
  rw [sharp]
  linarith only [mul_le_mul_of_nonneg_right κhalf.le (sq_nonneg (u-star)),
    mul_le_mul_of_nonneg_left star_lt.le hx,sq_nonneg (u-star-x/4),sq_nonneg x]

lemma base_ge {r x : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hx : x ∈ Ico (0:ℝ) 1) :
    (1-x)^2/2 ≤ base r x := by
  have ht := sub_nonneg.mpr hx.2.le
  have hs := sub_nonneg.mpr hr.2
  have hn := hx.1
  have he := hr.1
  unfold base centre arc cross h
  linarith only [show 0 ≤ r*(1-x)^2 by positivity,
    show 0 ≤ x*(1-x)^2 by positivity, show 0 ≤ x*(1-x)^3 by positivity,
    show 0 ≤ (1-r)*x*(1-x)^2 by positivity,show 0 ≤ (1-r)*x^2*(1-x)^2 by positivity,
    show 0 ≤ (1-r)*x^3*(1-x) by positivity]

lemma base_nn {r x : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hx : x ∈ Ico (0:ℝ) 1) :
    0 ≤ base r x := le_trans (by positivity) (base_ge hr hx)
lemma reserved_nn {r x : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hx : x ∈ Ico (0:ℝ) 1) :
    0 ≤ reserved r x := by
  have := base_nn hr hx
  unfold reserved
  positivity

namespace Jump
variable (j : Jump) {p x y : ℝ}

lemma base_le (hp : p ∈ Ico j.s 1) : base j.r (j.X p) ≤ d (j.X p)*j.a p := by
  have he := mul_le_mul_of_nonneg_right (support (skew p) (j.X_mem hp).1)
    (mul_pos (dp (j.X_mem hp)) (j.scale_pos hp)).le
  unfold base centre a weight
  rw [← j.scale_shape hp,← j.skew_shape hp]
  have hs := j.scale_shape hp
  have ht := j.skew_shape hp
  unfold arc at hs
  unfold cross at ht
  linarith only [he,hs,ht]

lemma reserved_le (hr : 0 ≤ j.r) (hp : p ∈ Ico j.s 1) :
    reserved j.r (j.X p) ≤ j.c*base j.r (j.X p) := by
  have he := base_ge ⟨hr,j.r_bounds.2.le⟩ (j.X_mem hp)
  rw [reserved,j.ce]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg j.r)]

end Jump
end Zolotarev.Schulz
