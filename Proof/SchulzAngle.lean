module

public import Proof.SchulzCredit

@[expose] public section

/-! Half-angle coordinates rationalize both the change of variance
and the standardized skewness. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge

def d (x : ℝ) := 1-x^2
def h (x : ℝ) := 1+x^2
def arc (r x : ℝ) := h x-2*r*x
def cross (r x : ℝ) := r*h x-2*x

lemma dp {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : 0 < d x := by
  unfold d
  nlinarith only [hx.1,hx.2]
lemma hp (x : ℝ) : 0 < h x := by unfold h;positivity
lemma arc_pos {x r : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (hr : r ≤ 1) : 0 < arc r x := by
  unfold arc h
  linarith only [sq_pos_of_pos (sub_pos.mpr hx.2),mul_le_mul_of_nonneg_right hr hx.1]

namespace Jump
variable (j : Jump) {p x y : ℝ}

def X (p : ℝ) := j.Y p/(2*(j.C p+1))
lemma X_zero : j.X j.s = 0 := by simp [X,j.Y_zero]
lemma X_mem (hp : p ∈ Ico j.s 1) : j.X p ∈ Ico (0:ℝ) 1 := by
  have hc := j.C_pos hp
  have hy := j.Ynn hp
  unfold X
  exact ⟨by positivity,(div_lt_iff₀ (by positivity)).mpr (by linarith only [j.C_half hp])⟩
lemma Xp (hp : p ∈ Ioo j.s 1) : 0 < j.X p := by
  have hc := j.C_pos (Ioo_subset_Ico_self hp)
  have hy := j.Yp hp
  unfold X
  positivity
lemma d_shape (hp : p ∈ Ico j.s 1) :
    d (j.X p)*(j.C p+1) = 2 := by
  have hc := j.C_pos hp
  unfold d X
  field_simp
  linarith only [j.C_sq hp]
lemma Y_shape (hp : p ∈ Ico j.s 1) :
    d (j.X p)*j.Y p = 4*j.X p := by
  have hc := j.C_pos hp
  have he : j.Y p = 2*j.X p*(j.C p+1) := by unfold X;field_simp
  rw [he]
  linear_combination 2*j.X p*j.d_shape hp
lemma C_shape (hp : p ∈ Ico j.s 1) :
    d (j.X p)*j.C p = Zolotarev.Schulz.h (j.X p) := by
  have he := j.d_shape hp
  unfold d at he ⊢
  unfold Zolotarev.Schulz.h
  linarith only [he]
lemma scale_shape (hp : p ∈ Ico j.s 1) :
    d (j.X p)*j.scale p = arc j.r (j.X p) := by
  have he := j.C_shape hp
  unfold C at he
  unfold arc
  linear_combination he - j.r/2*j.Y_shape hp
lemma skew_shape (hp : p ∈ Ico j.s 1) :
    d (j.X p)*j.scale p*skew p = cross j.r (j.X p) := by
  unfold cross
  linear_combination d (j.X p)*j.skew_scale p + j.r*j.C_shape hp - j.Y_shape hp/2

end Jump
end Zolotarev.Schulz
