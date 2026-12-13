module

public import Proof.SchulzPressure

@[expose] public section

/-! Convexity of the depressed cubic gives the linearized comparison.
Multiplication by t³ removes the singular coefficient at the origin. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}
variable {t u : ℝ}

def W (p : ℝ) := j.G p-j.A-j.c*j.t p
def drive (p : ℝ) := 1/j.t p^2-j.t p*j.P (j.xi p)-j.c
def barrier (p : ℝ) := j.t p^3*(j.W p-j.corr (j.t p))

lemma linear_cubic (ht : 0 < t) (hu : 0 ≤ u) :
    (1/t^2-t*j.P (u-j.r/3)-j.c)/t+j.D t/t^2*(u-1/t-j.c*t) ≤
      -(j.g+j.c^2*t*(j.c*t^2-1)) := by
  let a := 1/t+j.c*t
  have hc := j.cp
  have ha : 0 < a := by unfold a;positivity
  have he : (1/t^2-t*j.P (u-j.r/3)-j.c)/t+j.D t/t^2*(u-1/t-j.c*t) =
      -(j.g+j.c^2*t*(j.c*t^2-1))-(u-a)^2*(u+2*a) := by
    rw [j.translate,D]
    unfold a
    field_simp
    ring
  rw [he]
  exact sub_le_self _ (by positivity)

lemma linear (hp : p ∈ Ioo j.s 1) : j.drive p/j.t p+j.D (j.t p)/j.t p^2*j.W p ≤
    j.grad (j.t p)/j.t p+j.D (j.t p)/j.t p^2*j.corr (j.t p) := by
  have he : 0 ≤ j.xi p+j.r/3 := by
    rw [r]
    linarith only [j.xi_floor hp,j.sp,j.wp]
  have hh := j.linear_cubic (j.tp hp) he
  rw [add_sub_cancel_right] at hh
  have hw : j.W p = j.xi p+j.r/3-1/j.t p-j.c*j.t p := by
    rw [W,G,A,r]
    linarith only [j.sum]
  rw [hw,drive]
  exact hh.trans (j.pressure (j.tp hp))

lemma W_deriv (hp : p ∈ Ioo j.s 1) : HasDerivAt j.W (j.speed p*j.drive p) p := by
  convert ((j.G_deriv hp).sub_const j.A).sub ((j.t_deriv hp).const_mul j.c) using 1
  · rfl
  · unfold drive;ring

lemma barrier_deriv (hp : p ∈ Ioo j.s 1) :
    HasDerivAt j.barrier (j.speed p*j.t p^2*
      (3*(j.W p-j.corr (j.t p))+j.t p*(j.drive p-j.grad (j.t p)))) p := by
  have he := (j.corr_deriv (j.t p)).comp p (j.t_deriv hp)
  convert ((j.t_deriv hp).pow 3).mul ((j.W_deriv hp).sub he) using 1
  · rfl
  · simp only [Pi.sub_apply,Function.comp_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub]
    ring

lemma barrier_sign (hp : p ∈ Ioo j.s 1) (hh : 0 < j.barrier p) :
    deriv j.barrier p ≤ 0 := by
  have ht := j.tp hp
  have hs : 0 < j.W p-j.corr (j.t p) :=
    pos_of_mul_pos_right hh (pow_pos ht _).le
  have hc := j.cp
  have hd : 3 ≤ j.D (j.t p) := by unfold D; nlinarith only [mul_nonneg hc.le (sq_nonneg (j.t p)),sq_nonneg (j.c*j.t p^2)]
  have he := j.linear hp
  field_simp at he
  rw [(j.barrier_deriv hp).deriv]
  apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (j.speed_pos hp).le (sq_nonneg _))
  linarith only [he,mul_le_mul_of_nonneg_right hd hs.le]

end Jump
end Zolotarev.Schulz
