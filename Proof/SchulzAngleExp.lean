module

public import Proof.SchulzAngleGrowth

@[expose] public section

/-! Keep the exponential of twice the logarithm exactly. The remainder
can now be bounded by its tangent. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge

def liftTerm (r x : ℝ) := 2+8*r*x*h x/3+(4*r^2+2*r)*x^2

lemma expand_extra (r x : ℝ) :
    h x^2*extra r (h x) x = 32*r*x^3*h x/3+16*r^2*x^4 := by
  have hh := hp x
  unfold extra
  field_simp

namespace Jump
variable (j : Jump) {p x y : ℝ}

lemma mr2 (hr : 0 ≤ j.r) : j.m*j.r ≤ 2*j.m-1 := by
  have hu := j.r_bounds.2.le
  linarith only [mul_le_mul_of_nonneg_right j.mr
    (show 0 ≤ 2-j.r by linarith only [hu]),mul_le_mul_of_nonneg_right hu hr]

lemma exp_pre (hr : 0 ≤ j.r) (hp : p ∈ Ico j.s 1) :
    Schulz.h (j.X p)^2*(1+8*(j.m-1/2)*j.X p^2+
      j.m*extra j.r (Schulz.h (j.X p)) (j.X p)) ≤ d (j.X p)^2*exp (j.cost p) := by
  have hh : 8*(j.m-1/2)*j.X p^2+j.m*extra j.r (Schulz.h (j.X p)) (j.X p)
      ≤ j.cost p-2*log (j.C p) := by
    unfold cost
    linarith only [mul_le_mul_of_nonneg_left (j.angle_growth hr hp) j.mp.le,
      mul_le_mul_of_nonneg_left (j.logC_angle hp)
        (show 0 ≤ 4*j.m-2 by linarith only [j.mf])]
  have he := add_one_le_exp (j.cost p-2*log (j.C p))
  apply le_trans (b := Schulz.h (j.X p)^2*exp (j.cost p-2*log (j.C p)))
  · exact mul_le_mul_of_nonneg_left (by linarith only [hh,he]) (sq_nonneg _)
  have hc := j.C_pos hp
  rw [← j.C_shape hp,exp_sub,show 2*log (j.C p) = log (j.C p^2) by rw [log_pow];norm_num,
    exp_log (pow_pos hc 2)]
  field_simp
  exact le_rfl

lemma lift_lower (hr : 0 ≤ j.r) (x : ℝ) :
    d x^2+4*j.m*x^2*liftTerm j.r x ≤
      Schulz.h x^2*(1+8*(j.m-1/2)*x^2+j.m*extra j.r (Schulz.h x) x) := by
  rw [mul_add,show Schulz.h x^2*(j.m*extra j.r (Schulz.h x) x) =
      j.m*(Schulz.h x^2*extra j.r (Schulz.h x) x) by ring,expand_extra]
  unfold liftTerm d Schulz.h
  linarith only [mul_le_mul_of_nonneg_right (j.mr2 hr) (by positivity : 0 ≤ x^4),
    mul_le_mul_of_nonneg_right j.mf (by positivity : 0 ≤ x^6)]

lemma exp_angle (hr : 0 ≤ j.r) (hp : p ∈ Ico j.s 1) :
    d (j.X p)^2+4*j.m*j.X p^2*liftTerm j.r (j.X p) ≤ d (j.X p)^2*exp (j.cost p) :=
  (j.lift_lower hr (j.X p)).trans (j.exp_pre hr hp)

lemma exp_rough (hr : 0 ≤ j.r) (hp : p ∈ Ico j.s 1) :
    1+(4+2*j.r)*j.m*j.X p^2 ≤ d (j.X p)^2*exp (j.cost p) := by
  apply le_trans _ (j.exp_angle hr hp)
  have hx := (j.X_mem hp).1
  have hm := j.mp
  unfold d liftTerm
  linarith only [mul_le_mul_of_nonneg_right (j.mr2 hr) (sq_nonneg (j.X p)),
    sq_nonneg (j.X p^2),show 0 ≤ j.m*j.r*j.X p^3*Schulz.h (j.X p) by
      have := Schulz.hp (j.X p);positivity,
    show 0 ≤ j.m*(4*j.r^2+2*j.r)*j.X p^4 by positivity]

end Jump
end Zolotarev.Schulz
