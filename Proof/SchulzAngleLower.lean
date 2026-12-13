module

public import Proof.SchulzAngleRate

@[expose] public section

/-! A polynomial lower bound for the likelihood distance itself.
The derivative proof avoids taking an average of a square root. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge

def turn (r x : ℝ) := 2*r/3+r^2*x/2
def shape (u : ℝ) := 1+2*u/3+u^2/2
def shapeRate (u : ℝ) := shape u*(1+4*u/3+3*u^2/2)

lemma shape_bound {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) :
    shapeRate u*(1-u)^2 ≤ 1 := by
  unfold shapeRate shape
  linarith only [sq_nonneg u,pow_nonneg hu 3,
    mul_le_mul_of_nonneg_right hv (pow_nonneg hu 3),
    mul_le_mul_of_nonneg_right hv (pow_nonneg hu 4),
    mul_le_mul_of_nonneg_right hv (pow_nonneg hu 5)]

lemma arc_square {x r : ℝ} : d x*arc r x ≤ (1-r*x)^2 := by
  unfold d arc h
  linarith only [sq_nonneg (x*(x-r))]

lemma angle_poly {x r : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) :
    32*x*shapeRate (r*x)*d x*arc r x ≤ 32*x := by
  have hu := mul_nonneg hr.1 hx.1
  have hv := (mul_le_of_le_one_left hx.1 hr.2).trans hx.2.le
  have hg : 0 ≤ shapeRate (r*x) := by unfold shapeRate shape;positivity
  have he := (mul_le_mul_of_nonneg_left (arc_square (x := x) (r := r)) hg).trans
    (shape_bound hu hv)
  linarith only [mul_le_mul_of_nonneg_left he hx.1]

lemma angle_deriv (r x : ℝ) :
    HasDerivAt (fun z => (4*z*(1+z*turn r z))^2) (32*x*shapeRate (r*x)) x := by
  have he := hasDerivAt_id' x
  have hg : HasDerivAt (turn r) (r^2/2) x := by
    convert (((he.const_mul (r^2)).div_const 2).const_add (2*r/3)) using 1
    · rfl
    · ring
  convert ((he.const_mul 4).mul ((he.mul hg).const_add 1)).pow 2 using 1
  simp only [Pi.mul_apply]
  unfold shapeRate shape turn
  ring

namespace Jump
variable (j : Jump) {p x y : ℝ}

lemma t_angle (hr : 0 ≤ j.r) (hp : p ∈ Ico j.s 1) :
    4*j.X p*(1+j.X p*turn j.r (j.X p)) ≤ j.t p := by
  apply le_of_sq_le_sq _ (j.tnn p)
  apply j.arc_lower (f := fun z => (4*z*(1+z*turn j.r z))^2) hp
    (by ring) (by unfold turn;fun_prop)
  intro x hx
  exact ⟨_,angle_deriv j.r x,angle_poly ⟨hx.1.le,hx.2.trans (j.X_mem hp).2⟩
    ⟨hr,j.r_bounds.2.le⟩⟩

end Jump
end Zolotarev.Schulz
