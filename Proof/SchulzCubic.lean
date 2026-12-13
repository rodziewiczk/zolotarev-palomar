module

public import Proof.SchulzRoot

@[expose] public section

/-! The derivative of the reciprocal likelihood coordinate is controlled
by a translated cubic. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}

def xi (p : ℝ) := 1/j.h p
def G (p : ℝ) := j.w+j.xi p-1/j.t p
def P (x : ℝ) := x*(x^2+j.r*x-j.v)
def g := j.r*(9-j.r^2)/108

lemma xi_pos (ha : p ∈ Ioo j.s 1) : 0 < j.xi p := one_div_pos.mpr (j.hp ha)
lemma xi_floor (ha : p ∈ Ioo j.s 1) : j.s < j.xi p := by
  rw [xi,h,one_div,inv_div,lt_div_iff₀ (sub_pos.mpr ha.1),v]
  exact mul_lt_mul_of_pos_left (by linarith only [ha.2,j.sum]) j.sp

lemma P_xi (ha : p ∈ Ioo j.s 1) : j.P (j.xi p) = j.L p/j.h p^3 := by
  have := j.hp ha
  rw [P,xi,j.L_eq]
  field_simp

lemma translate (x : ℝ) : j.P (x-j.r/3) = x^3-4*j.c*x+j.g := by
  rw [P,j.ce,g]
  linarith only [congrArg (fun z : ℝ => z*(x-j.r/3)) j.decomp]

lemma xi_deriv (ha : p ∈ Ioo j.s 1) :
    HasDerivAt j.xi (j.speed p*(-j.t p*j.P (j.xi p))) p := by
  have := j.hp ha
  have := j.vp
  have := j.tp ha
  have := j.sp.trans ha.1
  have := sub_pos.mpr ha.2
  have he := (j.h_deriv p).inv (j.hp ha).ne'
  simp only [xi,one_div]
  convert he using 1
  · funext z; simp [xi]
  · rw [show (j.h p)⁻¹ = j.xi p by rw [xi,one_div],j.P_xi ha,speed,rate,L]
    field_simp

lemma G_deriv (ha : p ∈ Ioo j.s 1) :
    HasDerivAt j.G (j.speed p*(1/j.t p^2-j.t p*j.P (j.xi p))) p := by
  have := j.tp ha
  have he := ((j.xi_deriv ha).const_add j.w).sub ((j.t_deriv ha).inv (j.tp ha).ne')
  unfold G
  simp only [one_div]
  convert he using 1
  field_simp
  ring

lemma G_mono : MonotoneOn j.G (Ioo j.s 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
  · exact fun _ h => (j.G_deriv h).continuousAt.continuousWithinAt
  · exact fun _ h => (j.G_deriv (interior_subset h)).differentiableAt.differentiableWithinAt
  rw [isOpen_Ioo.interior_eq]
  intro p h
  have hh := j.inside (Ioo_subset_Ico_self h)
  have := j.tp h
  have := j.root_pos hh
  have := j.hp h
  have he := pow_le_pow_left₀ (by positivity) (j.radius_le h) 3
  rw [mul_pow,j.cube hh] at he
  rw [(j.G_deriv h).deriv,j.P_xi h]
  apply mul_nonneg (j.speed_pos h).le
  rw [sub_nonneg]
  field_simp
  linarith only [he]

end Jump
end Zolotarev.Schulz
