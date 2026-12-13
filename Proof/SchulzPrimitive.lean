module

public import Proof.SchulzDecay

@[expose] public section

/-! A quadratic comparison for the bounded correction. Its error has a
double root at 4/m. The differential equation gives the endpoint value
directly, without an integral against an auxiliary probability law. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}
open ProbabilityTheory Filter
open scoped Topology

def stretch := 1+4*j.c/j.m
def F (u : ℝ) := (2/j.m+u)/j.stretch-j.c*u^2/j.stretch^2
def dF (u : ℝ) := 1/j.stretch-2*j.c*u/j.stretch^2

lemma stretch_pos : 0 < j.stretch := by
  have hc := j.cp
  have hm := j.mp
  unfold stretch
  positivity

lemma F_zero : j.F 0 = 2/(j.m+4*j.c) := by
  have hc := j.cp
  have hm := j.mp
  unfold F stretch
  rw [add_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_div,sub_zero]
  field_simp

lemma F_deriv (u : ℝ) : HasDerivAt j.F (j.dF u) u := by
  have he := hasDerivAt_id' u
  convert ((he.const_add (2/j.m)).div_const j.stretch).sub
    (((he.pow 2).const_mul j.c).div_const (j.stretch^2)) using 1
  · rfl
  · unfold dF
    ring

lemma F_error (hx : 0 ≤ x) :
    (1+j.c*x)*j.stretch^2*(x/(1+j.c*x) - (j.F x-2*j.dF x/j.m)) =
      j.c^2*x*(x-4/j.m)^2 := by
  have hm := j.mp
  have hc := j.cp
  have hd := j.stretch_pos
  unfold F dF
  field_simp
  unfold stretch
  field_simp
  ring

lemma F_le (hx : 0 ≤ x) (hxy : x ≤ y) :
    j.F x-2*j.dF x/j.m ≤ y/(1+j.c*y) := by
  have hd := j.stretch_pos
  have hc := j.cp
  have hy := hx.trans hxy
  apply le_trans (b := x/(1+j.c*x))
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ (show 0 < (1+j.c*x)*j.stretch^2 by positivity)
    rw [j.F_error hx]
    positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hxy]

end Jump
end Zolotarev.Schulz
