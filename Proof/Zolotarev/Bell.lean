module

public import Proof.Zolotarev.CubicTaylor
public import Proof.Zolotarev.SwitchSign
public import Proof.Zolotarev.BinaryScale
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
Derivatives of a smoothed step in units where the derivative of
the primitive is exp(-x²/2) and the spatial third derivative has
norm at most one.
-/

noncomputable section
namespace Zolotarev.Cut

open Real Set

def smooth (F : ℝ → ℝ) (r v x : ℝ) := scales v * F ((r-x)/√v)
def gradient (r v x : ℝ) := -v*damping v (x-r)
def curve (r v x : ℝ) := (x-r)*damping v (x-r)
def jerk (r v x : ℝ) := (1-(x-r)^2/v)*damping v (x-r)

def Bell (F : ℝ → ℝ) := ∀ z, HasDerivAt F (exp (-(z^2/2))) z

variable {F : ℝ → ℝ} {x r v m : ℝ}

lemma damping_deriv (r v x : ℝ) : HasDerivAt (fun z => damping v (z-r))
    (-((x-r)/v)*damping v (x-r)) x := by
  convert (((((hasDerivAt_id' x).sub_const r).pow 2).div_const (2*v)).neg).exp using 1
  · rfl
  simp only [Pi.neg_apply,Pi.pow_apply]
  unfold damping
  ring

theorem Bell.triple (hf : Bell F) (hv : 0 < v) (r : ℝ) :
    Triple (smooth F r v) (gradient r v) (curve r v) (jerk r v) := by
  constructor
  · intro x
    have hh := (((hasDerivAt_id' x).const_sub r).div_const (√v))
    convert ((hf _).comp x hh).const_mul (scales v) using 1
    · rfl
    have hr := sqrt_pos.mpr hv
    have he : ((r-x)/√v)^2 = (x-r)^2/v := by rw [div_pow,sq_sqrt hv.le,sub_sq_comm]
    unfold gradient damping scales
    rw [he, show (x-r)^2/v/2 = (x-r)^2/(2*v) by ring]
    field_simp
    rw [sq_sqrt hv.le]
  · intro x
    convert (damping_deriv r v x).const_mul (-v) using 1
    · rfl
    unfold curve
    field_simp
  · intro x
    convert ((hasDerivAt_id' x).sub_const r).mul (damping_deriv r v x) using 1
    · rfl
    unfold jerk
    ring

lemma jerk_lower (hv : 0 < v) (r x : ℝ) :
    1-3*((x-r)^2/(2*v)) ≤ jerk r v x := by
  let z := (x-r)^2/(2*v)
  have hz : 0 ≤ z := by unfold z; positivity
  have he : (x-r)^2/v = 2*z := by unfold z; ring
  have hh : exp (-z) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hz)
  rw [jerk,he]
  change 1-3*z ≤ (1-2*z)*exp (-z)
  nlinarith [add_one_le_exp (-z)]

lemma exp_linear {x : ℝ} (hx : 0 ≤ x) : 2*x-1 ≤ exp x := by
  have hh := add_one_le_exp (x/2)
  have he : exp x = (exp (x/2))^2 := by rw [sq,← exp_add]; congr 1; ring
  rw [he]
  nlinarith [sq_nonneg (x-2),exp_pos (x/2)]

theorem jerk_bound (hv : 0 < v) (r x : ℝ) : |jerk r v x| ≤ 1 := by
  let z := (x-r)^2/(2*v)
  have hz : 0 ≤ z := by unfold z; positivity
  have he : (x-r)^2/v = 2*z := by unfold z; ring
  rw [jerk,he,abs_le]
  change -1 ≤ (1-2*z)*exp (-z) ∧ (1-2*z)*exp (-z) ≤ 1
  constructor
  · rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    linarith [exp_linear hz]
  · nlinarith [exp_pos (-z),exp_le_one_iff.mpr (neg_nonpos.mpr hz)]

end Zolotarev.Cut
