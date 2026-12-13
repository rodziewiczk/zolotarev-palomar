module

public import Proof.SchulzFactor

@[expose] public section

/-! The derivative inequality for the bounded quadratic correction. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}
variable {t : ℝ}

lemma turn_low (h : j.c*t^2 ≤ 1) :
    j.c^2*t*(1-j.c*t^2) ≤ j.g-5*j.f := by
  apply le_of_sq_le_sq _ j.cubic_slack.1
  have hh : 0 ≤ 4-3*j.c*t^2 := by linarith
  linarith only [j.cubic_slack.2,mul_nonneg (pow_pos j.cp 3).le
    (mul_nonneg (sq_nonneg (1-3*j.c*t^2)) hh)]

lemma turn_high (t : ℝ) :
    3*j.η*t ≤ j.c*(1+j.c*t^2) := by
  have hc := j.cp
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right j.eta_small (sq_nonneg t),
    mul_nonneg (sq_nonneg j.c) (sq_nonneg (1-j.c*t^2))]

lemma force (ht : 0 ≤ t) :
    5*j.f + j.η*(j.c*t^2*(3*(j.c*t^2)^2-5))/(1+j.c*t^2)^2 ≤
      j.g+j.c^2*t*(j.c*t^2-1) := by
  let T := j.c*t^2
  have hc := j.cp
  have hx : 0 ≤ T := by unfold T;positivity
  have hy : 0 < 1+T := by positivity
  change 5*j.f+j.η*(T*(3*T^2-5))/(1+T)^2 ≤ j.g+j.c^2*t*(T-1)
  rcases le_total T 1 with h|h
  · have hb : 3*T^2-5 ≤ 0 := by nlinarith
    have hu := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos j.ηnn (mul_nonpos_of_nonneg_of_nonpos hx hb)) (sq_nonneg (1+T))
    have hg : j.c^2*t*(1-T) ≤ j.g-5*j.f := j.turn_low h
    linarith only [hu,hg]
  have hb : j.η*(T*(3*T^2-5))/(1+T)^2 ≤ 3*j.η*T*(T-1)/(1+T) := by
    rw [div_le_div_iff₀ (by positivity) hy]
    linarith only [mul_nonneg (mul_nonneg j.ηnn hx) hy.le]
  have hu : 3*j.η*T*(T-1)/(1+T) ≤ j.c^2*t*(T-1) := by
    rw [div_le_iff₀ hy]
    have he := mul_le_mul_of_nonneg_right (j.turn_high t)
      (mul_nonneg (mul_nonneg hc.le ht) (sub_nonneg.mpr h))
    unfold T at he ⊢
    linarith only [he]
  linarith only [hu,hb,j.cubic_slack.1]

def D (t : ℝ) := 3+2*j.c*t^2+3*(j.c*t^2)^2
def corr (t : ℝ) := j.δ*t^2-j.η*(t^2/(1+j.c*t^2))
def grad (t : ℝ) := 2*t*(j.δ-j.η/(1+j.c*t^2)^2)

lemma corr_deriv (t : ℝ) : HasDerivAt j.corr (j.grad t) t := by
  have := j.cp
  have hh := (hasDerivAt_id' t).pow 2
  have he := hh.div ((hh.const_mul j.c).const_add 1) (by dsimp;positivity)
  convert (hh.const_mul j.δ).sub (he.const_mul j.η) using 1
  · rfl
  · simp only [Pi.pow_apply,grad,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    field_simp
    ring

lemma pressure (ht : 0 < t) :
    -(j.g+j.c^2*t*(j.c*t^2-1)) ≤ j.grad t/t+j.D t/t^2*j.corr t := by
  have := j.cp
  have he : j.grad t/t+j.D t/t^2*j.corr t =
      -5*j.f-j.η*(j.c*t^2*(3*(j.c*t^2)^2-5))/(1+j.c*t^2)^2+
      j.δ*(2*j.c*t^2+3*(j.c*t^2)^2) := by
    rw [← j.diff,grad,D,corr]
    field_simp
    ring
  rw [he]
  have := j.δnn
  linarith only [j.force ht.le,show 0 ≤ j.δ*(2*j.c*t^2+3*(j.c*t^2)^2) by positivity]

end Jump
end Zolotarev.Schulz
