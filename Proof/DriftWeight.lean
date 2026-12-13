module

public import Proof.DriftLog

@[expose] public section

/-! Factor out the Gaussian weight in the derivative of the score. -/
noncomputable section
namespace Zolotarev.Beta
open Set Real MeasureTheory Function BerryEsseen
namespace Bias
variable (b : Bias) {x t n : ℝ}

def W (n x : ℝ) := √b.v / √(b.T x) * exp (-(n*b.power x))

lemma W_pos (hx : x ∈ b.I) (n : ℝ) : 0 < b.W n x :=
  mul_pos (div_pos (sqrt_pos.mpr b.vpos) (sqrt_pos.mpr (b.T_pos hx))) (exp_pos _)

lemma factor (hx : x ∈ b.I) (n : ℝ) :
    b.W n x*exp (b.changeLog n x) = b.density n x := by
  have hp := b.pos
  have hq := b.qpos
  have hpx : 0 < b.p+x := by linarith [hx.1]
  have hqx : 0 < b.q-x := sub_pos.mpr hx.2
  have hv := b.vpos
  have ht := b.T_pos hx
  have hw := b.W_pos hx n
  refine Real.log_injOn_pos (mul_pos hw (exp_pos _))
    (show 0 < b.density n x from div_pos (mul_pos (exp_pos _) hq) hqx) ?_
  rw [log_mul hw.ne' (exp_pos _).ne',W,density,log_exp,
    log_mul (by positivity) (exp_pos _).ne',log_exp,log_div (by positivity) (by positivity),
    log_sqrt hv.le,log_sqrt ht.le,log_div (by positivity) hqx.ne',
    log_mul (exp_pos _).ne' hq.ne',log_exp,v,T,log_mul hp.ne' hq.ne',log_mul hpx.ne' hqx.ne',
    changeLog]
  ring

lemma W_le (hx : x ∈ b.I) (hn : 0 ≤ n) (hv : b.v ≤ b.T x) : b.W n x ≤ 1 := by
  have ht := b.T_pos hx
  have hu : √b.v/√(b.T x) ≤ 1 := (div_le_one (by positivity)).mpr (sqrt_le_sqrt hv)
  have he : exp (-(n*b.power x)) ≤ 1 := exp_le_one_iff.mpr (by unfold power;exact neg_nonpos.mpr (by positivity))
  exact (mul_le_of_le_one_left (exp_pos _).le hu).trans he

lemma W_ge (hx : x ∈ b.I) (hn : 0 ≤ n) (hv : b.v ≤ b.T x) :
    1-b.a*x - n*x^2/(2*b.v) ≤ b.W n x := by
  have ht := b.T_pos hx
  have hu := b.vpos
  have hl : 1-b.a*x ≤ √b.v/√(b.T x) := by
    have hb : 2*b.v*(√(b.T x)-√b.v) ≤ b.d*x*√(b.T x) := by
      have hd : b.T x - b.v ≤ b.d*x := by rw [b.T_eq];linarith [sq_nonneg x]
      apply le_trans _ (mul_le_mul_of_nonneg_right hd (sqrt_nonneg (b.T x)))
      have hr := mul_nonneg (sq_nonneg (√(b.T x)-√b.v))
        (show 0 ≤ √(b.T x)+2*√b.v by positivity)
      linear_combination hr + √(b.T x) * (sq_sqrt ht.le) -
        (3*√(b.T x)-2*√b.v) * (sq_sqrt hu.le)
    rw [le_div_iff₀ (sqrt_pos.mpr ht),a]
    field_simp
    linarith only [hb]
  have he := add_one_le_exp (-(n*b.power x))
  have hz : √b.v/√(b.T x) ≤ 1 := (div_le_one (by positivity)).mpr (sqrt_le_sqrt hv)
  have ha : n*b.power x ≤ n*x^2/(2*b.v) := by
    rw [power,← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hr : exp (-(n*b.power x)) ≤ 1 := exp_le_one_iff.mpr (by unfold power;exact neg_nonpos.mpr (by positivity))
  unfold W
  linarith only [hl,he,ha,mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hr)]

end Bias
end Zolotarev.Beta
