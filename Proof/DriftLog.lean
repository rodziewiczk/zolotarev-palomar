module

public import Proof.BetaAmplitude

@[expose] public section

/-! Displacement from the mean. The logarithm of the ratio of
the binomial and Gaussian derivatives has an elementary derivative. -/
noncomputable section
namespace Zolotarev.Beta
open Set Real MeasureTheory Function BerryEsseen
namespace Bias
variable (b : Bias) {x t n : ℝ}

def tilt (x : ℝ) := (b.d-2*x)/(2*b.T x)
def power (x : ℝ) := x^2/(2*b.T x)
def changeLog (n x : ℝ) :=
  (log (b.p+x)-log b.p+log b.q-log (b.q-x))/2 + n*(b.power x-b.D x)

lemma deriv_T (x : ℝ) : HasDerivAt b.T (b.d-2*x) x := by
  convert ((hasDerivAt_id' x).const_add b.p).mul ((hasDerivAt_id' x).const_sub b.q) using 1
  · rfl
  unfold d
  ring

lemma deriv_power (hx : x ∈ b.I) :
    HasDerivAt b.power (x/b.T x - 2*b.power x*b.tilt x) x := by
  have ht := b.T_pos hx
  have hu := (b.deriv_T x).const_mul 2
  convert (hasDerivAt_pow 2 x).div hu (by dsimp;positivity) using 1
  · rfl
  unfold power tilt
  norm_num
  field_simp

lemma log_part (hx : x ∈ b.I) :
    HasDerivAt (fun y => (log (b.p+y)-log b.p+log b.q-log (b.q-y))/2) (1/(2*b.T x)) x := by
  have hp : 0 < b.p+x := by linarith [hx.1]
  have hq : 0 < b.q-x := sub_pos.mpr hx.2
  have he := ((hasDerivAt_id' x).const_add b.p).log hp.ne'
  have hf := ((hasDerivAt_id' x).const_sub b.q).log hq.ne'
  convert ((((he.sub_const (log b.p)).add_const (log b.q)).sub hf).div_const 2) using 1
  unfold T
  field_simp
  linarith only [b.sum]

lemma deriv_change (hx : x ∈ b.I) (n : ℝ) :
    HasDerivAt (b.changeLog n) ((1-2*n*x^2*b.tilt x)/(2*b.T x)) x := by
  convert (b.log_part hx).add (((b.deriv_power hx).sub (b.deriv_D hx)).const_mul n) using 1
  · rfl
  unfold power
  ring

lemma change_zero (n : ℝ) : b.changeLog n 0 = 0 := by
  simp [changeLog,power,b.at_zero]

lemma change_upper (hn : 0 ≤ n) (hx : 0 ≤ x) (hi : x < b.q) (hd : 2*x ≤ b.d) :
    b.changeLog n x ≤ x/(2*b.v) := by
  let f y := y/(2*b.v) - b.changeLog n y
  have he {y : ℝ} (hy : y ∈ Icc 0 x) : y ∈ b.I := b.right_mem hy.1 (hy.2.trans_lt hi)
  have hder {y : ℝ} (hy : y ∈ Icc 0 x) :
      HasDerivAt f (1/(2*b.v) - (1-2*n*y^2*b.tilt y)/(2*b.T y)) y :=
    ((hasDerivAt_id' y).div_const (2*b.v)).sub (b.deriv_change (he hy) n)
  have hm : MonotoneOn f (Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun y hy => (hder hy).continuousAt.continuousWithinAt)
      (fun y hy => (hder (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    have hu := interior_subset hy
    have ht := b.T_pos (he hu)
    have hv := b.vpos
    have hh : b.v ≤ b.T y := by
      rw [b.T_eq]
      nlinarith only [mul_nonneg hu.1 (show 0 ≤ b.d-y by linarith [hu.1,hu.2])]
    have ha : 0 ≤ b.tilt y := div_nonneg (by linarith [hu.2]) (by positivity)
    rw [(hder hu).deriv,sub_nonneg]
    exact (div_le_div_of_nonneg_right (sub_le_self _ (by positivity))
      (by positivity)).trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hs := hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  simp only [f,b.change_zero,zero_div,sub_zero] at hs
  exact sub_nonneg.mp hs

end Bias
end Zolotarev.Beta
