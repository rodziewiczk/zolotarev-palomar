module

public import Proof.BetaBarrier

@[expose] public section

noncomputable section
namespace Zolotarev.Beta
open Set Real

namespace Bias
variable (b : Bias) {x y : ℝ}

def other (m : ℝ → ℝ) (y : ℝ) := y/(1+m y*y)
def difference (m : ℝ → ℝ) (y : ℝ) := b.D y - b.D (-(other m y))

lemma other_zero (m : ℝ → ℝ) : other m 0 = 0 := by simp [other]
lemma difference_zero (m : ℝ → ℝ) : b.difference m 0 = 0 := by simp [difference,other_zero]

lemma trial_deriv (hy : y ∈ Ico 0 b.q) :
    HasDerivAt b.trial (b.slope*(y/b.T y)) y :=
  ((b.deriv_D (b.right_mem hy.1 hy.2)).const_mul b.slope).const_add _

variable {m : ℝ → ℝ} {k : ℝ}

lemma denom (hy : 0 ≤ y) (hn : 0 ≤ m y) : 0 < 1+m y*y := by positivity

lemma deriv_other (hy : y ∈ Ico 0 b.q) (hn : 0 ≤ m y)
    (hd : HasDerivAt m (k*(y/b.T y)) y) :
    HasDerivAt (other m) ((1-k*(y/b.T y)*y^2)/(1+m y*y)^2) y := by
  unfold other
  convert (hasDerivAt_id' y).div ((hd.mul (hasDerivAt_id' y)).const_add 1)
    (denom hy.1 hn).ne' using 1
  simp only [Pi.mul_apply]
  ring

lemma numerator (y a k : ℝ) (he : 1+a*y ≠ 0) :
    (1+a*y)^3*b.T (-(y/(1+a*y))) - (b.T y-k*y^3) = y*b.test y a k := by
  rw [T_eq,T_eq,test,F]
  field_simp
  ring

lemma deriv_difference (hy : y ∈ Ico 0 b.q) (hn : 0 ≤ m y)
    (hd : HasDerivAt m (k*(y/b.T y)) y) (hl : other m y < b.p) :
    HasDerivAt (b.difference m)
      (y^2*b.test y (m y) k / (b.T y * (1+m y*y)^3 * b.T (-(other m y)))) y := by
  have he := denom hy.1 hn
  have hp := b.right_mem hy.1 hy.2
  have hw : 0 ≤ other m y := div_nonneg hy.1 he.le
  have hq : -(other m y) ∈ b.I := ⟨neg_lt_neg hl,by linarith [b.qpos]⟩
  have hx := (b.deriv_D hq).comp y (b.deriv_other hy hn hd).neg
  have ht := b.T_pos hp
  have hu := b.T_pos hq
  unfold difference
  convert (b.deriv_D hp).sub hx using 1
  · rfl
  have hi := b.numerator y (m y) k he.ne'
  change (1+m y*y)^3*b.T (-(other m y)) - _ = _ at hi
  generalize b.T (-(other m y)) = w at hu hi ⊢
  have he' : 0 < 1+y*m y := by simpa only [mul_comm y] using he
  unfold other
  field_simp
  linarith only [congrArg (fun z : ℝ => y*z) hi]

end Bias
end Zolotarev.Beta
