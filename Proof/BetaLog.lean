module

public import Proof.BetaCdf
public import Proof.BetaStirling

@[expose] public section

/-! Exact log of the standardized height of a jump at an integer mean. -/
noncomputable section
namespace Zolotarev.Beta
open Set Real MeasureTheory Function BerryEsseen
namespace Bias
variable (b : Bias) {n k : ℕ}

def height (n k : ℕ) := √(2*π)*√((n:ℝ)*b.v)*bernoulliSumMass b.p n k

lemma choose_pos (hk : k < n) : (0:ℝ) < n.choose k :=
  Nat.cast_pos.mpr (Nat.choose_pos hk.le)

lemma height_pos (hk : k < n) : 0 < b.height n k := by
  rw [height,bernoulliSumMass,b.complement]
  have := b.vpos
  have := b.pos
  have := b.qpos
  have := choose_pos hk
  have hn : 0 < n := by omega
  positivity

lemma log_choose (hk : k < n) :
    log (n.choose k) = log (n.factorial) - log (k.factorial) - log ((n-k).factorial) := by
  have he : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n-k).factorial : ℝ) = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk.le
  have hc := choose_pos hk
  have hi : (0:ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
  have hj : (0:ℝ) < (n-k).factorial := Nat.cast_pos.mpr (n-k).factorial_pos
  rw [← he,log_mul (by positivity) hj.ne',log_mul hc.ne' hi.ne']
  ring

lemma log_height (hk : k < n) (hp : (n:ℝ)*b.p = k) :
    log (b.height n k) = stirlingLogRemainder n - stirlingLogRemainder k -
      stirlingLogRemainder (n-k) := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hc := choose_pos hk
  have h₁ := b.pos
  have h₂ := b.qpos
  have h₃ := b.vpos
  rw [height,bernoulliSumMass,b.complement,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul hc.ne' (by positivity),log_pow,log_pow,log_sqrt (by positivity),
    log_sqrt (by positivity),log_choose hk]
  unfold stirlingLogRemainder
  rw [← hp,← b.mean_complement hk hp,v]
  simp only [log_mul (by positivity : 2*π ≠ 0) hn.ne',
    log_mul hn.ne' h₁.ne',log_mul hn.ne' h₂.ne',
    log_mul hn.ne' (mul_pos h₁ h₂).ne',log_mul h₁.ne' h₂.ne',
    log_mul (by positivity : 2*π ≠ 0) (mul_pos hn h₁).ne',
    log_mul (by positivity : 2*π ≠ 0) (mul_pos hn h₂).ne']
  linear_combination ((n:ℝ) - (n:ℝ)*log n)*b.sum

end Bias
end Zolotarev.Beta
