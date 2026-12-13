module

public import Proof.SmallComparison

@[expose] public section

/-! A uniform price for every sample of size at least 19.
Keep the quadratic term in the logarithm at small sample sizes. -/
noncomputable section
namespace Zolotarev.Uniform
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Seven.Comparison Seven.Tariff

variable {d n k : ℕ} {D a s t u : ℝ}

def boost (t : ℝ) := t+t^2/18
def damping (a r t : ℝ) := exp (-(r*(a^2*boost t/2)))

lemma log_remainder (ht : 0 ≤ t) : 1-t ≤ exp (-(t+t^2/2)) := by
  let f (z : ℝ) := (1-z)*exp (z+z^2/2)
  have he (z : ℝ) : HasDerivAt f (-z^2*exp (z+z^2/2)) z := by
    have hu := ((hasDerivAt_id' z).add (((hasDerivAt_id' z).pow 2).div_const 2)).exp
    convert ((hasDerivAt_id' z).const_sub 1).mul hu using 1
    norm_num
    ring
  have hm : Antitone f := antitone_of_deriv_nonpos (fun z => (he z).differentiableAt)
    (fun z => by
      rw [(he z).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (exp_pos _).le)
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  simpa [f] using hm ht

lemma root_bound (hd : D ∈ Icc (2:ℝ) 3) (ht : 0 ≤ t) :
    √(1-t/D^2) ≤ exp (-(boost t/D^2/2)) := by
  have hp : 0 < D := by linarith [hd.1]
  rw [sqrt_le_iff]
  refine ⟨(exp_pos _).le,?_⟩
  apply (log_remainder (show 0 ≤ t/D^2 by positivity)).trans
  rw [sq (exp _),← exp_add,exp_le_exp]
  have hh : D^2 ≤ 9 := by nlinarith [hd.2]
  unfold boost
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg t)]

lemma root_power {r : ℝ} (hd : D ∈ Icc (2:ℝ) 3) (ht : 0 ≤ t) (hk : r * n ≤ k) :
    √(1-t/D^2)^k ≤ damping (√n/D) r t := by
  apply (pow_le_pow_left₀ (sqrt_nonneg _) (root_bound hd ht) k).trans
  rw [← exp_nat_mul,damping,exp_le_exp,div_pow,sq_sqrt (by positivity)]
  have he := mul_le_mul_of_nonneg_right hk (show 0 ≤ boost t/D^2 by unfold boost; positivity)
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

lemma rate_v (hn : 19 ≤ sampleSize d) : (18:ℝ)/19 * sampleSize d ≤ ↑(d+2 : ℕ) := by
  unfold sampleSize at *
  push_cast
  linarith only [show (16:ℝ) ≤ d by exact_mod_cast (show 16 ≤ d by omega)]

lemma rate_a (hn : 19 ≤ sampleSize d) : (17:ℝ)/19 * sampleSize d ≤ ↑(d+1 : ℕ) := by
  unfold sampleSize at *
  push_cast
  linarith only [show (16:ℝ) ≤ d by exact_mod_cast (show 16 ≤ d by omega)]

end Zolotarev.Uniform
