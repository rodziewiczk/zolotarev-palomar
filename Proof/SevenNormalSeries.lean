module

public import Proof.SevenGridW

@[expose] public section

/-!
The derivative of the truncated Gaussian series multiplied by the
reciprocal density consists of just the final term.
-/

noncomputable section
namespace Zolotarev.Seven.Direct

open MeasureTheory Set Real BerryEsseen Comparison Phase Match Filter Bridge
open scoped Topology
variable {s x y r t : ℝ}

def eTerm (k : ℕ) (x : ℝ) :=
  (-1:ℝ)^k*x^(2*k)/(2^k*k.factorial)

def cdfTerm (k : ℕ) (x : ℝ) :=
  (-1:ℝ)^k*x^(2*k+1)/(2^k*k.factorial*(2*k+1))

def ePartial (n : ℕ) (x : ℝ) := ∑ k ∈ Finset.range (n+1), eTerm k x
def cdfPartial (n : ℕ) (x : ℝ) := ∑ k ∈ Finset.range (n+1), cdfTerm k x

lemma cdf_diff (n : ℕ) (x : ℝ) : HasDerivAt (cdfPartial n) (ePartial n x) x := by
  apply HasDerivAt.fun_sum
  intro k _
  have ht := Nat.factorial_pos k
  unfold cdfTerm eTerm
  convert (((hasDerivAt_id' x).pow (2*k+1)).const_mul ((-1:ℝ)^k)).div_const
    ((2:ℝ)^k*k.factorial*(2*k+1)) using 1
  push_cast
  field_simp

lemma e_diff (n : ℕ) (x : ℝ) :
    HasDerivAt (ePartial n) (x*(eTerm n x-ePartial n x)) x := by
  induction n with
  | zero =>
    have he : ePartial 0 = fun _ => 1 := by ext; simp [ePartial,eTerm]
    rw [he,show eTerm 0 x=1 by simp [eTerm],sub_self,mul_zero]
    exact hasDerivAt_const _ _
  | succ n ih =>
    have dh : HasDerivAt (eTerm (n+1)) (-x*eTerm n x) x := by
      unfold eTerm
      convert (((hasDerivAt_id' x).pow (2*(n+1))).const_mul ((-1:ℝ)^(n+1))).div_const
        ((2:ℝ)^(n+1)*(n+1).factorial) using 1
      rw [show 2*(n+1)-1=2*n+1 by omega,Nat.factorial_succ,
        pow_succ (-1:ℝ),pow_succ (2:ℝ),pow_succ x]
      push_cast
      have := Nat.factorial_pos n
      field_simp
    have hh : ePartial (n+1) = fun u => ePartial n u + eTerm (n+1) u := by
      ext u
      rw [ePartial,Finset.sum_range_succ,ePartial]
    rw [hh]
    convert ih.add dh using 1
    ring

def ratio (n : ℕ) (x : ℝ) := exp (x^2/2)*ePartial n x

lemma ratio_diff (n : ℕ) (x : ℝ) :
    HasDerivAt (ratio n) (exp (x^2/2)*x*eTerm n x) x := by
  have he : HasDerivAt (fun z : ℝ => z^2/2) x x := by
    convert ((hasDerivAt_id' x).pow 2).div_const 2 using 1
    norm_num
  convert he.exp.fun_mul (e_diff n x) using 1
  · rfl
  · ring

lemma ratio_zero (n : ℕ) : ratio n 0 = 1 := by
  rw [ratio,ePartial,Finset.sum_range_succ']
  simp [eTerm]

lemma exp_sandwich (hx : 0 ≤ x) :
    ePartial 13 x ≤ exp (-(x^2/2)) ∧ exp (-(x^2/2)) ≤ ePartial 14 x := by
  have h₁ : AntitoneOn (ratio 13) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun z => (ratio_diff 13 z).continuousAt).continuousOn
      (fun z _ => (ratio_diff 13 z).hasDerivWithinAt) ?_
    intro z hz
    rw [interior_Ici] at hz
    have hp : 0 < z := hz
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    rw [eTerm,show (-1:ℝ)^13 = -1 by norm_num,neg_one_mul,neg_div]
    exact neg_nonpos.mpr (by positivity)
  have h₂ : MonotoneOn (ratio 14) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun z => (ratio_diff 14 z).continuousAt).continuousOn
      (fun z _ => (ratio_diff 14 z).hasDerivWithinAt) ?_
    intro z hz
    rw [interior_Ici] at hz
    have hp : 0 < z := hz
    rw [eTerm,show (-1:ℝ)^14 = 1 by norm_num]
    positivity
  have ha := h₁ (le_refl (0:ℝ)) hx hx
  have hb := h₂ (le_refl (0:ℝ)) hx hx
  rw [ratio_zero,ratio] at ha hb
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _),div_le_iff₀ (exp_pos _)]
  constructor <;> linarith

end Zolotarev.Seven.Direct
