module

public import Proof.Zolotarev.PadApprox
public import Proof.Zolotarev.SineFloor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
Elementary alternating bounds for exp(-x) on the positive ray and
their application to the integrated Gaussian on [0,5].
-/

noncomputable section
namespace Zolotarev.Pade

open MeasureTheory Set Finset

def term (j : ℕ) (x : ℝ) := (-1:ℝ)^j * x^j / j.factorial
def trunc (n : ℕ) (x : ℝ) := ∑ j ∈ range (n+1), term j x
def rem (n : ℕ) (x : ℝ) := (-1:ℝ)^n * (trunc n x - Real.exp (-x))

lemma term_deriv (j : ℕ) (x : ℝ) : HasDerivAt (term (j+1)) (-term j x) x := by
  convert (((hasDerivAt_pow (j+1) x).const_mul ((-1:ℝ)^(j+1))).div_const
    ((j+1).factorial : ℝ)) using 1
  · rfl
  unfold term
  rw [Nat.factorial_succ]
  push_cast
  rw [pow_succ]
  field_simp

lemma trunc_deriv (n : ℕ) (x : ℝ) : HasDerivAt (trunc (n+1)) (-trunc n x) x := by
  have he : trunc (n+1) = fun t => (∑ j ∈ range (n+1), term (j+1) t) + 1 := by
    funext t
    rw [trunc,sum_range_succ']
    simp [term]
  have hh := HasDerivAt.fun_sum (u := range (n+1)) (A := fun j => term (j+1))
    (A' := fun j => -term j x) (fun j _ => term_deriv j x)
  rw [he]
  simpa only [Finset.sum_neg_distrib,trunc] using hh.add_const (1:ℝ)

lemma rem_deriv (n : ℕ) (x : ℝ) : HasDerivAt (rem (n+1)) (rem n x) x := by
  convert ((trunc_deriv n x).sub (hasDerivAt_id' x).neg.exp).const_mul
    ((-1:ℝ)^(n+1)) using 1
  · rfl
  unfold rem
  rw [pow_succ]
  simp
  ring

lemma rem_nonnegative (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rem n x := by
  induction n generalizing x with
  | zero =>
    simp [rem,trunc,term]
    exact hx
  | succ n ih =>
    refine Phase.primitive_nonneg (rem_deriv n) ?_ (fun _ hz => ih hz) hx
    rw [rem,trunc,sum_range_succ']
    simp [term]

theorem rem_estimate (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    rem n x ≤ x^(n+1)/(n+1).factorial := by
  have hs : rem n x + rem (n+1) x = x^(n+1)/(n+1).factorial := by
    unfold rem trunc
    rw [sum_range_succ _ (n+1)]
    have he : ((-1:ℝ)^(n+1))^2 = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
    have hh : (-1:ℝ)^(n+1) = -((-1:ℝ)^n) := by rw [pow_succ]; ring
    rw [hh] at he ⊢
    unfold term
    rw [hh]
    linear_combination x^(n+1)/(n+1).factorial * he
  linarith [rem_nonnegative (n+1) hx]

def density (x : ℝ) := ∫ s in (0:ℝ)..1, Real.exp (-(x*s^2))

lemma monomial (j : ℕ) (x : ℝ) :
    (∫ s in (0:ℝ)..1, term j (x*s^2)) =
      ((-1:ℝ)^j / (j.factorial * (2*(j:ℝ)+1))) * x^j := by
  let c := ((-1:ℝ)^j / (j.factorial * (2*(j:ℝ)+1))) * x^j
  have hc : Continuous (fun s : ℝ => term j (x*s^2)) := by unfold term; fun_prop
  have hd (s : ℝ) : HasDerivAt (fun t : ℝ => c*t^(2*j+1)) (term j (x*s^2)) s := by
    convert (hasDerivAt_pow (2*j+1) s).const_mul c using 1
    unfold term c
    norm_num
    rw [mul_pow,← pow_mul]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable _ _)]
  simp [c]

theorem integrated (n : ℕ) (x : ℝ) :
    (∫ s in (0:ℝ)..1, trunc n (x*s^2)) = integratedTaylor n x := by
  unfold trunc
  rw [intervalIntegral.integral_finsetSum (f := fun j s => term j (x*s^2))
    (fun j _ => (show Continuous _ by unfold term; fun_prop).intervalIntegrable _ _)]
  unfold integratedTaylor
  exact sum_congr rfl (fun j _ => monomial j x)

theorem taylor_error {x : ℝ} (hx : x ∈ Icc (0:ℝ) 5) :
    |integratedTaylor 26 x - density x| < 1 / (10:ℝ)^8 := by
  have hi : Continuous (fun s => trunc 26 (x*s^2)) := by unfold trunc term; fun_prop
  have hj : Continuous (fun s => Real.exp (-(x*s^2))) := by fun_prop
  let f (s : ℝ) := trunc 26 (x*s^2) - Real.exp (-(x*s^2))
  have hf : IntervalIntegrable f volume 0 1 := (hi.sub hj).intervalIntegrable _ _
  have hn := hx.1
  have hh (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      0 ≤ f s ∧ f s ≤ 5^27 / (27:ℕ).factorial := by
    have h₀ : 0 ≤ x*s^2 := by positivity
    have he : x*s^2 ≤ 5 := (mul_le_of_le_one_right hn
      (pow_le_one₀ hs.1 hs.2)).trans hx.2
    have ht : rem 26 (x*s^2) = f s := by unfold rem f; norm_num
    rw [← ht]
    exact ⟨rem_nonnegative 26 h₀, (rem_estimate 26 h₀).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ h₀ he 27) (by positivity))⟩
  have hl := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
    (intervalIntegrable_const (c := (0:ℝ))) hf (fun s hs => (hh s hs).1)
  have hu := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) hf
    (intervalIntegrable_const (c := (5:ℝ)^27/(27:ℕ).factorial)) (fun s hs => (hh s hs).2)
  rw [intervalIntegral.integral_const,sub_zero,one_smul] at hl hu
  rw [← integrated,density,← intervalIntegral.integral_sub
    (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _)]
  change |∫ s in (0:ℝ)..1, f s| < _
  rw [abs_of_nonneg hl]
  exact hu.trans_lt (by norm_num [Nat.factorial])

theorem approximation {x : ℝ} (hx : x ∈ Icc (0:ℝ) 5) :
    |density x - rational x| < 4 / (10:ℝ)^8 := by
  have hh := abs_sub_le (density x) (integratedTaylor 26 x) (rational x)
  rw [abs_sub_comm (density x) (integratedTaylor _ _)] at hh
  linarith [error hx,taylor_error hx]

end Zolotarev.Pade
