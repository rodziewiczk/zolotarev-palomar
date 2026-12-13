module

public import Proof.CentralSmall
public import Proof.SevenIntegral

@[expose] public section

/-!
Large third moments. Replace all powers in the smoothing estimate
by exponentials with one real parameter λ = √n / (ρ + 4/5).
-/
noncomputable section
namespace Zolotarev.Large
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Bridge Seven.Smoothing

def parameter (n : ℕ) (b : ℝ) := √n/(b+4/5)
def rate (b s : ℝ) := largeProfile (6*s)/(b+4/5)^2/2
def kernel (l s : ℝ) := exp (-(l^2*largeProfile (6*s)/2))
def normal (l s : ℝ) := exp (-(18*(l*s)^2))

variable {b s : ℝ} {n : ℕ}

lemma prof_line (hs : 0 ≤ s) (ht : 6*s ≤ 4) :
    0 ≤ largeProfile (6*s) ∧ largeProfile (6*s) ≤ (6*s)^2 := by
  rw [largeProfile,ite_eq_left ht]
  have h : 0 ≤ 1-6*s/5-6*s*(4-6*s)/280 := by nlinarith
  exact ⟨mul_nonneg (sq_nonneg _) h,mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)⟩

lemma cap_exp (b s : ℝ) : modCap b s ≤ exp (-rate b s) := by
  rw [modCap,sqrt_le_iff]
  refine ⟨(exp_pos _).le,?_⟩
  rw [sq (exp _),← exp_add]
  apply le_trans _ (add_one_le_exp _)
  unfold rate
  exact le_of_eq (by ring)

lemma gauss_exp (hs : 0 ≤ s) (ht : 6*s ≤ 4) (b : ℝ) :
    gaussian b s ≤ exp (-rate b s) := by
  rw [gaussian,rate,scale,exp_le_exp]
  have hh := div_le_div_of_nonneg_right (prof_line hs ht).2
    (by positivity : 0 ≤ (b+4/5)^2)
  rw [div_mul_eq_mul_div,div_pow]
  linarith only [hh]

lemma kernel_eq (n : ℕ) (b s : ℝ) :
    exp (-rate b s)^n = kernel (parameter n b) s := by
  rw [← exp_nat_mul,kernel,parameter,div_pow,sq_sqrt (by positivity),rate]
  congr 1
  ring

lemma normal_eq (n : ℕ) (b s : ℝ) :
    gaussian b s^n = normal (parameter n b) s := by
  rw [gaussian,normal,parameter,← exp_nat_mul,mul_pow (√n/(b+4/5)),div_pow,sq_sqrt (by positivity),scale,div_mul_eq_mul_div,div_pow]
  congr 1
  ring

lemma series_bound (hn : 0 < n) (hb : 1000 ≤ b) (hs : s ∈ Ioo 0 τ) :
    (∑ j ∈ Finset.range n, modCap b s ^ j * gaussian b s ^ (n-1-j)) ≤
      n*(1.01*kernel (parameter n b) s) := by
  have ht : 6*s ≤ 4 := by linarith [hs.2,show τ=3/8 from rfl]
  have hr : rate b s ≤ 0.001 := by
    have : 0 < b := by linarith
    rw [rate,div_le_iff₀ (by norm_num),div_le_iff₀ (by positivity)]
    nlinarith [(prof_line hs.1.le ht).2,hs.1]
  have he : 1 ≤ 1.01 * exp (-rate b s) := by linarith [add_one_le_exp (-rate b s)]
  rw [← kernel_eq]
  have hj : ∀ j ∈ Finset.range n, modCap b s ^ j * gaussian b s ^ (n-1-j) ≤
      1.01*exp (-rate b s)^n := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    apply (mul_le_mul (pow_le_pow_left₀ (by unfold modCap; positivity) (cap_exp b s) j)
      (pow_le_pow_left₀ (by unfold gaussian; positivity) (gauss_exp hs.1.le ht b) (n-1-j))
      (by unfold gaussian;positivity) (by positivity)).trans
    rw [← pow_add,show j+(n-1-j) = n-1 by omega]
    have hi := mul_le_mul_of_nonneg_left he (show 0 ≤ exp (-rate b s)^(n-1) by positivity)
    rw [mul_one,mul_left_comm,← pow_succ,Nat.sub_add_cancel hn] at hi
    exact hi
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using Finset.sum_le_sum hj

end Zolotarev.Large
