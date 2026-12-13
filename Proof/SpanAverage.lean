module

public import Proof.SpanPrice

@[expose] public section

/-! Symmetrize the power difference. Each reflected pair of products
is bounded by the two endpoint powers. -/
noncomputable section
namespace Zolotarev.Span
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Bridge Seven.Smoothing Large

variable {P : ProbabilityMeasure ℝ} {n : ℕ} {u b s : ℝ}

lemma average {x y : ℝ} (hy : 0 ≤ y) (hx : y ≤ x) (n : ℕ) :
    (∑ j ∈ Finset.range n, x^j * y^(n-1-j)) ≤ n*((x^(n-1)+y^(n-1))/2) := by
  let f (j : ℕ) := x^j * y^(n-1-j)
  have he (j : ℕ) (hj : j ∈ Finset.range n) :
      f j + f (n-1-j) ≤ x^(n-1)+y^(n-1) := by
    have hh := Finset.mem_range.mp hj
    have hi := mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy hx j))
      (sub_nonneg.mpr (pow_le_pow_left₀ hy hx (n-1-j)))
    have eq (z : ℝ) : z^j*z^(n-1-j) = z^(n-1) := by
      rw [← pow_add,show j+(n-1-j) = n-1 by omega]
    unfold f
    rw [show n-1-(n-1-j) = j by omega]
    linarith only [hi,eq x,eq y]
  have hu := Finset.sum_le_sum he
  rw [Finset.sum_add_distrib,Finset.sum_range_reflect f,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul] at hu
  change (∑ j ∈ Finset.range n, f j) ≤ _
  linarith only [hu]

def upper (a s : ℝ) := exp (-(18/19*(a^2*largeProfile (6*s)/2)))
def lower (a s : ℝ) := exp (-(18/19*(18*(a*s)^2)))
def mean (a s : ℝ) := (upper a s+lower a s)/2

lemma exp_power (hn : 19 ≤ n) {v : ℝ} (hv : 0 ≤ v) :
    exp (-v)^(n-1) ≤ exp (-(18/19*(n*v))) := by
  rw [← exp_nat_mul,exp_le_exp,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  have he : (19:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith only [mul_le_mul_of_nonneg_right he hv]

lemma series (hn : 19 ≤ n) (b : ℝ) (hs : s ∈ Ioo 0 τ) :
    (∑ j ∈ Finset.range n, modCap b s ^ j * gaussian b s ^ (n-1-j)) ≤
      n*mean (parameter n b) s := by
  have ht : 6*s ≤ 4 := by linarith [hs.2,show τ=3/8 from rfl]
  have he := average (show 0 ≤ gaussian b s from (exp_pos _).le) (gauss_exp hs.1.le ht b) n
  apply le_trans _ (he.trans _)
  · refine Finset.sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sqrt_nonneg _) (cap_exp b s) j) (by unfold gaussian;positivity)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) (by norm_num)
  · have hr : 0 ≤ rate b s := by
      have hh := (prof_line hs.1.le ht).1
      unfold rate
      positivity
    apply (exp_power hn hr).trans
    unfold upper parameter rate
    rw [div_pow,sq_sqrt (by positivity)]
    exact le_of_eq (by congr 1;ring)
  · rw [gaussian,neg_div]
    apply (exp_power hn (by positivity)).trans
    unfold lower parameter scale
    rw [mul_pow (√n/(b+4/5)),div_pow (√n),sq_sqrt (by positivity),mul_pow (6/(b+4/5)),div_pow (6:ℝ)]
    exact le_of_eq (by congr 1;ring)

end Zolotarev.Span
