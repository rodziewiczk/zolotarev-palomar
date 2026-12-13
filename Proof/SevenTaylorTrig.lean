module

public import Proof.SevenRicPoly

@[expose] public section

/-!
Taylor polynomials for the two components of a unit complex phase.
The error keeps a factor of the integration variable for the pole term.
-/

noncomputable section
namespace Zolotarev.Seven.Direct

open MeasureTheory Set Real BerryEsseen Comparison Phase Match Filter
open scoped Topology
variable {s x y r t : ℝ}

def cs (k : ℕ) (y : ℝ) := (-1:ℝ)^k*y^(2*k) / (2*k).factorial
def sn (k : ℕ) (y : ℝ) := (-1:ℝ)^k*y^(2*k+1) / (2*k+1).factorial
def C (n : ℕ) (y : ℝ) := ∑ k ∈ Finset.range n, cs k y
def Sine (n : ℕ) (y : ℝ) := ∑ k ∈ Finset.range n, sn k y

lemma series_pair (n : ℕ) (y : ℝ) :
    (∑ k ∈ Finset.range (2*n), (Complex.I*(y:ℂ))^k / (k.factorial:ℂ)) =
      (C n y:ℂ) + (Sine n y:ℂ)*Complex.I := by
  induction n with
  | zero => simp [C,Sine]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih]
    simp only [C,Sine,Finset.sum_range_succ,cs,sn]
    push_cast
    rw [mul_pow,mul_pow,show Complex.I^(2*n)=(-1:ℂ)^n by rw [pow_mul,Complex.I_sq],
      pow_succ Complex.I,show Complex.I^(2*n)=(-1:ℂ)^n by rw [pow_mul,Complex.I_sq]]
    ring

lemma series_error (n : ℕ) (y : ℝ) :
    |cos y - C n y| ≤ |y|^(2*n) / (2*n).factorial ∧
    |sin y - Sine n y| ≤ |y|^(2*n) / (2*n).factorial := by
  have he := (Complex.abs_re_le_norm (expImagTaylorRem (2*n) y)).trans
    (norm_expImagTaylorRem_le _ _)
  have ho := (Complex.abs_im_le_norm (expImagTaylorRem (2*n) y)).trans
    (norm_expImagTaylorRem_le _ _)
  have hh : expImagTaylorRem (2*n) y =
      ↑(cos y-C n y) + ↑(sin y-Sine n y)*Complex.I := by
    rw [expImagTaylorRem,series_pair,mul_comm Complex.I,Complex.exp_ofReal_mul_I]
    push_cast
    ring
  rw [hh] at he ho
  simpa only [Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,
    add_zero,Complex.add_im,Complex.mul_I_im,zero_add] using And.intro he ho

def beta := (3.1415926536:ℝ)

lemma beta_approx : |π-beta| ≤ 0.00000000002 := by
  rw [beta,abs_le]
  constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]

lemma small_rad (hr : r ∈ Ioo (0:ℝ) 1) (hx : |x| ≤ 10) :
    |beta*x*r|^(2*56) / ((2*56).factorial:ℝ) ≤ 0.000000001*r := by
  have hd : |beta*x*r| ≤ 32*r := by
    rw [abs_mul,abs_mul,abs_of_pos hr.1,abs_of_pos (by norm_num [beta] : 0 < beta)]
    exact mul_le_mul_of_nonneg_right (by rw [beta]; linarith only [hx]) hr.1.le
  have hh := pow_le_of_le_one hr.1.le hr.2.le (show 2*56 ≠ 0 by decide)
  have ht : (32:ℝ)^(2*56) / ((2*56).factorial:ℝ) ≤ 0.000000001 := by
    norm_num
  have hu := div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hd (2*56))
    (show (0:ℝ) ≤ ((2*56).factorial:ℝ) by positivity)
  rw [mul_pow,mul_div_right_comm] at hu
  exact hu.trans (mul_le_mul ht hh (pow_nonneg hr.1.le _) (by norm_num))

lemma phase_approx (hr : r ∈ Ioo (0:ℝ) 1) (hx : |x| ≤ 10) :
    |cos (π*x*r) - C 56 (beta*x*r)| ≤ 0.00000001*r ∧
    |sin (π*x*r) - Sine 56 (beta*x*r)| ≤ 0.00000001*r := by
  have hh : |π*x*r-beta*x*r| ≤ 0.0000000002*r := by
    rw [← sub_mul,← sub_mul,abs_mul,abs_mul,abs_of_pos hr.1]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul beta_approx hx (abs_nonneg _) (by norm_num)).trans (by norm_num)) hr.1.le
  obtain ⟨he,ho⟩ := series_error 56 (beta*x*r)
  have ha := (abs_cos_sub_cos_le _ _).trans hh
  have hb := (abs_sin_sub_sin_le _ _).trans hh
  have hm := small_rad hr hx
  rw [abs_le] at ha hb he ho
  rw [abs_le,abs_le]
  exact ⟨⟨by linarith only [ha,he,hm,hr.1],by linarith only [ha,he,hm,hr.1]⟩,
    ⟨by linarith only [hb,ho,hm,hr.1],by linarith only [hb,ho,hm,hr.1]⟩⟩

end Zolotarev.Seven.Direct
