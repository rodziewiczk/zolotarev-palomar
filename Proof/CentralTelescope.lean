module

public import Proof.CentralAtom

@[expose] public section

noncomputable section
namespace Zolotarev.Central
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Bridge Seven.Comparison

def decay (t : ℝ) := exp (-t^2/16)
def wide (u : ℝ) := exp (-u^2/32)
def gauss (u : ℝ) := exp (-u^2/2)

lemma gauss_pow {t u : ℝ} {n : ℕ} (hu : (n:ℝ)*t^2 = u^2) :
    (gauss t : ℂ)^n = (gauss u:ℂ) := by
  unfold gauss
  rw [← Complex.ofReal_pow,← exp_nat_mul,← hu]
  congr 2
  ring

lemma loose_pow {t u : ℝ} {n j : ℕ} (hu : (n:ℝ)*t^2 = u^2) (hj : n ≤ 2*j) :
    decay t ^ j ≤ wide u := by
  rw [decay,wide,← exp_nat_mul,exp_le_exp,← hu]
  have hh : (n:ℝ) ≤ 2*j := by exact_mod_cast hj
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg t)]

lemma disk_pow {t u : ℝ} {n j : ℕ} (hu : (n:ℝ)*t^2 = u^2) (hj : n ≤ 2*j)
    {z : ℂ} (hz : ‖z‖ ≤ decay t) : ‖z‖^j ≤ wide u :=
  (pow_le_pow_left₀ (norm_nonneg _) hz j).trans (loose_pow hu hj)

lemma norm_gauss (t : ℝ) : ‖(gauss t : ℂ)‖ = gauss t := by
  rw [Complex.norm_real,Real.norm_eq_abs,gauss,abs_of_pos (exp_pos _)]

lemma gauss_le_decay (t : ℝ) : ‖(gauss t : ℂ)‖ ≤ decay t := by
  rw [norm_gauss,gauss,decay,exp_le_exp]
  nlinarith [sq_nonneg t]

lemma gauss_sub (t : ℝ) : ‖1-(gauss t:ℂ)‖ ≤ t^2/2 := by
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,gauss,
    abs_of_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])))]
  linarith [add_one_le_exp (-t^2/2)]

variable {P : ProbabilityMeasure ℝ} {n : ℕ} {u t : ℝ}

lemma simple_error (hP : StandardizedLaw P) (ht : 0 < t) (hy : t*length P ≤ π) :
    ‖charFun (P : Measure ℝ) t - (gauss t:ℂ)‖ ≤ ρ P*t^3 := by
  have hm := standard_iff.mp hP
  have hh := hP.norm_marginalCharFun_sub_exp_le_cubic_quartic
    (show thirdAbsoluteMoment P ≤ ρ P from le_rfl) t
  rw [abs_of_pos ht] at hh
  have hz : t ≤ 2 := by nlinarith [length_two hm,pi_lt_d4]
  apply hh.trans
  linarith only [mul_le_mul_of_nonneg_right
    (show t ≤ 2*ρ P by linarith [rho_ge_one hm]) (pow_nonneg ht.le 3),
    pow_nonneg ht.le 4]

lemma first_power (hP : StandardizedLaw P) (hn : 4 ≤ n) (ht : 0 < t)
    (hy : t*length P ≤ π) (hu : (n:ℝ)*t^2 = u^2) :
    ‖charFun (P : Measure ℝ) t ^ n - (gauss u:ℂ)‖ ≤ n * (ρ P*t^3) * wide u := by
  have ha := decay_low (standard_iff.mp hP) ht hy
  have h₁ := disk_pow (j := n-1) hu (by omega) ha
  have h₂ := disk_pow (j := n-1) hu (by omega) (gauss_le_decay t)
  rw [← gauss_pow hu]
  apply (power_gap _ _ _).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity : 0 ≤ (n:ℝ)/2))
    (simple_error hP ht hy) (norm_nonneg _) (by unfold wide; positivity)).trans
  exact le_of_eq (by ring)

lemma rem_expand {a b c : ℂ} (hn : 1 ≤ n) :
    a^n-b^n-(n:ℂ)*c*b^n = remPow a b n +
      (n:ℂ)*(a-b)*(1-b)*b^(n-1) + (n:ℂ)*(a-b-c)*b^n := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, n=k+1 := ⟨n-1,by omega⟩
  rw [remPow,Nat.add_sub_cancel,pow_succ b]
  ring

lemma rem_estimate {a b c : ℂ} (hn : 4 ≤ n) (hu : (n:ℝ)*t^2 = u^2)
    (ha : ‖a‖ ≤ decay t) (hb : ‖b‖ ≤ decay t) :
    ‖a^n-b^n-(n:ℂ)*c*b^n‖ ≤
      ((n:ℝ)^2*‖a-b‖^2 + n*‖a-b‖*‖1-b‖)*wide u + n*‖a-b-c‖*‖b^n‖ := by
  have hh := power_bound ha hb (show 2 ≤ n by omega)
  rw [rem_expand (show 1 ≤ n by omega)]
  apply (norm_add_le _ _).trans
  rw [norm_mul ((n:ℂ)*_),norm_mul (n:ℂ),Complex.norm_natCast]
  refine add_le_add ?_ le_rfl
  apply (norm_add_le _ _).trans
  rw [norm_mul _ (b^(n-1)),norm_mul _ (1-b),norm_mul (n:ℂ),Complex.norm_natCast,norm_pow,add_mul]
  exact add_le_add (hh.trans (mul_le_mul_of_nonneg_left (loose_pow hu (by omega)) (by positivity)))
    (mul_le_mul_of_nonneg_left (disk_pow hu (by omega) hb) (by positivity))

end Zolotarev.Central
