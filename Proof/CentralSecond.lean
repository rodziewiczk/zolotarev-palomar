module

public import Proof.CentralTelescope

@[expose] public section

noncomputable section
namespace Zolotarev.Central
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Bridge

variable {P : ProbabilityMeasure ℝ} {n : ℕ} {u t : ℝ}

lemma gauss_le_wide (u : ℝ) : gauss u ≤ wide u := by
  rw [gauss,wide,exp_le_exp]
  linarith [sq_nonneg u]

theorem second_power (hP : StandardizedLaw P) (hn : 4 ≤ n) (ht : 0 < t)
    (hy : t*length P ≤ π) (hu : (n:ℝ)*t^2 = u^2) :
    ‖charFun (P : Measure ℝ) t ^ n - (gauss u:ℂ) -
        (n:ℂ) * thirdTerm P t * (gauss u:ℂ)‖ ≤
      ((n:ℝ)^2*ρ P^2*t^6 + 2*n*ρ P^2*t^4)*wide u + n*(excess P*t^3/6)*gauss u := by
  have hm := standard_iff.mp hP
  have hr : 0 < ρ P := zero_lt_one.trans_le (rho_ge_one hm)
  have hw : 0 < wide u := exp_pos _
  have hg : 0 < gauss u := exp_pos _
  have ha := decay_low hm ht hy
  have hh := simple_error hP ht hy
  have he : t ≤ 2*ρ P := by nlinarith [length_two hm,pi_lt_d4,rho_ge_one hm]
  have hi := rem_estimate (c := thirdTerm P t) hn hu ha (gauss_le_decay t)
  rw [gauss_pow hu,norm_gauss] at hi
  apply hi.trans
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh 2)
      (sq_nonneg (n:ℝ))) hw.le
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) n))
    (gauss_sub t) (norm_nonneg _) (by positivity)) hw.le
  have h₃ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (one_term hm ht.le) (Nat.cast_nonneg (α := ℝ) n)) hg.le
  change _ * ‖charFun (P : Measure ℝ) t - (gauss t:ℂ) - thirdTerm P t‖ * _ ≤ _ at h₃
  have h₄ := mul_le_mul_of_nonneg_left he
    (show 0 ≤ (n:ℝ)*ρ P*t^4*wide u by positivity)
  have h₅ := mul_le_mul_of_nonneg_left (gauss_le_wide u)
    (show 0 ≤ (n:ℝ)*ρ P^2*t^4 by positivity)
  linarith only [h₁,h₂,h₃,h₄,h₅]

def ratio (μ : Measure ℝ) (n : ℕ) := ρ μ / √n
def correction (μ : Measure ℝ) (n : ℕ) (u : ℝ) :=
  skew μ / √n * (u^3/6) * gauss u
def sumWave (μ : Measure ℝ) (n : ℕ) (u : ℝ) := charFun μ (u/√n)^n

lemma rescale_third (hn : 0 < n) :
    (n:ℝ)*(u/√n)^3 = u^3/√n := by
  have hs : √n^2 = (n:ℝ) := sq_sqrt (by positivity)
  field_simp
  rw [hs,mul_comm]

lemma second_scaled (hP : StandardizedLaw P) (hn : 4 ≤ n) (hu : 0 < u)
    (hy : u/√n*length P ≤ π) :
    ‖sumWave P n u - (gauss u:ℂ) + Complex.I*(correction P n u : ℂ)‖ ≤
      ratio P n ^2*(u^6 + 2*u^4)*wide u + excess P/√n*(u^3/6)*gauss u := by
  have hn' : 0 < n := by omega
  have hq : (n:ℝ)*(u/√n)^2 = u^2 := by rw [div_pow,sq_sqrt (by positivity)];field_simp
  have h := second_power hP hn (by positivity) hy hq
  have hc : (n:ℂ)*thirdTerm P (u/√n)*(gauss u:ℂ) =
      -(Complex.I*(correction P n u:ℂ)) := by
    have hh := congrArg (fun z : ℝ => (z:ℂ)) (rescale_third (u := u) hn')
    unfold thirdTerm correction
    push_cast at hh ⊢
    linear_combination -(Complex.I*(skew P:ℂ)*(gauss u:ℂ)/6)*hh
  rw [hc,sub_neg_eq_add] at h
  apply h.trans
  apply le_of_eq
  unfold ratio
  have h₄ : (n:ℝ)*(u/√n)^4 = u^4/(√n)^2 := by
    rw [show (u/√n)^4 = (u/√n)^2*(u/√n)^2 by ring,← mul_assoc,hq,div_pow];ring
  have h₆ : (n:ℝ)^2*(u/√n)^6 = u^6/(√n)^2 := by
    convert congrArg (fun y : ℝ => y^2) (rescale_third (u := u) hn') using 1 <;> ring
  linear_combination (ρ P^2*wide u)*h₆ + (2*ρ P^2*wide u)*h₄ +
    (excess P * gauss u/6)*(rescale_third (u := u) hn')

lemma first_scaled (hP : StandardizedLaw P) (hn : 4 ≤ n) (hu : 0 < u)
    (hy : u/√n*length P ≤ π) :
    ‖sumWave P n u - (gauss u:ℂ)‖ ≤ ratio P n * u^3 * wide u := by
  have hn' : 0 < n := by omega
  have hq : (n:ℝ)*(u/√n)^2 = u^2 := by rw [div_pow,sq_sqrt (by positivity)];field_simp
  apply (first_power hP hn (by positivity) hy hq).trans
  unfold ratio
  apply le_of_eq
  linear_combination (ρ P * wide u)*(rescale_third (u := u) hn')

end Zolotarev.Central
