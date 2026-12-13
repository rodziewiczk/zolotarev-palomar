module

public import Proof.SevenIntegratedWave
public import Proof.SevenDirectGrid

@[expose] public section

/-!
The common denominator 140! clears every monomial integral as well
as all factorials in the Taylor approximation. No rational division is
rounded in the coefficient calculation.
-/

noncomputable section
namespace Zolotarev.Seven.Direct.Grid
open Tariff
variable {j n k i : ℕ} {x : ℝ}

set_option maxRecDepth 4096

lemma whole_eq : whole = Nat.factorial 140 := by decide +kernel

lemma whole_pos : 0 < (whole:ℝ) := by
  rw [whole_eq]
  exact_mod_cast Nat.factorial_pos 140

lemma whole_dvd (hj : j+2 ≤ 140) : (j+1)*(j+2) ∣ whole := by
  rw [whole_eq]
  apply dvd_trans _ (Nat.factorial_dvd_factorial hj)
  rw [Nat.factorial_succ (j+1),Nat.factorial_succ j,mul_comm (j+1) (j+2),← mul_assoc]
  exact dvd_mul_right _ _

lemma cm_exact (hj : j+2 ≤ 140) : (cmN j:ℝ) = 4*whole*cm j := by
  rw [cmN,Nat.cast_mul,Nat.cast_div_charZero (whole_dvd hj),cm]
  push_cast
  field_simp

lemma mom_eq : (momScale:ℝ) = 4*(whole:ℝ)*10^12 := by
  have h (z : ℕ) : ((4*z*10^12:ℕ):ℝ) = 4*(z:ℝ)*10^12 := by norm_num
  exact h whole

set_option maxHeartbeats 800000 in
lemma adjust_exact (hj : j ≤ 112) :
    (adjustN j:ℝ) = (momScale:ℝ)*momentD j := by
  rw [adjustN,mom_eq,momentD]
  push_cast
  rw [cm_exact (j := j+1) (by omega),
      cm_exact (j := j+3) (by omega),
      cm_exact (j := j+5) (by omega),
      cm_exact (j := j+7) (by omega),
      cm_exact (j := j+9) (by omega),
      cm_exact (j := j+11) (by omega),
      cm_exact (j := j+13) (by omega),
      cm_exact (j := j+15) (by omega),
      cm_exact (j := j+17) (by omega),
      cm_exact (j := j+19) (by omega),
      cm_exact (j := j+21) (by omega),
      cm_exact (j := j+23) (by omega)]
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma signs : ∀ i : Fin 56, adjustN (2*i.val+1) ≤ 2*636619772370*(whole/(2*i.val+1)) := by
  decide +kernel

lemma sm_exact (hj : j < 56) : (smN (2*j):ℝ) = (momScale:ℝ)*sm (2*j) := by
  have hd : 2*j+1 ∣ whole := by rw [whole_eq]; exact Nat.dvd_factorial (by omega) (by omega)
  rw [smN,Nat.cast_sub (signs ⟨j,hj⟩),adjust_exact (by omega),sm,Nat.cast_mul,
    Nat.cast_div_charZero hd,mom_eq,reciprocal]
  push_cast
  field_simp
  ring

lemma den_pos : 0 < (den:ℝ) := by norm_num [den,unit]
lemma scale_pos : 0 < (scale:ℝ) := by
  exact_mod_cast (show 0 < scale by decide +kernel)

lemma power_exact (hj : j ≤ 112) (m : ℕ) :
    (powerN j m:ℝ) = (whole:ℝ)*den^112 * (beta*(m/unit))^j / j.factorial := by
  have hd : j.factorial ∣ whole := by rw [whole_eq]; exact Nat.factorial_dvd_factorial (by omega)
  rw [powerN,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_div_charZero hd,Nat.cast_pow,
    Nat.cast_pow]
  have hh : (den:ℝ)^(112-j) = (den:ℝ)^112 / (den:ℝ)^j := by
    rw [eq_div_iff (pow_ne_zero _ den_pos.ne'),← pow_add,Nat.sub_add_cancel hj]
  rw [hh,Nat.cast_mul]
  have ht : (↑(31415926536:ℕ):ℝ)*m = (den:ℝ)*(beta*(m/unit)) := by
    norm_num [den,beta,unit]; ring
  rw [ht,mul_pow (den:ℝ)]
  have := den_pos
  field_simp

end Zolotarev.Seven.Direct.Grid
