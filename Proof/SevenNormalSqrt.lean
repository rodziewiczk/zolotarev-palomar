module

public import Proof.SevenNormalExact

@[expose] public section

/-! The integer square root is applied after squaring the full
deviation from the midpoint of the CDF. -/

noncomputable section
namespace Zolotarev.Seven.Direct.Grid
open Tariff Real BerryEsseen Bridge
variable {a b c : ℕ}
variable {j n k i : ℕ} {x : ℝ}

lemma root_interval (i j : ℕ) (hj : 0 < (j:ℝ)) :
    ((↑(i/j:ℕ).sqrt:ℝ))^2 ≤ (i:ℝ)/j ∧
    (i:ℝ)/j ≤ ((↑(i/j:ℕ).sqrt:ℝ)+1)^2 := by
  rw [le_div_iff₀ hj,div_le_iff₀ hj]
  have h : 0 < j := by exact_mod_cast hj
  constructor
  · exact_mod_cast (Nat.mul_le_mul_right j (Nat.sqrt_le' (i/j))).trans (Nat.div_mul_le_self i j)
  · have hh : i ≤ ((i/j).sqrt+1)^2*j := by
      have hh := Nat.mul_le_mul_right j (Nat.lt_succ_sqrt' (i/j))
      rw [Nat.succ_eq_add_one,Nat.succ_eq_add_one] at hh
      have hi := Nat.lt_div_mul_add (a := i) h
      rw [Nat.add_mul,one_mul] at hh
      exact hi.le.trans hh
    exact_mod_cast hh

lemma ratio_interval (n : ℕ) (hb : 0 < (b:ℝ)) (hx : x^2 = (a:ℝ)/b) (hc : 0 < (c:ℝ)) :
    (↑(gSize a b n c):ℝ)^2 ≤ (mag a b n * x * output)^2 / (c/10000000) ∧
    (mag a b n * x * output)^2 / (c/10000000) ≤ (↑(gSize a b n c)+1:ℝ)^2 := by
  let i := a*(plusG a b n - minusG a b n)^2*output^2*10000000
  let j := b*fullG b^2*c
  have hd := full_pos hb
  have hh : (mag a b n * x * output)^2 / (c/10000000) = (i:ℝ)/j := by
    unfold i j mag
    rw [mul_pow,mul_pow,hx,div_pow]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
  rw [hh]
  apply root_interval
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  positivity

lemma pi_scale : (62831853:ℝ)/10000000 ≤ normalScale^2 ∧
    normalScale^2 ≤ (62831854:ℝ)/10000000 := by
  rw [normalScale,sq_sqrt (by positivity)]
  constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]

lemma lower_dev (hb : 0 < (b:ℝ)) (hx : x^2 = (a:ℝ)/b) (hp : 0 ≤ x) :
    (gSize a b 13 62831854:ℝ) ≤ (gaussianCDF x - 1/2)*output := by
  have ht := (ratio_interval 13 hb hx (by norm_num : 0 < (↑(62831854:ℕ):ℝ))).1
  rw [Nat.cast_ofNat,le_div_iff₀ (by norm_num : (0:ℝ) < 62831854/10000000)] at ht
  have hh := (mul_le_mul_of_nonneg_left pi_scale.2 (sq_nonneg _)).trans ht
  rw [← mul_pow] at hh
  have hd := le_of_sq_le_sq hh (mul_nonneg (mul_nonneg (mag_nn _ _ _) hp) out_pos.le)
  have he := (gauss_deviation hb hx hp).1
  apply le_of_mul_le_mul_right _ normalScale_pos
  linarith only [hd,mul_le_mul_of_nonneg_right he out_pos.le]

lemma upper_dev (hb : 0 < (b:ℝ)) (hx : x^2 = (a:ℝ)/b) (hp : 0 ≤ x) :
    (gaussianCDF x - 1/2)*output ≤ (↑(gSize a b 14 62831853):ℝ)+1 := by
  have ht := (ratio_interval 14 hb hx (by norm_num : 0 < (↑(62831853:ℕ):ℝ))).2
  rw [Nat.cast_ofNat,div_le_iff₀ (by norm_num : (0:ℝ) < 62831853/10000000)] at ht
  have hh := ht.trans (mul_le_mul_of_nonneg_left pi_scale.1 (sq_nonneg _))
  rw [← mul_pow] at hh
  have hd := le_of_sq_le_sq hh (mul_nonneg (by positivity) normalScale_pos.le)
  have he := (gauss_deviation hb hx hp).2
  apply le_of_mul_le_mul_right _ normalScale_pos
  linarith only [hd,mul_le_mul_of_nonneg_right he out_pos.le]

end Zolotarev.Seven.Direct.Grid
