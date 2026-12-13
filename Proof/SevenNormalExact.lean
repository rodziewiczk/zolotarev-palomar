module

public import Proof.SevenNormalGrid
public import Proof.SevenNormalSandwich

@[expose] public section

/-! Clearing the Taylor denominators before comparing squares. -/

noncomputable section
namespace Zolotarev.Seven.Direct.Grid
open Tariff Real BerryEsseen Bridge
variable {a b c : ℕ}
variable {j n k i : ℕ} {x : ℝ}

lemma common_pos : 0 < (common:ℝ) := by
  exact_mod_cast (show 0 < common by decide +kernel)

lemma full_pos (hb : 0 < (b:ℝ)) : 0 < (fullG b:ℝ) := by
  rw [fullG,Nat.cast_mul,Nat.cast_pow]
  have := common_pos
  positivity

lemma factor_dvd : ∀ i : Fin 15, divG i.val ∣ common := by decide +kernel

lemma integer_term (hk : k ≤ 14) (hb : 0 < (b:ℝ)) (hx : x^2 = (a:ℝ)/b) :
    (-1:ℝ)^k*termG a b k*x = (fullG b:ℝ)*cdfTerm k x := by
  have hd : divG k ∣ common := factor_dvd ⟨k,by omega⟩
  have he : (b:ℝ)^(14-k) = (b:ℝ)^14/(b:ℝ)^k := by
    rw [eq_div_iff (pow_ne_zero _ hb.ne'),← pow_add,Nat.sub_add_cancel hk]
  rw [termG,Nat.cast_mul,Nat.cast_mul,Nat.cast_div_charZero hd,Nat.cast_pow,Nat.cast_pow,
    he,fullG,Nat.cast_mul,Nat.cast_pow,cdfTerm,pow_succ x,pow_mul,hx,div_pow,divG]
  push_cast
  ring

lemma exact_normal (hn : n ≤ 14) (hb : 0 < (b:ℝ)) (hx : x^2 = (a:ℝ)/b) :
    ((plusG a b n:ℝ)-minusG a b n)*x = (fullG b:ℝ)*cdfPartial n x := by
  rw [plusG,minusG,side_diff,Finset.sum_mul,cdfPartial,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact integer_term (by have := Finset.mem_range.mp hi; omega) hb hx

def mag (a b n : ℕ) := ((↑(plusG a b n-minusG a b n:ℕ):ℝ) / fullG b)

lemma mag_nn (a b n : ℕ) : 0 ≤ mag a b n := by unfold mag; positivity

lemma gauss_deviation (hb : 0 < (b:ℝ)) (hx : x^2 = (a:ℝ)/b) (hp : 0 ≤ x) :
    mag a b 13*x ≤ normalScale*(gaussianCDF x-1/2) ∧
    normalScale*(gaussianCDF x-1/2) ≤ mag a b 14*x := by
  have h := normal_sandwich hp
  have hd := full_pos hb
  constructor
  · rcases le_total (minusG a b 13) (plusG a b 13) with he|he
    · apply le_trans _ h.1
      rw [mag,Nat.cast_sub he,div_mul_eq_mul_div,div_le_iff₀ hd]
      exact (exact_normal (by decide : 13 ≤ 14) hb hx).trans (mul_comm _ _) |>.le
    · rw [mag,Nat.sub_eq_zero_of_le he,Nat.cast_zero,zero_div,zero_mul]
      exact mul_nonneg normalScale_pos.le (sub_nonneg.mpr (cdf_half ▸ cdf_mono hp))
  · apply h.2.trans
    have hu : (plusG a b 14:ℝ) ≤ ↑(plusG a b 14-minusG a b 14:ℕ)+(minusG a b 14:ℝ) := by
      exact_mod_cast (show plusG a b 14 ≤ plusG a b 14-minusG a b 14+minusG a b 14 by omega)
    rw [mag,div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm (cdfPartial _ _),
      ← exact_normal (by decide : 14 ≤ 14) hb hx]
    exact mul_le_mul_of_nonneg_right (by linarith only [hu]) hp

end Zolotarev.Seven.Direct.Grid
