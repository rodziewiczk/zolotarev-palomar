module

public import Proof.SevenNormalSqrt

@[expose] public section

/-! A lower bound for the normal CDF at the exact standardized
displacement of each pair of integer indices. -/

noncomputable section
namespace Zolotarev.Seven.Direct.Grid
open Tariff Real BerryEsseen Bridge
variable {a b c : ℕ}
variable {j n k i : ℕ} {x : ℝ}

lemma positive_node (hb : 0 < (b:ℝ)) (hx : x^2 = (a:ℝ)/b) (hp : 0 ≤ x) :
    (gaussianN a b false:ℝ) ≤ gaussianCDF x * output := by
  by_cases h : 4*b ≤ a
  · have hh : 4*(b:ℝ) ≤ a := by exact_mod_cast h
    have hu := upper_tail (by nlinarith only [hp,
      (show (4:ℝ) ≤ x^2 by rw [hx,le_div_iff₀ hb]; exact hh)] : 2 ≤ x)
    norm_num [gaussianN,h,output]
    linarith only [hu]
  · have hu := lower_dev hb hx hp
    rw [gaussianN,ite_eq_right (by decide : false ≠ true),ite_eq_right h,Nat.cast_add]
    norm_num only [output,Nat.cast_ofNat] at hu ⊢
    linarith only [hu]

lemma negative_node (hb : 0 < (b:ℝ)) (hx : x^2 = (a:ℝ)/b) (hp : x ≤ 0) :
    (gaussianN a b true:ℝ) ≤ gaussianCDF x * output := by
  have he := upper_dev hb (show (-x)^2 = (a:ℝ)/b by rw [neg_sq,hx]) (neg_nonneg.mpr hp)
  rw [gaussianCDF_neg] at he
  rw [gaussianN,ite_eq_left rfl]
  rcases le_total (gSize a b 14 62831853+1) 500000000 with hh|hh
  · rw [Nat.cast_sub hh,Nat.cast_add,Nat.cast_one]
    norm_num only [output,Nat.cast_ofNat] at he ⊢
    linarith only [he]
  · rw [Nat.sub_eq_zero_of_le hh,Nat.cast_zero]
    exact mul_nonneg (cdf_nonneg _) out_pos.le

end Zolotarev.Seven.Direct.Grid

namespace Zolotarev.Seven.Direct
open Real BerryEsseen

variable (m : Model)

def variance (p : ℝ) := (m.n:ℝ)*p*(1-p)
def argument (p t : ℝ) := (t-m.n*p)/√(variance m p)
def normalAt (p t : ℝ) := gaussianCDF (argument m p t)

namespace Grid
variable {p i : ℕ}

lemma unit_domain (hp : 0 < p) (hu : p < unit) : 0 < (vNat m p:ℝ) := by
  exact_mod_cast (show 0 < vNat m p by have h : 0 < m.n := lt_of_lt_of_le (by decide) m.lo; unfold vNat; exact Nat.mul_pos (by positivity) (Nat.sub_pos_of_lt hu))

lemma scaled_argument (hp : 0 < p) (hu : p < unit) (i : ℕ) :
    argument m (point p) (time i) = ((i:ℝ)-centre m p)/√(vNat m p) := by
  have hs := unit_pos
  have ht := unit_domain m hp hu
  have he : variance m (point p) = (vNat m p:ℝ)/unit^2 := by
    rw [variance,point,vNat,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hu.le]
    field_simp
  rw [argument,he,Real.sqrt_div ht.le,Real.sqrt_sq hs.le,time,point,point,centre]
  push_cast
  field_simp
  ring

theorem floor_ok (hp : 0 < p) (hu : p < unit) (i : ℕ) :
    (floorN m p i:ℝ)/output ≤ normalAt m (point p) (time i) := by
  rw [normalAt,scaled_argument m hp hu,div_le_iff₀ out_pos,floorN]
  have hv := unit_domain m hp hu
  split
  next h =>
    apply positive_node hv
    · rw [div_pow,sq_sqrt hv.le,Nat.cast_pow,Nat.cast_sub h]
    · exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (sqrt_nonneg _)
  next h =>
    apply negative_node hv
    · rw [div_pow,sq_sqrt hv.le,Nat.cast_pow,Nat.cast_sub (le_of_not_ge h),sub_sq_comm]
    · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
        (by exact_mod_cast le_of_not_ge h)) (sqrt_nonneg _)

end Grid
end Zolotarev.Seven.Direct
