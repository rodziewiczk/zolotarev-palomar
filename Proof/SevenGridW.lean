module

public import Proof.SevenGridSides

@[expose] public section

/-!
Each value includes an offset of one, so even negative wave values are
represented by natural numbers. The final division is rounded upward.
-/

noncomputable section
namespace Zolotarev.Seven.Direct.Grid
open Tariff
variable {j n k i : ℕ} {x : ℝ}

lemma out_pos : 0 < (output:ℝ) := by norm_num [output]
lemma unit_pos : 0 < (unit:ℝ) := by norm_num [unit]

lemma round_up (a b c : ℕ) (hc : 0 < (c:ℝ)) :
    (a:ℝ)-b ≤ (↑((a-b)/c+1:ℕ):ℝ)*c := by
  have hh : 0 < c := by exact_mod_cast hc
  have ht := FP.cast_up (a-b) hh
  rw [Nat.cast_mul] at ht
  have hu : (a:ℝ) ≤ ↑(a-b:ℕ)+(b:ℝ) := by exact_mod_cast (show a ≤ a-b+b by omega)
  linarith only [hu,ht]

lemma wave_upper (m : ℕ) (neg : Bool) :
    1+polyW (arg m neg) ≤ (upWave m neg:ℝ)/output := by
  let c := side (cTerm m) 56
  let o := side (sTerm m) 56
  let i := if neg then 1 else 0
  let j := if neg then 0 else 1
  let u := c 0 + o i
  let d := c 1 + o j
  have hc := c_value m neg
  have hs := s_value m neg
  have hv : (u:ℝ)-(d:ℝ) = scale*(polyW (arg m neg)-0.500001) := by
    rw [polyW,Finset.sum_add_distrib,add_sub_cancel_left]
    unfold u d c o i j
    rw [Nat.cast_add,Nat.cast_add]
    linarith only [hc,hs]
  have ha := round_up (1500001000*scale + output*u) (output*d) scale scale_pos
  change _ ≤ (upWave m neg:ℝ) * scale at ha
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    show (↑(1500001000:ℕ):ℝ) = 1500001000 by norm_num] at ha
  rw [le_div_iff₀ out_pos]
  apply le_of_mul_le_mul_right _ scale_pos
  rw [output] at ha ⊢
  norm_num only [Nat.cast_ofNat] at ha ⊢
  linarith only [ha,hv]

def point (i : ℕ) : ℝ := (i:ℝ)/unit
def time (i : ℕ) := point i - 3
def height (i j : ℕ) := (waveN i j:ℝ)/output-1

theorem node_value (i j : ℕ) : polyW (time i-j) ≤ height i j := by
  rw [height,waveN]
  split
  next h =>
    have he : time i-j = arg (i-(j+3)*unit) false := by
      rw [time,point,arg,ite_eq_right (by decide),Nat.cast_sub h,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
      have := unit_pos
      field_simp
      ring
    rw [he]
    linarith only [wave_upper (i-(j+3)*unit) false]
  next h =>
    have he : time i-j = arg ((j+3)*unit-i) true := by
      rw [time,point,arg,ite_eq_left rfl,Nat.cast_sub (le_of_not_ge h),Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
      have := unit_pos
      field_simp
      ring
    rw [he]
    linarith only [wave_upper ((j+3)*unit-i) true]

end Zolotarev.Seven.Direct.Grid
