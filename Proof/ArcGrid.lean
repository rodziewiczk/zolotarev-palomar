module

public import Proof.ArcCoeffs

@[expose] public section

/-! Exact values of the extended polynomial on the same integer grid
as the first comparison. Only the final division is rounded upward. -/

noncomputable section
namespace Zolotarev.Arc

open MeasureTheory Set Real BerryEsseen Seven.Direct Seven.Comparison
open Seven.Direct.Grid

variable {s x : ℝ} {a k : ℕ}

set_option maxRecDepth 8192
def denom := normN*whole*den^112

def cTerm (full : Bool) (m k : ℕ) := powerN (2*k) m * cosN full (2*k)
def sTerm (full : Bool) (m k : ℕ) := powerN (2*k+1) m * sinN full (2*k)

def upWave (full : Bool) (m : ℕ) (neg : Bool) :=
  let u := side (cTerm full m) 56 0 + side (sTerm full m) 56 (if neg then 1 else 0)
  let d := side (cTerm full m) 56 1 + side (sTerm full m) 56 (if neg then 0 else 1)
  (1500001500*denom + output*u - output*d) / denom + 1

def waveN (full : Bool) (i j : ℕ) :=
  let k := (j+3)*unit
  if k ≤ i then upWave full (i-k) false else upWave full (k-i) true

def height (full : Bool) (i j : ℕ) := (waveN full i j:ℝ)/output-1

lemma denom_eq : (denom:ℝ) = (normN:ℝ)*whole*den^112 := by
  have hh (a b c : ℕ) : ((a*b*c^112:ℕ):ℝ) = (a:ℝ)*b*c^112 := by push_cast; rfl
  exact hh _ _ _

lemma denom_pos : 0 < (denom:ℝ) := by
  have := whole_pos
  have := den_pos
  have hn : 0 < (normN:ℝ) := by
    rw [norm_eq,common_eq]
    have hr : 0 < (ratio:ℝ) := by norm_num [ratio]
    positivity
  rw [denom_eq]
  positivity

variable (full : Bool)

lemma cterm_eq (m : ℕ) (hk : k < 56) :
    (-1:ℝ)^k*cTerm full m k = denom*(cs k (beta*(m/unit))*cosM full (2*k)) := by
  rw [cTerm,Nat.cast_mul,power_exact (by omega),cos_exact full (by omega),denom_eq,cs]
  ring

lemma sterm_eq (m : ℕ) (hk : k < 56) :
    (-1:ℝ)^k*sTerm full m k = denom*(sn k (beta*(m/unit))*sinM full (2*k)) := by
  rw [sTerm,Nat.cast_mul,power_exact (by omega),sin_exact full hk,denom_eq,sn]
  ring

lemma c_value (m : ℕ) (neg : Bool) :
    (side (cTerm full m) 56 0:ℝ) - side (cTerm full m) 56 1 =
    (denom:ℝ) * ∑ k ∈ Finset.range 56, cs k (beta*arg m neg)*cosM full (2*k) := by
  rw [side_diff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [cterm_eq full m (Finset.mem_range.mp hk)]
  cases neg
  · rfl
  · simp only [arg,ite_true,cs,mul_neg,pow_mul,neg_sq]

lemma s_value (m : ℕ) (neg : Bool) :
    (side (sTerm full m) 56 (if neg then 1 else 0):ℝ) -
    side (sTerm full m) 56 (if neg then 0 else 1) =
    (denom:ℝ) * ∑ k ∈ Finset.range 56, sn k (beta*arg m neg)*sinM full (2*k) := by
  have hh : (side (sTerm full m) 56 0:ℝ) - side (sTerm full m) 56 1 =
      (denom:ℝ) * ∑ k ∈ Finset.range 56, sn k (beta*(m/unit))*sinM full (2*k) := by
    rw [side_diff,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ hk => sterm_eq full m (Finset.mem_range.mp hk)
  cases neg
  · exact hh
  · simp only [arg,ite_true,sub_eq_neg_add] at *
    simp only [sn,mul_neg,pow_succ _ (2*_),pow_mul,neg_sq,neg_div,neg_mul,
      Finset.sum_neg_distrib] at *
    linarith only [hh]

lemma wave_upper (m : ℕ) (neg : Bool) :
    1+combined full (arg m neg) ≤ (upWave full m neg:ℝ)/output := by
  let c := side (cTerm full m) 56
  let o := side (sTerm full m) 56
  let i := if neg then 1 else 0
  let j := if neg then 0 else 1
  let u := c 0 + o i
  let d := c 1 + o j
  have hc := c_value full m neg
  have hs := s_value full m neg
  have hv : (u:ℝ)-(d:ℝ) = denom*(combined full (arg m neg)-0.5000015) := by
    rw [combined,Finset.sum_add_distrib,add_sub_cancel_left]
    unfold u d c o i j
    rw [Nat.cast_add,Nat.cast_add]
    linarith only [hc,hs]
  have ha := round_up (1500001500*denom + output*u) (output*d) denom denom_pos
  change _ ≤ (upWave full m neg:ℝ) * denom at ha
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    show (↑(1500001500:ℕ):ℝ) = 1500001500 by norm_num] at ha
  rw [le_div_iff₀ out_pos]
  apply le_of_mul_le_mul_right _ denom_pos
  rw [output] at ha ⊢
  norm_num only [Nat.cast_ofNat] at ha ⊢
  linarith only [ha,hv]

theorem node_value (i j : ℕ) : combined full (time i-j) ≤ height full i j := by
  rw [height,waveN]
  split
  next h =>
    have he : time i-j = arg (i-(j+3)*unit) false := by
      rw [time,point,arg,ite_eq_right (by decide),Nat.cast_sub h,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
      have := unit_pos
      field_simp
      ring
    rw [he]
    linarith only [wave_upper full (i-(j+3)*unit) false]
  next h =>
    have he : time i-j = arg ((j+3)*unit-i) true := by
      rw [time,point,arg,ite_eq_left rfl,Nat.cast_sub (le_of_not_ge h),Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
      have := unit_pos
      field_simp
      ring
    rw [he]
    linarith only [wave_upper full ((j+3)*unit-i) true]

end Zolotarev.Arc
