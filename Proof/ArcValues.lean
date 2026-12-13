module

public import Proof.ArcBoxes

@[expose] public section

/-! Both surfaces admit a common enclosure on a box. -/

noncomputable section
namespace Zolotarev.Arc
open Real MeasureTheory Set Seven.Direct Seven.Direct.Grid Seven.Tariff Seven.Comparison
variable {p i j k l r e : ℕ} {u t U : ℝ} {b : Bool}


def cost (l r i j : ℕ) :=
  (144*(point r-point l)^2+6*(time j-time i)^2)/4

variable (m : Model) (full : Bool)

lemma mix_upper (hn : m.n ≤ 4) (hp : point p ∈ band) (hi : time i ∈ Icc (0:ℝ) 2) :
    (baseN m:ℝ)*(1+level m full (point p) (time i)) ≤ mix m full p i := by
  rw [level_sum,mix,cast_tiles]
  nth_rw 1 [← mass_sum m (point p)]
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  have hk' : (k:ℝ) ≤ 4 := by exact_mod_cast (show k ≤ 4 by have := Finset.mem_range.mp hk; omega)
  have hx : |time i-k| ≤ 5 := by rw [abs_le]; constructor <;> linarith [hi.1,hi.2,Nat.cast_nonneg (α := ℝ) k]
  rw [Nat.cast_mul,mass_eq m hp,baseN,Nat.cast_mul,Nat.cast_pow]
  have hh' := (le_div_iff₀ out_pos).mp (show W full (time i-k)+1 ≤ (waveN full i k:ℝ)/output by have hh := upper full hx; unfold height at hh; linarith)
  linarith only [mul_le_mul_of_nonneg_left hh' (mul_nonneg (pow_nonneg unit_pos.le m.n) (mass_nonneg m hp k))]


lemma node_upper (hn : m.n ≤ 4) (hp : point p ∈ band) (hi : time i ∈ Icc (0:ℝ) 2) :
    (baseN m:ℝ)*surface m full (point p) (time i)+bottomN m p i ≤ highN m full p i := by
  have hw := mix_upper m full hn hp hi
  have he := (div_le_iff₀ out_pos).mp (floor_ok m (p_valid hp).1 (p_valid hp).2 i)
  have hg := mul_le_mul_of_nonneg_left he (pow_nonneg unit_pos.le m.n)
  have hh : (baseN m:ℝ)*normalAt m (point p) (time i) ≥ (unit:ℝ)^m.n * floorN m p i := by
    rw [baseN,Nat.cast_mul,Nat.cast_pow]
    linarith only [hg]
  rw [surface,highN,bottomN,Nat.cast_add,Nat.cast_mul (m.offset+_),Nat.cast_add,Nat.cast_pow]
  linarith only [hw,hh,penalty_identity m hp]

lemma cost_eq (hl : l ≤ r) (hi : i ≤ j) :
    (errorN m l r i j:ℝ) = baseN m*cost l r i j := by
  have := unit_pos
  rw [errorN,cost,time,time,point,point,point,point,baseN,output]
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,
    Nat.cast_sub hl,Nat.cast_sub hi,unit_split m]
  field_simp
  ring


lemma cost_value (hp : u ∈ Icc (point l) (point r)) (ht : t ∈ Icc (time i) (time j)) :
    (errorN m l r i j:ℝ)/baseN m = cost l r i j := by
  have hl : l ≤ r := by
    have hh := hp.1.trans hp.2
    rw [point,point,div_le_div_iff_of_pos_right unit_pos] at hh
    exact_mod_cast hh
  have hi : i ≤ j := by
    have hh := ht.1.trans ht.2
    rw [time,time,sub_le_sub_iff_right,point,point,div_le_div_iff_of_pos_right unit_pos] at hh
    exact_mod_cast hh
  rw [cost_eq m hl hi,mul_div_cancel_left₀ _ (base_pos m).ne']


end Zolotarev.Arc
