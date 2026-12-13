module

public import Proof.Seven.Close

@[expose] public section

namespace Zolotarev.Seven
open Finset
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem binom_steps : every (fun i => decide
    (choose (i+1) * ((i+1:ℕ):ℤ) = choose i * ((416-i:ℕ):ℤ))) 416 = true := by
  decide +kernel

theorem binom_exact (i : ℕ) (hi : i ≤ 416) : choose i = (Nat.choose 416 i:ℤ) := by
  induction i with
  | zero =>
    decide +kernel
  | succ i ih =>
    have hh := of_decide_eq_true ((every_iff _ _).mp binom_steps i hi)
    apply mul_right_cancel₀ (show ((i+1:ℕ):ℤ) ≠ 0 by positivity)
    rw [hh, ih (by omega)]
    exact_mod_cast (Nat.choose_succ_right_eq 416 i).symm

noncomputable section

def weight (t : ℝ) (i : ℕ) : ℝ :=
  t^i*(1-t)^(416-i)*Nat.choose 416 i

def ctrl (c : Cell) (t : ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ range 417, weight t i * c.get j i

def raw (p : ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ range 417, (inputCoeff j i:ℝ)*p^i

def atPoint (c : Cell) (t : ℝ) := (c.left*(1-t)+c.right*t)/16000

theorem partition (t : ℝ) : ∑ i ∈ range 417, weight t i = 1 := by
  have hh := add_pow t (1-t) 416
  rw [show t+(1-t)=1 by ring,one_pow] at hh
  exact hh.symm

theorem weight_nonneg {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (i : ℕ) :
    0 ≤ weight t i :=
  mul_nonneg (mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg (sub_nonneg.mpr ht.2) _))
    (Nat.cast_nonneg _)

theorem below_zero {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (f : ℕ → ℝ)
    (hf : ∀ i < 417, f i < 0) : ∑ i ∈ range 417, weight t i * f i < 0 := by
  have hex : ∃ i ∈ range 417, 0 < weight t i := by
    by_contra! h
    have hh := sum_nonpos h
    rw [partition] at hh
    norm_num at hh
  obtain ⟨i,hi,hpos⟩ := hex
  exact sum_neg' (fun j hj => mul_nonpos_of_nonneg_of_nonpos (weight_nonneg ht j)
    (hf j (mem_range.mp hj)).le) ⟨i,hi,mul_neg_of_pos_of_neg hpos (hf i (mem_range.mp hi))⟩

theorem target_eq (c : Cell) (t : ℝ) (j : ℕ) :
    target c j (1-t) t = 16000^416 * ctrl c t j := by
  rw [target,H_form,form,ctrl]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hh : i ≤ 416 := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.sub_sub_self hh,tabCoeff,binom_exact i hh,Int.cast_mul,Int.cast_natCast,weight]
  ring

lemma dehomogenize {i n : ℕ} (hi : i ≤ n) (p s : ℝ) :
    s^(n-i)*(p*s)^i = s^n*p^i := by
  rw [mul_pow,mul_comm (p^i),← mul_assoc,← pow_add,Nat.sub_add_cancel hi]

theorem source_eq (c : Cell) (t : ℝ) (j : ℕ) :
    source c j (1-t) t = 16000^416 * raw (atPoint c t) j := by
  have e : (c.left:ℝ)*(1-t) + c.right*t = atPoint c t * 16000 := by
    unfold atPoint
    rw [div_mul_cancel₀ _ (by norm_num)]
  rw [source,H_form,form,raw,show 1-t+t=1 by ring,mul_one,e,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hh : i ≤ 416 := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.sub_sub_self hh, mul_assoc, dehomogenize hh, mul_left_comm]

theorem enclosure {c : Cell} {t : ℝ} {j : ℕ}
    (hc : allClose c = true) (hl : c.left ≤ 16000) (hr : c.right ≤ 16000)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hj : j < 14) :
    |raw (atPoint c t) j - ctrl c t j| ≤ 10000 := by
  have hh := close_sound ((every_iff _ _).mp hc j hj) hl hr (sub_nonneg.mpr ht.2) ht.1
  rw [source_eq,target_eq,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (16000:ℝ)^416),
    slack,show 1-t+t=1 by ring,mul_one,mul_comm (10000:ℝ)] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

end
end Zolotarev.Seven
