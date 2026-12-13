module

public import Proof.SevenGridMoments

@[expose] public section

/-! Exact signed evaluations of the two polynomial components. -/

noncomputable section
namespace Zolotarev.Seven.Direct.Grid
open Tariff
variable {j n k i : ℕ} {x : ℝ}

lemma scale_eq : (scale:ℝ) = (momScale:ℝ)*whole*den^112 := by
  have hh (a b c : ℕ) : ((a*b*c^112:ℕ):ℝ) = (a:ℝ)*b*c^112 := by push_cast; rfl
  exact hh _ _ _

lemma cast_tiles (f : ℕ → ℕ) (n : ℕ) :
    (addTiles f n:ℝ) = ∑ k ∈ Finset.range n, (f k:ℝ) := by
  induction n with
  | zero => simp [addTiles]
  | succ n ih => rw [addTiles,Nat.cast_add,ih,Finset.sum_range_succ]

lemma side_diff (f : ℕ → ℕ) (n : ℕ) :
    (side f n 0:ℝ) - side f n 1 = ∑ k ∈ Finset.range n, (-1:ℝ)^k*f k := by
  rw [side,side,cast_tiles,cast_tiles,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hh : (-1:ℝ)^k = (-1:ℝ)^(k%2) := by
    conv_lhs => rw [← Nat.mod_add_div k 2,pow_add,pow_mul]
    norm_num
  rw [hh]
  rcases (show k%2=0 ∨ k%2=1 by omega) with he|he <;> simp [he]

lemma cterm_eq (m : ℕ) (hk : k < 56) :
    (-1:ℝ)^k*cTerm m k = scale*(cs k (beta*(m/unit))*cm (2*k)) := by
  rw [cTerm,Nat.cast_mul,power_exact (by omega),Nat.cast_mul,cm_exact (by omega),scale_eq,mom_eq,cs]
  rw [show (↑(10^12:ℕ):ℝ) = 10^12 by norm_num]
  ring

lemma sterm_eq (m : ℕ) (hk : k < 56) :
    (-1:ℝ)^k*sTerm m k = scale*(sn k (beta*(m/unit))*sm (2*k)) := by
  rw [sTerm,Nat.cast_mul,power_exact (by omega),sm_exact hk,scale_eq,sn]
  ring

def arg (m : ℕ) (neg : Bool) : ℝ := if neg then -((m:ℝ)/unit) else (m:ℝ)/unit

lemma c_value (m : ℕ) (neg : Bool) :
    (side (cTerm m) 56 0:ℝ) - side (cTerm m) 56 1 =
    (scale:ℝ) * ∑ k ∈ Finset.range 56, cs k (beta*arg m neg)*cm (2*k) := by
  rw [side_diff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [cterm_eq m (Finset.mem_range.mp hk)]
  cases neg
  · rfl
  · simp only [arg,ite_true,cs,mul_neg,pow_mul,neg_sq]

lemma s_value (m : ℕ) (neg : Bool) :
    (side (sTerm m) 56 (if neg then 1 else 0):ℝ) -
    side (sTerm m) 56 (if neg then 0 else 1) =
    (scale:ℝ) * ∑ k ∈ Finset.range 56, sn k (beta*arg m neg)*sm (2*k) := by
  have hh : (side (sTerm m) 56 0:ℝ) - side (sTerm m) 56 1 =
      (scale:ℝ) * ∑ k ∈ Finset.range 56, sn k (beta*(m/unit))*sm (2*k) := by
    rw [side_diff,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ hk => sterm_eq m (Finset.mem_range.mp hk)
  cases neg
  · exact hh
  · simp only [arg,ite_true,sub_eq_neg_add] at *
    simp only [sn,mul_neg,pow_succ _ (2*_),pow_mul,neg_sq,neg_div,neg_mul,
      Finset.sum_neg_distrib] at *
    linarith only [hh]

end Zolotarev.Seven.Direct.Grid
