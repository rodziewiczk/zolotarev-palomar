module

public import Proof.TailPrice

@[expose] public section

/-! The two tail estimates attain their maximum at the first index. -/
noncomputable section
namespace Zolotarev.Projection
open Real Set
variable {v y p z : ℝ}
open Seven.Comparison BerryEsseen
open Seven.Direct (gen phaseAt)
variable {u s w : ℝ} {n : ℕ}
open Filter MeasureTheory
open scoped Topology
variable {m : ℕ} {a b : ℝ}

lemma geometric_decrease (hm : 19 ≤ m) (hn : m ≤ n) (ha : a ∈ Icc (0:ℝ) 0.8) :
    n*√(n:ℝ)*a^n ≤ m*√(m:ℝ)*a^m := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih =>
    have hn' : 19 ≤ (n:ℝ) := by exact_mod_cast hm.trans h
    have hs : √((n:ℝ)+1) ≤ 1.1*√(n:ℝ) := by
      rw [sqrt_le_iff,sq,mul_mul_mul_comm,← sq (√(n:ℝ)),sq_sqrt (by positivity)]
      exact ⟨by positivity,by linarith⟩
    have ha' := ha.1
    apply le_trans _ ih
    rw [Nat.cast_succ,pow_succ,show ((n:ℝ)+1)*√((n:ℝ)+1)*(a^n*a) =
      (((n:ℝ)+1)*a*√((n:ℝ)+1))*a^n by ring]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply le_trans (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ ((n:ℝ)+1)*a))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [ha.2]) (sqrt_nonneg _)

lemma flat_decrease (hm : 19 ≤ m) (hn : m ≤ n) (ha : 0.13 ≤ a)
    (hv : v ∈ Icc a (1/4)) :
    n*((π-2)*radius n v*(2*rim n v)) ≤ 1.15*(m*√(m:ℝ)*rim m a) := by
  have hp := Real.pi_gt_three
  have hr : 2*radius n v ≤ √(n:ℝ) := by
    have h : 0 < v := by linarith [hv.1]
    have he : (2*radius n v)^2 ≤ (n:ℝ) := by
      rw [radius,mul_pow,sq_sqrt (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hv.2 (Nat.cast_nonneg (α := ℝ) n)]
    exact le_sqrt_of_sq_le he
  have hf : √(1-2.8*a) ∈ Icc (0:ℝ) 0.8 := by
    refine ⟨sqrt_nonneg _,?_⟩
    rw [sqrt_le_iff]
    constructor <;> linarith
  have hs : rim n v ≤ rim n a :=
    pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt (by linarith [hv.1])) _
  have ht : 0 ≤ rim n v := by unfold rim; positivity
  rw [show (n:ℝ)*((π-2)*radius n v*(2*rim n v)) = (π-2)*(n*(2*radius n v)*rim n v) by ring]
  apply le_trans _ (mul_le_mul_of_nonneg_left (geometric_decrease hm hn hf) (by norm_num : (0:ℝ) ≤ 1.15))
  have hr' : 0 ≤ radius n v := sqrt_nonneg _
  exact mul_le_mul (by linarith [pi_lt_d2]) (mul_le_mul (mul_le_mul_of_nonneg_left hr
    (by positivity)) hs ht (by positivity)) (by positivity) (by norm_num)

end Zolotarev.Projection
