module

public import Proof.Zolotarev.Switch

@[expose] public section

/-!
Switching from an arbitrary fixed index and the exact deterministic
overshoot. The index of a changing column is zero-based.
-/

noncomputable section
namespace Zolotarev.Cut

variable {n : ℕ} {Ω : Type*}

def fixed (k : ℕ) (i : Fin n) : ℝ := if i.val < k then 1 else 0

def diff (U : Columns n Ω) (η t : ℝ) (k : ℕ) (i : Fin n) (ω : Ω) :=
  I U η t i ω - fixed k i

def excessStep (U : Columns n Ω) (η t : ℝ) (i : Fin n) (ω : Ω) :=
  I U η t i ω * max ((U i ω).2 - η - (t-D U η i ω)) 0

def overshoot (U : Columns n Ω) (η t : ℝ) (ω : Ω) :=
  ∑ i, excessStep U η t i ω

lemma excessStep_nonneg (U : Columns n Ω) (η t : ℝ) (i : Fin n) (ω : Ω) :
    0 ≤ excessStep U η t i ω := by
  apply mul_nonneg _ (le_max_right _ _)
  unfold I gate
  split <;> norm_num

lemma overshoot_nonneg (U : Columns n Ω) (η t : ℝ) (ω : Ω) :
    0 ≤ overshoot U η t ω :=
  Finset.sum_nonneg fun i _ => excessStep_nonneg U η t i ω

variable {U : Columns n Ω} {η t : ℝ} {ω : Ω} {j k : ℕ}

theorem shift (ho : Ordered U η ω) (hj : j ≤ n) (hs : T U j ω ≤ t) :
    (j:ℝ) ≤ t - stopped U η t ω + overshoot U η t ω := by
  have hj' : j ≤ L U η t ω := by
    by_contra! h
    let i : Fin n := ⟨L U η t ω,h.trans_le hj⟩
    have hh : T U (i.val+1) ω ≤ T U j ω := T_mono ho h
    have hi := (prefix_iff ho i).mp ((sandwich ho i).2.trans (hh.trans hs))
    exact (lt_irrefl _) hi
  rcases hj'.eq_or_lt with he|he
  · rw [he] at hs ⊢
    unfold stopped
    unfold T at hs
    linarith [overshoot_nonneg U η t ω]
  · have hl := L_le U η t ω
    let i : Fin n := ⟨L U η t ω-1,by omega⟩
    have hi : i.val + 1 = L U η t ω := by unfold i; simp; omega
    have hu : i.val < L U η t ω := by omega
    have hv : (j:ℝ) ≤ i.val := by exact_mod_cast (show j ≤ i.val by omega)
    have hm : excessStep U η t i ω ≤ overshoot U η t ω :=
      Finset.single_le_sum (f := fun i => excessStep U η t i ω)
        (fun i _ => excessStep_nonneg U η t i ω) (Finset.mem_univ _)
    rw [excessStep,I_eq ho,ite_eq_left hu,one_mul] at hm
    have hh := (le_max_left _ _).trans hm
    unfold D at hh
    unfold stopped
    rw [← hi,W_right]
    linarith

lemma fixed_telescope (hk : k ≤ n) (f : ℕ → ℝ) :
    f k = f 0 + ∑ i : Fin n, fixed k i * (f (i.val+1) - f i.val) := by
  let g (j : ℕ) := f (min j k)
  have he : ∑ i : Fin n, fixed k i * (f (i.val+1) - f i.val) =
      ∑ i : Fin n, (g (i.val+1)-g i.val) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i.val < k
    · simp [fixed,h,g,min_eq_left h.le]
    · simp [fixed,h,g,min_eq_right (not_lt.mp h),min_eq_right (show k ≤ i.val+1 by omega)]
  rw [he,Fin.sum_univ_eq_sum_range (fun j => g (j+1)-g j),Finset.sum_range_sub]
  simp [g,min_eq_right hk]

lemma displacement (ho : Ordered U η ω) (hk : k ≤ n) (t : ℝ) (f : ℕ → ℝ) :
    ∑ i, diff U η t k i ω * (f (i.val+1)-f i.val) = f (L U η t ω) - f k := by
  simp only [diff,sub_mul,Finset.sum_sub_distrib]
  linarith [telescope ho t f,fixed_telescope hk f]

lemma sum_diff (ho : Ordered U η ω) (hk : k ≤ n) (t : ℝ) :
    ∑ i, diff U η t k i ω = (L U η t ω : ℝ) - k := by
  simpa using displacement ho hk t (fun j => (j:ℝ))

theorem sum_abs_diff (ho : Ordered U η ω) (hk : k ≤ n) (t : ℝ) :
    ∑ i, |diff U η t k i ω| = |(L U η t ω : ℝ) - k| := by
  rcases le_total k (L U η t ω) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)),← sum_diff ho hk t]
    apply Finset.sum_congr rfl
    intro i _
    rw [diff,I_eq ho,fixed]
    exact abs_of_nonneg (by split_ifs <;> norm_num; omega)
  · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h)),← sum_diff ho hk t,
        ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [diff,I_eq ho,fixed]
    exact abs_of_nonpos (by split_ifs <;> norm_num; omega)

lemma gate_sign (U : Columns n Ω) (η t : ℝ) (k : ℕ) (i : Fin n) (ω : Ω) :
    0 ≤ diff U η t k i ω * (t-D U η i ω) := by
  change 0 ≤ ((if D U η i ω ≤ t then (1:ℝ) else 0) - fixed k i) * _
  unfold fixed
  split_ifs <;> linarith

theorem displacement_sq (ho : Ordered U η ω) (hk : k ≤ n) (t : ℝ) :
    ((L U η t ω:ℝ) - (t+1/2-η))^2 + 2 * ∑ i, diff U η t k i ω * A U i ω ≤
      ((k:ℝ) - (t+1/2-η))^2 := by
  let f (j : ℕ) := ((j:ℝ)-(t+1/2-η))^2
  have he : (∑ i, diff U η t k i ω * (f (i.val+1)-f i.val)) +
      2 * ∑ i, diff U η t k i ω * A U i ω ≤ 0 := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_nonpos
    intro i _
    have hh := gate_sign U η t k i ω
    unfold D at hh
    unfold f
    push_cast
    linarith
  rw [displacement ho hk t f] at he
  unfold f at he
  linarith

end Zolotarev.Cut
