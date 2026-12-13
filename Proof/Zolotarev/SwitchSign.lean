module

public import Proof.Zolotarev.RoundedMoment

@[expose] public section

/-!
The sign of the quadratic telescope is controlled by one column.
For each fixed rounded index, deterministic bounds hold before
any averaging over the columns.
-/

noncomputable section
namespace Zolotarev.Cut

open Set

variable {n : ℕ} {Ω : Type*} {U : Columns n Ω} {η γ r t v m : ℝ} {k j : ℕ}

def allowance (k : ℕ) (γ η : ℝ) (j : ℕ) :=
  if j = k then max (γ-η) 0 else max (η-γ) 0

def damping (v x : ℝ) := Real.exp (-(x^2/(2*v)))

def bill (U : Columns n Ω) (η t r v : ℝ) (j : ℕ) (ω : Ω) :=
  ∑ i, (diff U η t j i ω * (A U i ω-r)) * damping v (A U i ω-r)

lemma allowance_nonneg (k : ℕ) (γ η : ℝ) (j : ℕ) :
    0 ≤ allowance k γ η j := by
  unfold allowance
  split <;> exact le_max_right _ _

lemma diff_sign (U : Columns n Ω) (η t : ℝ) (j : ℕ) (i : Fin n) (ω : Ω) :
    diff U η t j i ω = 0 ∨ (diff U η t j i ω)^2 = 1 := by
  unfold diff I gate fixed
  split_ifs <;> norm_num

lemma diff_allowance (hγ : γ ∈ Icc (0:ℝ) 1) (hη : η ∈ Icc (0:ℝ) 1)
    (ht : t = (k:ℝ)+γ+r) (hj : j = k ∨ j = k+1) (i : Fin n) (ω : Ω) :
    diff U η t j i ω * (A U i ω-r) ≤
      if i.val=k then allowance k γ η j else 0 := by
  have hh := allowance_nonneg k γ η j
  have h₀ := hγ.1
  have h₁ := hγ.2
  have h₂ := hη.1
  have h₃ := hη.2
  unfold diff I gate fixed
  rcases lt_trichotomy i.val k with hi|hi|hi
  · have hi' : (i.val:ℝ)+1 ≤ k := by exact_mod_cast hi
    rw [ite_eq_left (show i.val < j by omega),ite_eq_right hi.ne]
    split <;> linarith
  · rw [ite_eq_left hi,hi]
    rcases hj with rfl|rfl
    · simp only [allowance,ite_true,lt_self_iff_false,ite_false]
      split
      · exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_right (by linarith)
    · simp only [allowance,Nat.succ_ne_self,ite_false,Nat.lt_succ_self,ite_true]
      split
      · exact le_max_of_le_right (by linarith)
      · exact le_max_of_le_left (by linarith)
  · have hi' : (k:ℝ)+1 ≤ i.val := by exact_mod_cast hi
    rw [ite_eq_right (show ¬i.val < j by omega),ite_eq_right hi.ne']
    split <;> linarith

lemma damping_mem (hv : 0 < v) (x : ℝ) : damping v x ∈ Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩

lemma damping_sandwich {e x c : ℝ} (hm : 0 < m) (hv : m^2 ≤ v)
    (he : e = 0 ∨ e^2 = 1) (hc : 0 ≤ c) (hu : e*x ≤ c) :
    e*x - c^3/(2*m^2) ≤ e*x*damping v x ∧ e*x*damping v x ≤ c := by
  have hv' : 0 < v := lt_of_lt_of_le (by positivity) hv
  obtain ⟨ha,hb⟩ := damping_mem hv' x
  constructor
  · rcases le_or_gt (e*x) 0 with hz|hz
    · exact (sub_le_self _ (by positivity)).trans (by nlinarith)
    rcases he with rfl|he
    · simp at hz
    have hh : (e*x)^2 = x^2 := by rw [mul_pow,he,one_mul]
    have hx : e*x*(x^2/(2*v)) ≤ c^3/(2*m^2) := by
      rw [← mul_div_assoc,← hh,← pow_succ']
      exact div_le_div₀ (by positivity) (pow_le_pow_left₀ hz.le hu 3)
        (by positivity) (by gcongr)
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(x^2/(2*v)))) hz.le
    unfold damping
    linarith
  · exact (mul_le_mul_of_nonneg_right hu ha).trans (mul_le_of_le_one_right hc hb)

theorem bill_sandwich (hk : k < n) (hγ : γ ∈ Icc (0:ℝ) 1)
    (hη : η ∈ Icc (0:ℝ) 1) (ht : t = (k:ℝ)+γ+r) (hj : j = k ∨ j = k+1)
    (hm : 0 < m) (hv : m^2 ≤ v) (ω : Ω) :
    middle U η t j ω - r * (∑ i, diff U η t j i ω) -
      (allowance k γ η j)^3/(2*m^2) ≤ bill U η t r v j ω ∧
    bill U η t r v j ω ≤ allowance k γ η j := by
  let c (i : Fin n) := if i.val=k then allowance k γ η j else 0
  have hn (i : Fin n) : 0 ≤ c i := by
    unfold c
    split
    · exact allowance_nonneg _ _ _ _
    · exact le_rfl
  have hh (i : Fin n) := damping_sandwich hm hv (diff_sign U η t j i ω) (hn i)
    (diff_allowance hγ hη ht hj i ω)
  have he (i : Fin n) : c i = if i=(⟨k,hk⟩ : Fin n) then allowance k γ η j else 0 := by
    simp [c,Fin.ext_iff]
  have ha := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hh i).1)
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hh i).2)
  simp only [Finset.sum_sub_distrib,mul_sub,← Finset.sum_mul,← Finset.sum_div] at ha
  simp [he] at ha hb
  refine ⟨?_,hb⟩
  unfold middle bill
  simp only [mul_sub]
  linarith

end Zolotarev.Cut
