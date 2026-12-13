module

public import Proof.Zolotarev.Casteljau
public import Proof.Zolotarev.IntegerGrid

@[expose] public section

/-!
Upward-rounded integer subdivision and the price comparison on an
entire reciprocal interval. The tests refer to the polynomial data,
leaving the analytic approximation hypotheses separate.
-/

noncomputable section
namespace Zolotarev.Bernstein

open Set

def rounded (l r x y : ℤ) := ((r-l)*x+l*y+r-1)/r

lemma round_up (l r x y : ℤ) (hr : 0 < r) :
    (r-l)*x+l*y ≤ rounded l r x y * r := by
  have hh : rounded l r x y < rounded l r x y + 1 := by omega
  unfold rounded at *
  have he := (Int.ediv_lt_iff_lt_mul hr).mp hh
  rw [add_mul,one_mul] at he
  omega

lemma round_real {l r : ℤ} (x y : ℤ) (hr : 0 < r) {Q : ℝ} (hQ : 0 < Q) :
    (1-(l:ℝ)/r)*(x/Q) + (l:ℝ)/r*(y/Q) ≤ (rounded l r x y : ℝ)/Q := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hh : ((r:ℝ)-l)*x + (l:ℝ)*y ≤ (rounded l r x y : ℝ)*r := by
    exact_mod_cast round_up l r x y hr
  field_simp
  linarith

structure IntTable (n : ℕ) (l r : ℤ) (Q : ℝ) (f : ℕ → ℝ) (T : ℕ → ℕ → ℤ) : Prop where
  start : ∀ i ≤ n, Q*f i ≤ (T 0 i : ℝ)
  step : ∀ i j, i+j < n → rounded l r (T j i) (T j (i+1)) ≤ T (j+1) i

variable {n : ℕ} {l r : ℤ} {Q : ℝ} {f g : ℕ → ℝ} {T U : ℕ → ℕ → ℤ}

lemma IntTable.sound (h : IntTable n l r Q f T) (hr : 0 < r) (hQ : 0 < Q) :
    Table n ((l:ℝ)/r) f (fun i j => (T i j:ℝ)/Q) := by
  constructor
  · intro i hi
    rw [le_div_iff₀ hQ,mul_comm]
    exact h.start i hi
  · intro i j hij
    exact (round_real _ _ hr hQ).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast h.step i j hij) hQ.le)

lemma normalize {l r : ℤ} (hl : 0 ≤ l) (hr : l < r)
    {t s : ℝ} (ht : (l:ℝ)/r ≤ t) (hts : t ≤ s) (hs : s ≤ 1) :
    ∃ t' s' : ℝ, 0 ≤ t' ∧ t' ≤ s' ∧ s' ≤ 1 ∧
      t = (l:ℝ)/r + (1-(l:ℝ)/r)*t' ∧ s = (l:ℝ)/r + (1-(l:ℝ)/r)*s' := by
  let a := (l:ℝ)/r
  have ha : a < 1 := by
    apply (div_lt_one (show 0 < (r:ℝ) by exact_mod_cast hl.trans_lt hr)).mpr
    exact_mod_cast hr
  have hp := sub_pos.mpr ha
  refine ⟨(t-a)/(1-a),(s-a)/(1-a),div_nonneg (sub_nonneg.mpr ht) hp.le,
    div_le_div_of_nonneg_right (sub_le_sub_right hts _) hp.le,
    (div_le_one hp).mpr (sub_le_sub_right hs _),?_,?_⟩
  all_goals change _ = a + (1-a)*((_ - a)/(1-a))
  all_goals rw [mul_div_cancel₀ _ hp.ne']; ring

theorem interval_cost {t s u C : ℝ}
    (hl : 0 ≤ l) (hr : l < r) (hQ : 0 < Q)
    (ht : (l:ℝ)/r ≤ t) (hts : t ≤ s) (hs : s ≤ 1) (hu : 0 ≤ u)
    (hT : IntTable n l r Q (coefficients n f) T)
    (hU : IntTable n l r Q (coefficients n g) U)
    (hc : ∀ i j : ℕ, i ≤ j → j ≤ n → (T (n-i) i:ℝ) + u*(U (n-j) j:ℝ) ≤ C*Q) :
    polynomial n f t + u*polynomial n g s ≤ C := by
  obtain ⟨t',s',h₀,h₁,h₂,he,hf⟩ := normalize hl hr ht hts hs
  have h := hl.trans_lt hr
  have h' : (0:ℝ) < r := by exact_mod_cast h
  have ha : (l:ℝ)/r ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by exact_mod_cast hl) h'.le, (div_le_one h').mpr (by exact_mod_cast hr.le)⟩
  rw [he,hf,← conversion,← conversion]
  apply restricted_cost (hT.sound h hQ) (hU.sound h hQ) ha h₀ h₂ h₁ hu
  intro i j hij hj
  rw [← mul_div_assoc,← add_div,div_le_iff₀ hQ]
  exact hc i j hij hj

theorem joint_integer {u v l r : ℤ} {Q : ℝ} (hQ : 0 < Q) (hr : 0 < r)
    (h : 4*r*(v-l) + (max (u-l-r) 0)^2 < 0) :
    Joint.test ((l:ℝ)/Q) ((r:ℝ)/Q) ((u:ℝ)/Q) ((v:ℝ)/Q) < 0 := by
  have hh : 4*(r:ℝ)*(v-l) + (max ((u:ℝ)-l-r) 0)^2 < 0 := by exact_mod_cast h
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have he : max ((u:ℝ)/Q-l/Q-r/Q) 0 = max ((u:ℝ)-l-r) 0 / Q := by
    rw [← sub_div,← sub_div,← max_div_div_right hQ.le,zero_div]
  unfold Joint.test
  rw [he]
  field_simp
  linarith

end Zolotarev.Bernstein
