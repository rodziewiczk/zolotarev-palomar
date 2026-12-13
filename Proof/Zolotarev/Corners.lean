module

public import Proof.Zolotarev.Balances

@[expose] public section

/-!
The weighted balance has two quadratic branches in p. Both have
nonpositive quadratic coefficient. This proves the separate chord
bounds and the sufficiency of testing the four corners.
-/

noncomputable section
namespace Zolotarev.Cut.Rates

open Set

variable {s : Rates} {a b w x y p u v s₀ s₁ c₀ c₁ : ℝ}

def branch (s : Rates) (f : ℝ → ℝ → ℝ) (p y : ℝ) := (1-p)*s.q₀ p y+p*f p y

lemma total_le_m (hp : 0 ≤ p) (s : Rates) (y : ℝ) :
    s.total p y ≤ s.branch s.qm p y :=
  add_le_add_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hp) _

lemma total_le_p (hp : 0 ≤ p) (s : Rates) (y : ℝ) :
    s.total p y ≤ s.branch s.qp p y :=
  add_le_add_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hp) _

lemma total_p_avg (h : s.Shape) (hw : w ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (y : ℝ) :
    avg w (s.total a y) (s.total b y) ≤ s.total (avg w a b) y := by
  have hn := mul_nonneg (mul_nonneg hw.1 (sub_nonneg.mpr hw.2)) (sq_nonneg (a-b))
  by_cases hh : s.qm (avg w a b) y ≤ s.qp (avg w a b) y
  · have he : s.total (avg w a b) y = s.branch s.qm (avg w a b) y := by
      rw [total,q₁,min_eq_left hh]; rfl
    rw [he]
    refine (avg_le hw (total_le_m ha s y) (total_le_m hb s y)).trans ?_
    unfold avg branch qm q₀
    linear_combination mul_nonneg hn h.first
  · have he : s.total (avg w a b) y = s.branch s.qp (avg w a b) y := by
      rw [total,q₁,min_eq_right (not_le.mp hh).le]; rfl
    rw [he]
    refine (avg_le hw (total_le_p ha s y) (total_le_p hb s y)).trans ?_
    unfold avg branch qp q₀
    linear_combination mul_nonneg hn h.second

lemma total_y_avg (h : s.Shape) (hw : w ∈ Icc (0:ℝ) 1) (ha : a < s.l) (hb : b < s.l)
    (hp : 0 ≤ p) : avg w (s.total p a) (s.total p b) ≤ s.total p (avg w a b) := by
  obtain ⟨hl,hu⟩ := y_avg h hw ha hb p
  unfold total
  rw [← hl]
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left hu hp) _)
  unfold avg
  exact le_of_eq (by ring)

lemma check_p (h : s.Shape) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : p ∈ Icc a b)
    (hl : s.Check c₀ c₁ s₀ s₁ a y) (hu : s.Check c₀ c₁ s₀ s₁ b y) :
    s.Check c₀ c₁ s₀ s₁ p y := by
  obtain ⟨w,hw,rfl⟩ := avg_weights hp
  obtain ⟨hi,hj⟩ := p_avg hw s a b y
  exact ⟨(avg_lt hw hl.balance hu.balance).trans_le (total_p_avg h hw ha hb y),
    fun he => (avg_lt hw (hl.lower he) (hu.lower he)).trans_le hi.le,
    fun he => (avg_lt hw (hl.upper he) (hu.upper he)).trans_le hj⟩

lemma check_y (h : s.Shape) (ha : a < s.l) (hb : b < s.l) (hp : 0 ≤ p) (hy : y ∈ Icc a b)
    (hl : s.Check c₀ c₁ s₀ s₁ p a) (hu : s.Check c₀ c₁ s₀ s₁ p b) :
    s.Check c₀ c₁ s₀ s₁ p y := by
  obtain ⟨w,hw,rfl⟩ := avg_weights hy
  obtain ⟨hi,hj⟩ := y_avg h hw ha hb p
  exact ⟨(avg_lt hw hl.balance hu.balance).trans_le (total_y_avg h hw ha hb hp),
    fun he => (avg_lt hw (hl.lower he) (hu.lower he)).trans_le hi.le,
    fun he => (avg_lt hw (hl.upper he) (hu.upper he)).trans_le hj⟩

theorem corners (h : s.Shape) (hl : 0 ≤ s.l) (hb : b < s.l)
    (hp : p ∈ Icc s.l u) (hy : y ∈ Icc a b)
    (h₀₀ : s.Check c₀ c₁ s₀ s₁ s.l a) (h₀₁ : s.Check c₀ c₁ s₀ s₁ s.l b)
    (h₁₀ : s.Check c₀ c₁ s₀ s₁ u a) (h₁₁ : s.Check c₀ c₁ s₀ s₁ u b) :
    s.Check c₀ c₁ s₀ s₁ p y := by
  have hu := (hl.trans hp.1).trans hp.2
  have ha := (hy.1.trans hy.2).trans_lt hb
  exact check_p h hl hu hp (check_y h ha hb hl hy h₀₀ h₀₁)
    (check_y h ha hb hu hy h₁₀ h₁₁)

end Zolotarev.Cut.Rates
