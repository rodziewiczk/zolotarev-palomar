module

public import Proof.Zolotarev.StairCurve

@[expose] public section

/-!
The four corner reduction. The adverse sign of the quadratic charge is
tested only if the corresponding variance is larger. The inequalities
are strict even for an endpoint of a degenerate rectangle.
-/

noncomputable section
namespace Zolotarev.Cut

open Set

structure Rates where
  A : ℝ
  B : ℝ
  X₀ : ℝ
  X₁ : ℝ
  Z₁ : ℝ
  d₀ : ℝ
  d₁ : ℝ
  l : ℝ
  J : ℝ

def avg (w x y : ℝ) := (1-w)*x+w*y

variable {x y w a b c : ℝ}

lemma avg_weights (hx : x ∈ Icc a b) :
    ∃ w ∈ Icc (0:ℝ) 1, x = avg w a b := by
  rcases (hx.1.trans hx.2).eq_or_lt with he|he
  · exact ⟨0,⟨by norm_num,by norm_num⟩,by simp [avg]; linarith [hx.1,hx.2]⟩
  have hh : 0 < b-a := sub_pos.mpr he
  refine ⟨(x-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr hx.1) hh.le,
    (div_le_iff₀ hh).mpr (by linarith [hx.2])⟩,?_⟩
  unfold avg
  field_simp
  ring

lemma avg_le (hw : w ∈ Icc (0:ℝ) 1) (ha : x ≤ a) (hb : y ≤ b) :
    avg w x y ≤ avg w a b :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hw.2))
    (mul_le_mul_of_nonneg_left hb hw.1)

lemma avg_lt (hw : w ∈ Icc (0:ℝ) 1) (ha : c < a) (hb : c < b) : c < avg w a b := by
  have hu := avg_le hw (min_le_left a b) (min_le_right a b)
  rw [show avg w (min a b) (min a b) = min a b by unfold avg; ring] at hu
  exact (lt_min ha hb).trans_le hu

namespace Rates

def q₀ (s : Rates) (p y : ℝ) := s.A*(2*p+y-s.B)-s.X₀*(p-y)-s.d₀
def qm (s : Rates) (p y : ℝ) := s.A*(2*(1-p)-y-s.B)-s.X₁*(1-p+y)-s.d₁
def qp (s : Rates) (p y : ℝ) :=
  s.A*(3*(1-p)-s.B)+stairPrice (s.A-s.Z₁) s.J (clipped (s.l-y))-s.d₁
def q₁ (s : Rates) (p y : ℝ) := min (s.qm p y) (s.qp p y)
def total (s : Rates) (p y : ℝ) := (1-p)*s.q₀ p y+p*s.q₁ p y

structure Shape (s : Rates) : Prop where
  bound : s.A-s.Z₁ ∈ Icc (0:ℝ) 1
  price : 1/2 ≤ s.J
  first : 0 ≤ 4*s.A-s.X₀-s.X₁
  second : 0 ≤ 5*s.A-s.X₀

structure Check (s : Rates) (c₀ c₁ s₀ s₁ p y : ℝ) : Prop where
  balance : 0 < s.total p y
  lower : s₁ < s₀ → c₀ < s.q₀ p y
  upper : s₀ < s₁ → c₁ < s.q₁ p y

variable {s : Rates} {c₀ c₁ s₀ s₁ p : ℝ}

lemma p_avg (hw : w ∈ Icc (0:ℝ) 1) (s : Rates) (a b y : ℝ) :
    avg w (s.q₀ a y) (s.q₀ b y) = s.q₀ (avg w a b) y ∧
    avg w (s.q₁ a y) (s.q₁ b y) ≤ s.q₁ (avg w a b) y := by
  constructor
  · unfold q₀ avg; ring
  · apply le_min
    · refine (avg_le hw (min_le_left _ _) (min_le_left _ _)).trans ?_
      unfold qm avg; exact le_of_eq (by ring)
    · refine (avg_le hw (min_le_right _ _) (min_le_right _ _)).trans ?_
      unfold qp avg; exact le_of_eq (by ring)

lemma y_avg (h : s.Shape) (hw : w ∈ Icc (0:ℝ) 1) (ha : a < s.l) (hb : b < s.l) (p : ℝ) :
    avg w (s.q₀ p a) (s.q₀ p b) = s.q₀ p (avg w a b) ∧
    avg w (s.q₁ p a) (s.q₁ p b) ≤ s.q₁ p (avg w a b) := by
  constructor
  · unfold q₀ avg; ring
  · apply le_min
    · refine (avg_le hw (min_le_left _ _) (min_le_left _ _)).trans ?_
      unfold qm avg; exact le_of_eq (by ring)
    · refine (avg_le hw (min_le_right _ _) (min_le_right _ _)).trans ?_
      have hc := clipped_chord h.bound h.price (sub_pos.mpr ha) (sub_pos.mpr hb) hw
      rw [show (1-w)*(s.l-a)+w*(s.l-b) = s.l-avg w a b by unfold avg; ring] at hc
      unfold qp
      unfold avg at hc ⊢
      linarith

end Rates
end Zolotarev.Cut
