module

public import Proof.Zolotarev.PackedComparison

@[expose] public section

/-!
Monotonicity of the clipped staircase price lets each group pay its own charge at an endpoint, even for narrow gaps.
-/

noncomputable section
namespace Zolotarev.Cut.Rates

open MeasureTheory Set Real

variable {s : Rates} {a b p u y c d s₀ s₁ : ℝ}

lemma lower_price (h : s.Admissible) (hl : s.l ≤ p) (ha : a ≤ y) :
    s.q₀ s.l a ≤ s.q₀ p y := by
  have hp := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr ha
  have ha' := h.positive.le
  unfold q₀
  linear_combination mul_nonneg (show 0 ≤ 2*s.A-s.X₀ by linarith [h.zeroRate.2]) hp +
    mul_nonneg (add_nonneg ha' h.zeroRate.1) hy

lemma upper_price (h : s.Admissible) (hu : p ≤ u) (hb : y ≤ b)
    (hx : 1/10 ≤ s.l-b) : s.q₁ u b ≤ s.q₁ p y := by
  have hp := sub_nonneg.mpr hu
  have hy := sub_nonneg.mpr hb
  have ha' := h.positive.le
  unfold q₁
  apply min_le_min
  · unfold qm
    linear_combination mul_nonneg (show 0 ≤ 2*s.A-s.X₁ by linarith [h.oneRate.2]) hp +
      mul_nonneg (add_nonneg ha' h.oneRate.1) hy
  · have hc : 0 < clipped (s.l-b) := lt_min (by linarith) (by norm_num)
    have ht := price_increases h.bound h.price hc
      (show clipped (s.l-b) ≤ clipped (s.l-y) from min_le_min (by linarith) le_rfl)
      (min_le_right _ _)
    unfold qp
    linarith only [ht,mul_nonneg ha' hp]

theorem separate (h : s.Admissible) (hp : p ∈ Icc s.l u)
    (hp' : p ∈ Ioo (0:ℝ) 1) (hy : y ∈ Icc a b) (hx : 1/10 ≤ s.l-b)
    (h₀ : 0 < s.q₀ s.l a) (h₁ : 0 < s.q₁ u b)
    (hl : s₁ < s₀ → c < s.q₀ s.l a) (hu : s₀ < s₁ → d < s.q₁ u b) :
    s.Check c d s₀ s₁ p y := by
  have hL := lower_price h hp.1 hy.1
  have hU := upper_price h hp.2 hy.2 hx
  exact ⟨add_pos (mul_pos (sub_pos.mpr hp'.2) (h₀.trans_le hL))
    (mul_pos hp'.1 (h₁.trans_le hU)), fun he => (hl he).trans_le hL,
    fun he => (hu he).trans_le hU⟩

end Zolotarev.Cut.Rates
