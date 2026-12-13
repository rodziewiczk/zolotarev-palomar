module

public import Proof.Zolotarev.Corners

@[expose] public section

/-!
The common variance is paid by the strictly positive total balance.
The relevant one of the two additional inequalities pays the excess of
one marginal variance over the other.
-/

noncomputable section
namespace Zolotarev.Cut.Rates

open Set

variable {s : Rates} {n N l q p u y s₀ s₁ C z : ℝ}

lemma fee_lt {B Q : ℝ} (hN : 0 < N) (hn : N ≤ n) (hl : 0 < l) (hp : l ≤ p)
    (hB : 0 ≤ B) (hz : z ≤ B) (hQ : B/(2*N*l) < Q) : z/(2*n) < p*Q := by
  have hn' := hN.trans_le hn
  have hQ' : 0 < Q := lt_of_le_of_lt (by positivity) hQ
  rw [div_lt_iff₀ (by positivity)]
  have he := (div_lt_iff₀ (show 0 < 2*N*l by positivity)).mp hQ
  refine (hz.trans_lt he).trans_le ?_
  rw [show Q*(2*N*l)=l*Q*(2*N) by ring]
  have hp' := hl.trans_le hp
  gcongr

lemma settlement (hs : 0 ≤ s₀) (ht : 0 ≤ s₁) (hv : 0 < (1-p)*s₀+p*s₁)
    (hbalance : 0 < s.total p y)
    (h₀ : s₁ < s₀ → -z/(2*n) < (1-p)*s.q₀ p y)
    (h₁ : s₀ < s₁ → z/(2*n) < p*s.q₁ p y) :
    (s₁-s₀)*z/(2*n) < (1-p)*s₀*s.q₀ p y+p*s₁*s.q₁ p y := by
  rw [mul_div_assoc]
  unfold total at hbalance
  rcases lt_trichotomy s₀ s₁ with hl|hl|hl
  · have hh := mul_lt_mul_of_pos_left (h₁ hl) (sub_pos.mpr hl)
    linarith [mul_nonneg hs hbalance.le]
  · subst s₁
    have hh : 0 < s₀ := by linarith
    linarith [mul_pos hh hbalance]
  · have hh := mul_lt_mul_of_pos_left (h₀ hl) (sub_pos.mpr hl)
    rw [neg_div] at hh
    linarith [mul_nonneg ht hbalance.le]

theorem pays_charge (hN : 0 < N) (hn : N ≤ n) (hl : 0 < s.l) (hu : u < 1)
    (hp : p ∈ Icc s.l u) (hs : 0 ≤ s₀) (ht : 0 ≤ s₁) (hv : 0 < (1-p)*s₀+p*s₁)
    (hC : 0 ≤ C) (hz : z ∈ Icc (-C) (1/4:ℝ))
    (hcheck : s.Check (C/(2*N*(1-u))) (1/(8*N*s.l)) s₀ s₁ p y) :
    (s₁-s₀)*z/(2*n) < (1-p)*s₀*s.q₀ p y+p*s₁*s.q₁ p y := by
  refine settlement hs ht hv hcheck.balance ?_ ?_
  · intro h
    exact fee_lt hN hn (sub_pos.mpr hu) (sub_le_sub_left hp.2 1) hC
      (by linarith [hz.1]) (hcheck.lower h)
  · intro h
    apply fee_lt hN hn hl hp.1 (by norm_num : (0:ℝ) ≤ 1/4) hz.2
    rw [show (1/4:ℝ)/(2*N*s.l) = 1/(8*N*s.l) by field_simp; ring]
    exact hcheck.upper h

end Zolotarev.Cut.Rates
