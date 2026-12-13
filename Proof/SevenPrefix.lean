module

public import Proof.SevenAmounts

@[expose] public section

/-!
Ascending scale intervals. Each row remembers the largest G bound
to its left. No monotonicity of the underlying integral is needed.
-/

noncomputable section
namespace Zolotarev.Seven.Tariff

open MeasureTheory Set Real BerryEsseen Comparison Frequency FP
variable {s x D : ℝ}
variable {i j l r : ℕ}

variable {a g v w N : ℕ} {z : ℝ}

structure Quotes (D z : ℝ) : Prop where
  start : V 4 D false + 0.94*G 4 z ≤ lowConstant-0.008
  step : D ≤ 2.7 → V 4 D false + 0.94*G 4 z ≤ lowConstant-0.016
  next : D ≤ 2.4 → V 4 D false + 0.94*G 4 z ≤ lowConstant-0.032
  mid : D ≤ 2.23 → V 4 D false + 0.77*G 4 z ≤ lowConstant-0.080
  last : D ≤ 2.156 → V 4 D true + 0.74*G 4 z ≤ lowConstant-0.155

structure Track (d : ℕ) (Q : ℝ → ℝ → Prop) (r g : ℕ) : Prop where
  major : ∀ z ∈ Icc (2:ℝ) (val r), G d z ≤ val g
  quotes : ∀ D ∈ Icc (2:ℝ) (val r), ∀ z ∈ Icc (2:ℝ) D, Q D z

abbrev Prefix := Track 4 Quotes

variable {d : ℕ} {Q : ℝ → ℝ → Prop}

def margin (l a g v w : ℕ) : Bool :=
  decide (a ≤ g ∧ 100*v + 94*g ≤ 393440000000 ∧
    (l < 27000000000 → 100*v + 94*g ≤ 385440000000) ∧
    (l < 24000000000 → 100*v + 94*g ≤ 369440000000) ∧
    (l < 22300000000 → 100*v + 77*g ≤ 321440000000) ∧
    (l < 21560000000 → 100*w + 74*g ≤ 246440000000))

lemma scale_lt {k : ℕ} {c : ℝ} (hl : val l < D ∨ val l = 2)
    (hc : 2 < c) (hk : val k = c) (hd : D ≤ c) : l < k := by
  by_contra! h
  have hh := val_mono h
  rcases hl with h|h <;> linarith

lemma use_money {m C : ℕ} {t : Bool} (hg : G d z ≤ val g) (hv : V d D t ≤ val v)
    (hn : 100*v+m*g ≤ C) :
    V d D t + (m:ℝ)/100*G d z ≤ (C:ℝ)/(100*M) := by
  have hh : (100:ℝ)*v + m*(g:ℝ) ≤ C := by exact_mod_cast hn
  apply (add_le_add hv (mul_le_mul_of_nonneg_left hg
    (by positivity : 0 ≤ (m:ℝ)/100))).trans
  unfold val
  have hm := mp
  field_simp
  linarith

lemma quote (hm : margin l a g v w = true) (hp : Pointwise 4 D l g v w)
    (hl : val l < D ∨ val l = 2) (hg : G 4 z ≤ val g) : Quotes D z := by
  rw [margin,decide_eq_true_iff] at hm
  obtain ⟨_,h₁,h₂,h₃,h₄,h₅⟩ := hm
  constructor
  · have hh := use_money hg hp.basic h₁
    norm_num [M,lowConstant] at hh ⊢
    linarith
  · intro hd
    have hu : l < 27000000000 := scale_lt hl (by norm_num) (by norm_num [val,M]) hd
    have hh := use_money hg hp.basic (h₂ hu)
    norm_num [M,lowConstant] at hh ⊢
    linarith
  · intro hd
    have hu : l < 24000000000 := scale_lt hl (by norm_num) (by norm_num [val,M]) hd
    have hh := use_money hg hp.basic (h₃ hu)
    norm_num [M,lowConstant] at hh ⊢
    linarith
  · intro hd
    have hu : l < 22300000000 := scale_lt hl (by norm_num) (by norm_num [val,M]) hd
    have hh := use_money hg hp.basic (h₄ hu)
    norm_num [M,lowConstant] at hh ⊢
    linarith
  · intro hd
    have hu : l < 21560000000 := scale_lt hl (by norm_num) (by norm_num [val,M]) hd
    have hh := use_money hg (hp.tight hu) (h₅ hu)
    norm_num [M,lowConstant] at hh ⊢
    linarith

theorem start_track (ht : checkedAt d 20000000000 r N g v w = true)
    (hQ : ∀ {D z : ℝ}, Pointwise d D 20000000000 g v w →
      (val 20000000000 < D ∨ val 20000000000 = 2) → G d z ≤ val g → Q D z) : Track d Q r g := by
  have he : val 20000000000 = 2 := by norm_num [val,M]
  have hh (D : ℝ) (hd : D ∈ Icc (2:ℝ) (val r)) :=
    pointwise d ht hd.1 (he.le.trans hd.1) hd.2
  exact ⟨fun z hz => (hh _ hz).moved,
    fun D hD z hz => hQ (hh D hD) (Or.inr he) (hh z ⟨hz.1,hz.2.trans hD.2⟩).moved⟩

theorem Track.extend (h : Track d Q l a) (ht : checkedAt d l r N g v w = true)
    (h₀ : a ≤ g) (hQ : ∀ {D z : ℝ}, Pointwise d D l g v w →
      (val l < D ∨ val l = 2) → G d z ≤ val g → Q D z) : Track d Q r g := by
  have hh (z : ℝ) (hz : z ∈ Icc (2:ℝ) (val r)) : G d z ≤ val g := by
    rcases le_total z (val l) with he|he
    · exact (h.major z ⟨hz.1,he⟩).trans (val_mono h₀)
    · exact (pointwise d ht hz.1 he hz.2).moved
  refine ⟨hh,fun D hD z hz => ?_⟩
  rcases le_or_gt D (val l) with he|he
  · exact h.quotes D ⟨hD.1,he⟩ z hz
  · exact hQ (pointwise d ht hD.1 he.le hD.2) (Or.inl he) (hh z ⟨hz.1,hz.2.trans hD.2⟩)

theorem begin_row (ht : checked 20000000000 r N g v w = true)
    (hm : margin 20000000000 0 g v w = true) : Prefix r g :=
  start_track ht (quote hm)

theorem Prefix.step (h : Prefix l a) (ht : checked l r N g v w = true)
    (hm : margin l a g v w = true) : Prefix r g := by
  have he := hm
  rw [margin,decide_eq_true_iff] at he
  exact h.extend ht he.1 (quote hm)

theorem close (h : Prefix 31400000000 g) : Prices := by
  have he : val 31400000000 = 3.14 := by norm_num [val,M]
  have hh := h.quotes
  rw [he] at hh
  exact ⟨fun D hD z hz => (hh D hD z hz).start,
    fun D hD z hz => (hh D ⟨hD.1,by linarith [hD.2]⟩ z hz).step hD.2,
    fun D hD z hz => (hh D ⟨hD.1,by linarith [hD.2]⟩ z hz).next hD.2,
    fun D hD z hz => (hh D ⟨hD.1,by linarith [hD.2]⟩ z hz).mid hD.2,
    fun D hD z hz => (hh D ⟨hD.1,by linarith [hD.2]⟩ z hz).last hD.2⟩

end Zolotarev.Seven.Tariff
