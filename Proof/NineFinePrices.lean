module

public import Proof.NineFinePrice0
public import Proof.SevenPrefix

@[expose] public section

noncomputable section
namespace Zolotarev.NineFine
open MeasureTheory Set Real BerryEsseen Bridge Seven.Comparison Seven.FP Seven.Tariff

structure Quotes (d : ℕ) (D z : ℝ) : Prop where
  start : V d D false + 0.94*G d z ≤ 0.40367-0.008
  step : D ≤ 2.7 → V d D false + 0.94*G d z ≤ 0.40367-0.014
  next : D ≤ 2.4 → V d D false + 0.94*G d z ≤ 0.40367-0.028
  mid : D ≤ 2.23 → V d D false + 0.77*G d z ≤ 0.40367-0.060
  last : D ≤ 2.156 → V d D true + 0.74*G d z ≤ 0.40367-0.168

abbrev Prefix (d : ℕ) := Track d (Quotes d)
def Prices (d : ℕ) := ∀ D ∈ Icc (2:ℝ) 2.10, ∀ z ∈ Icc (2:ℝ) D, Quotes d D z

variable {a g v w l r N d : ℕ} {D z : ℝ}

def margin (l a g v w : ℕ) : Bool :=
  decide (a ≤ g ∧ 100*v + 94*g ≤ 395670000000 ∧
    (l < 27000000000 → 100*v + 94*g ≤ 389670000000) ∧
    (l < 24000000000 → 100*v + 94*g ≤ 375670000000) ∧
    (l < 22300000000 → 100*v + 77*g ≤ 343670000000) ∧
    (l < 21560000000 → 100*w + 74*g ≤ 235670000000))

lemma quote (hm : margin l a g v w = true) (hp : Pointwise d D l g v w)
    (hl : val l < D ∨ val l = 2) (hg : G d z ≤ val g) : Quotes d D z := by
  rw [margin,decide_eq_true_iff] at hm
  obtain ⟨_,h₁,h₂,h₃,h₄,h₅⟩ := hm
  constructor
  · have hh := use_money hg hp.basic h₁
    norm_num [M] at hh ⊢
    linarith
  · intro hd
    have hu : l < 27000000000 := scale_lt hl (by norm_num) (by norm_num [val,M]) hd
    have hh := use_money hg hp.basic (h₂ hu)
    norm_num [M] at hh ⊢
    linarith
  · intro hd
    have hu : l < 24000000000 := scale_lt hl (by norm_num) (by norm_num [val,M]) hd
    have hh := use_money hg hp.basic (h₃ hu)
    norm_num [M] at hh ⊢
    linarith
  · intro hd
    have hu : l < 22300000000 := scale_lt hl (by norm_num) (by norm_num [val,M]) hd
    have hh := use_money hg hp.basic (h₄ hu)
    norm_num [M] at hh ⊢
    linarith
  · intro hd
    have hu : l < 21560000000 := scale_lt hl (by norm_num) (by norm_num [val,M]) hd
    have hh := use_money hg (hp.tight hu) (h₅ hu)
    norm_num [M] at hh ⊢
    linarith

theorem first_row (ht : checkedAt d 20000000000 r N g v w = true)
    (hm : margin 20000000000 0 g v w = true) : Prefix d r g :=
  start_track ht (quote hm)

theorem append_row (h : Prefix d l a) (ht : checkedAt d l r N g v w = true)
    (hm : margin l a g v w = true) : Prefix d r g := by
  have he := hm
  rw [margin,decide_eq_true_iff] at he
  exact h.extend ht he.1 (quote hm)


theorem finish (h : Prefix d 21000000000 g) : Prices d := by
  have he : val 21000000000 = 2.10 := by norm_num [val,M]
  have hh := h.quotes
  rw [he] at hh
  exact hh



theorem prices : Prices 6 := by
  have h := first_row ticket0 (by decide)
  have h := append_row h ticket1 (by decide)
  have h := append_row h ticket2 (by decide)
  have h := append_row h ticket3 (by decide)
  have h := append_row h ticket4 (by decide)
  have h := append_row h ticket5 (by decide)
  exact finish h

end Zolotarev.NineFine
