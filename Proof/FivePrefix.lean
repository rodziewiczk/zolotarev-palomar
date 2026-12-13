module

public import Proof.FiveTail
public import Proof.SevenPrefix

@[expose] public section

/-! A single scale-dependent coefficient suffices for the first reduction.
If the excess were larger than 0.15, the denominator of startFee would
be at most 0.94 times that excess, as soon as the period is at most 2.112. -/

noncomputable section
namespace Zolotarev.Five

open Set Real Seven.FP Seven.Tariff Seven.Comparison

def width (D : ℝ) := max 0.141 (D-2.112)
def startFee (D : ℝ) := 0.004 / width D

lemma width_pos (D : ℝ) : 0 < width D := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
lemma start_pos (D : ℝ) : 0 < startFee D := div_pos (by norm_num) (width_pos _)
lemma start_anti : Antitone startFee :=
  fun _ _ h => div_le_div_of_nonneg_left (by norm_num) (width_pos _)
    (max_le_max le_rfl (sub_le_sub_right h _))

structure Quotes (D z : ℝ) : Prop where
  start : V 2 D false + 0.94*G 2 z ≤ lowConstant-startFee D
  mid : D ≤ 2.23 → V 2 D false + 0.77*G 2 z ≤ lowConstant-0.075
  last : D ≤ 2.156 → V 2 D true + 0.74*G 2 z ≤ lowConstant-0.125
  fine : D ≤ 2.04 → V 2 D true + 0.74*G 2 z ≤ lowConstant-0.150

abbrev Prefix := Track 2 Quotes

def widthN (l : ℕ) := max 1410000000 (l-21120000000)
def fits (l a g v w : ℕ) : Bool :=
  decide (a ≤ g ∧
    40000000000000000000 + (100*v+94*g)*widthN l ≤ 400980000000*widthN l ∧
    (l < 22300000000 → 100*v + 77*g ≤ 325980000000) ∧
    (l < 21560000000 → 100*w + 74*g ≤ 275980000000) ∧
    (l < 20400000000 → 100*w + 74*g ≤ 250980000000))

variable {a g v w l r N : ℕ} {D z : ℝ}

lemma width_le (hl : val l < D ∨ val l = 2) : val (widthN l) ≤ width D := by
  unfold widthN
  rcases le_total (l-21120000000) 1410000000 with h|h
  · rw [max_eq_left h]
    exact le_trans (by norm_num [val,M]) (show (0.141:ℝ) ≤ width D from le_max_left _ _)
  rw [max_eq_right h]
  have hv : val (l-21120000000) = val l - 2.112 := by
    rw [val,val,Nat.cast_sub (by omega : 21120000000 ≤ l)]
    norm_num [M]
    ring
  rw [hv]
  rcases hl with hh|hh
  · exact le_trans (sub_le_sub_right hh.le _) (le_max_right _ _)
  · exact le_trans (by linarith) (show (0.141:ℝ) ≤ width D from le_max_left _ _)

lemma first_fee (hl : val l < D ∨ val l = 2)
    (hh : 40000000000000000000 + (100*v+94*g)*widthN l ≤ 400980000000*widthN l)
    (hg : G 2 z ≤ val g) (hv : V 2 D false ≤ val v) :
    V 2 D false + 0.94*G 2 z ≤ lowConstant-startFee D := by
  have hn : 0 < val (widthN l) :=
    lt_of_lt_of_le (by norm_num [val,M] : (0:ℝ) < val 1410000000) (val_mono (le_max_left _ _))
  have he : startFee D ≤ 0.004 / val (widthN l) :=
    div_le_div_of_nonneg_left (by norm_num) hn (width_le hl)
  have hc : (40000000000000000000:ℝ) + (100*v+94*g)*widthN l ≤ 400980000000*widthN l :=
    by exact_mod_cast hh
  have hf : 0.004 / val (widthN l) ≤ lowConstant - (val v + 0.94*val g) := by
    rw [div_le_iff₀ hn]
    generalize widthN l = w at hc ⊢
    norm_num [val,M,lowConstant]
    linarith only [hc]
  linarith only [he,hf,hg,hv]

lemma quote5 (hm : fits l a g v w = true) (hp : Pointwise 2 D l g v w)
    (hl : val l < D ∨ val l = 2) (hg : G 2 z ≤ val g) : Quotes D z := by
  rw [fits,decide_eq_true_iff] at hm
  obtain ⟨_,h₁,h₂,h₃,h₄⟩ := hm
  refine ⟨first_fee hl h₁ hg hp.basic,?_,?_,?_⟩
  · intro hd
    have hu : l < 22300000000 := scale_lt hl (by norm_num) (by norm_num [val,M]) hd
    have hh := use_money hg hp.basic (h₂ hu)
    norm_num [M,lowConstant] at hh ⊢
    linarith
  · intro hd
    have hu : l < 21560000000 := scale_lt hl (by norm_num) (by norm_num [val,M]) hd
    have hh := use_money hg (hp.tight hu) (h₃ hu)
    norm_num [M,lowConstant] at hh ⊢
    linarith
  · intro hd
    have hu : l < 20400000000 := scale_lt hl (by norm_num) (by norm_num [val,M]) hd
    have hh := use_money hg (hp.tight (by omega)) (h₄ hu)
    norm_num [M,lowConstant] at hh ⊢
    linarith

theorem first_row (ht : checkedAt 2 20000000000 r N g v w = true)
    (hm : fits 20000000000 0 g v w = true) : Prefix r g :=
  start_track ht (quote5 hm)

theorem append_row (h : Prefix l a) (ht : checkedAt 2 l r N g v w = true)
    (hm : fits l a g v w = true) : Prefix r g := by
  have he := hm
  rw [fits,decide_eq_true_iff] at he
  exact h.extend ht he.1 (quote5 hm)

end Zolotarev.Five
