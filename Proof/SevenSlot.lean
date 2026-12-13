module

public import Proof.SevenRemainder

@[expose] public section

/-!
The split points 3/8 and 2/3 align with a uniform grid of size
divisible by 24. Endpoints of the panels have Lebesgue measure zero.
-/

noncomputable section
namespace Zolotarev.Seven.Grid

open MeasureTheory Set Real Smoothing Frequency FP

variable {k l r x y : ℕ} {b s : ℝ}

variable {i N : ℕ} {L H : ℝ → ℝ}

def piece (L H : ℝ → ℝ) (s : ℝ) := if s ≤ τ then L s else H s

def panelRule (A : ℕ → ℕ → ℕ) (B : ℕ → ℕ → Bool → ℕ) (N i : ℕ) :=
  let x := i*M/N
  let y := (i+1)*M/N+1
  if 8*(i+1) ≤ 3*N then A x y else B x y (decide (3*(i+1) ≤ 2*N))

lemma slot_rule {A : ℕ → ℕ → ℕ} {B : ℕ → ℕ → Bool → ℕ}
    (hn : 0 < N) (hg : N%24=0) (hi' : i < N)
    (hL : ∀ {s : ℝ} {x y : ℕ}, Dn s x → Up s y → s ∈ Ioo 0 τ → L s ≤ val (A x y))
    (hH : ∀ {s : ℝ} {x y : ℕ}, Dn s x → Up s y → s ∈ Ioo τ 1 →
      ∀ line : Bool, (line = true ↔ 6*s ≤ 4) → H s ≤ val (B x y line))
    (hs : s ∈ Ioo ((i:ℝ)/N) (((i+1:ℕ):ℝ)/N)) :
    piece L H s ≤ val (panelRule A B N i) := by
  have hn' : 0 < (N:ℝ) := by positivity
  have hx : Dn s (i*M/N) := by
    apply le_trans _ hs.1.le
    have hh := cast_dn (i*M) N
    rw [Nat.cast_mul,Nat.cast_mul] at hh
    unfold val
    have hm := mp
    field_simp
    linarith
  have hy : Up s ((i+1)*M/N+1) := by
    refine ⟨le_trans (by positivity) hs.1.le,hs.2.le.trans ?_⟩
    have hh := cast_up ((i+1)*M) hn
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add (m := (i+1)*M/N),Nat.cast_one] at hh
    unfold val
    have hm := mp
    rw [Nat.cast_add (m := (i+1)*M/N),Nat.cast_one]
    field_simp
    linarith
  have hz : 0 < s := lt_of_le_of_lt (by positivity) hs.1
  have hs₁ : s < 1 := hs.2.trans_le ((div_le_iff₀ hn').mpr (by
    rw [one_mul]; exact_mod_cast hi'))
  have ha := (div_lt_iff₀ hn').mp hs.1
  have hb := (lt_div_iff₀ hn').mp hs.2
  unfold piece panelRule
  split_ifs with hsτ h8 h8
  · have hs' : s < τ := by
      have hh : (8:ℝ)*(↑(i+1:ℕ):ℝ) ≤ 3*N := by exact_mod_cast h8
      apply lt_of_mul_lt_mul_right _ hn'.le
      rw [τ]
      linarith
    exact hL hx hy ⟨hz,hs'⟩
  · have hh : 3*N ≤ 8*i := by omega
    have h : (3:ℝ)*N ≤ 8*i := by exact_mod_cast hh
    rw [τ,← mul_le_mul_iff_left₀ hn'] at hsτ
    linarith
  · have hh : (8:ℝ)*(↑(i+1:ℕ):ℝ) ≤ 3*N := by exact_mod_cast h8
    apply False.elim
    apply hsτ
    apply le_of_mul_le_mul_right _ hn'
    rw [τ]
    linarith
  · have h' : s ∈ Ioo τ 1 := ⟨not_le.mp hsτ,hs₁⟩
    apply hH hx hy h'
    rw [decide_eq_true_iff]
    constructor
    · intro hi
      have hh : (3:ℝ)*(↑(i+1:ℕ):ℝ) ≤ 2*N := by exact_mod_cast hi
      apply le_of_mul_le_mul_right _ hn'
      linarith
    · intro hi
      by_contra h
      have hh : 2*N ≤ 3*i := by omega
      have h' : (2:ℝ)*N ≤ 3*i := by exact_mod_cast hh
      linarith only [h',ha,mul_le_mul_of_nonneg_right hi hn'.le]

lemma slot (hl : Dn b l) (hr : Up b r) (hn : 0 < N) (hg : N%24=0) (hi' : i < N)
    (hL : ∀ s ∈ Ioo 0 τ, L s ≤ lo k b s) (hH : ∀ s ∈ Ioo τ 1, H s ≤ hi k b s)
    (hs : s ∈ Ioo ((i:ℝ)/N) (((i+1:ℕ):ℝ)/N)) :
    piece L H s ≤ val (panel k l r N i) := by
  exact slot_rule (A := first k l r) (B := second k r) hn hg hi'
    (fun hx hy h => (hL _ h).trans (low_le hl hr hx hy h))
    (fun hx hy h line hc => (hH _ h).trans (high_le hr hx hy h line hc)) hs

end Zolotarev.Seven.Grid
