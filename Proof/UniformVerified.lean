module

public import Proof.UniformGrid

@[expose] public section

noncomputable section
namespace Zolotarev.Uniform
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Seven.Comparison Seven.Tariff

variable {d n k : ℕ} {D a s t u : ℝ}

def Good (a v g : ℝ) : Prop :=
  ∀ F H : ℝ → ℝ, IntegrableOn F half → IntegrableOn H half →
    (∀ s ∈ half, F s ≤ freq a s) → (∀ s ∈ half, H s ≤ move a s) →
    (∫ s in half, F s) ≤ v ∧ (∫ s in half, H s) + boundary a ≤ g

lemma prices {v g : ℝ} (hn : 19 ≤ sampleSize d) (hd : D ∈ Icc (2:ℝ) 3)
    (h : Good (√(sampleSize d)/D) v g) : V d D false ≤ v ∧ G d D ≤ g := by
  obtain ⟨h₁,h₂⟩ := h _ _ ((v_int d D false).const_mul (√(sampleSize d)))
    ((body_int d hd.1).const_mul (√(sampleSize d))) (fun _ hs => freq_bound hn hd hs)
    (fun _ hs => move_bound hn hd hs)
  rw [integral_const_mul] at h₁ h₂
  rw [G_eq d hd.1,mul_add]
  exact ⟨h₁, (add_le_add le_rfl (edge_bound d hd)).trans h₂⟩

end Zolotarev.Uniform

namespace Zolotarev.Uniform.Grid
open MeasureTheory Set Real BerryEsseen Seven.Comparison Seven.Tariff Seven.FP
variable {s a : ℝ} {i j l r N v g : ℕ}

variable {k : ℕ}

lemma panel_bound (hl : Dn a l) (hr : Up a r)
    (mode : Bool) (hn : 0 < N) (hg : N%25 = 0) (hk : k < N)
    (hs : s ∈ Ioo ((k:ℝ)/(↑(2*N:ℕ):ℝ)) (((k+1:ℕ):ℝ)/(↑(2*N:ℕ):ℝ))) :
    s ∈ half ∧ (if mode then freq a s else move a s) ≤ val (panel l r N mode k) := by
  have hn' : 0 < (↑(2*N:ℕ):ℝ) := by positivity
  have hi : Dn s (k*M/(2*N)) := by
    apply le_trans _ hs.1.le
    have hh := cast_dn (k*M) (2*N)
    rw [Nat.cast_mul,Nat.cast_mul (m := k)] at hh
    unfold val
    have hm := mp
    field_simp
    linarith
  have hj : Up s ((k+1)*M/(2*N)+1) := by
    refine ⟨le_trans (by positivity) hs.1.le,hs.2.le.trans ?_⟩
    have hh := cast_up ((k+1)*M) (show 0<2*N by omega)
    rw [Nat.cast_mul,Nat.cast_mul (m := (k+1)*M/(2*N)+1),Nat.cast_add (m := (k+1)*M/(2*N)),Nat.cast_one] at hh
    unfold val
    have hm := mp
    rw [Nat.cast_add (m := (k+1)*M/(2*N)),Nat.cast_one]
    field_simp
    linarith
  have hu : s ∈ half := by
    refine ⟨lt_of_le_of_lt (by positivity) hs.1,hs.2.trans_le ?_⟩
    rw [div_le_iff₀ hn',Nat.cast_mul,Nat.cast_ofNat]
    linarith [show ((k+1:ℕ):ℝ) ≤ N by exact_mod_cast hk]

  refine ⟨hu,?_⟩
  cases mode
  next =>
    apply g_bound hu hi hj hl hr (line := decide (25*(k+1) ≤ 18*N)) ?_
    rw [decide_eq_true_iff]
    obtain ⟨ha,hb⟩ := hs
    rw [div_lt_iff₀ hn',Nat.cast_mul,Nat.cast_ofNat] at ha
    rw [lt_div_iff₀ hn',Nat.cast_mul,Nat.cast_ofNat] at hb
    constructor
    · intro hw
      have hh : (25:ℝ)*(↑(k+1:ℕ):ℝ) ≤ 18*N := by exact_mod_cast hw
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < N by positivity)
      linarith
    · intro hw
      by_contra ht
      have hh : 18*N ≤ 25*k := by omega
      have ha' : (18:ℝ)*N ≤ 25*k := by exact_mod_cast hh
      linarith only [ha,ha',mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) N)]

  next => exact v_bound hu hi hj hl hr

lemma total_bound (hl : Dn a l) (hr : Up a r) (mode : Bool) (hn : 0 < N) (hg : N%25 = 0)
    {F : ℝ → ℝ} (hi : IntegrableOn F half) (hu : ∀ s ∈ half, F s ≤ if mode then freq a s else move a s) :
    (∫ s in half, F s) ≤ val (total l r N mode) := by
  have hh : (N:ℝ) / (↑(2*N:ℕ):ℝ) = 1/2 := by
    push_cast
    field_simp
  rw [half,← hh,← integrableOn_Ioc_iff_integrableOn_Ioo] at hi
  have ht := sum_tiles (w := panel l r N mode) (by omega : 0 < 2*N) hi (by
    intro k hk s hs
    have he := panel_bound hl hr mode hn hg hk hs
    exact (hu s he.1).trans he.2) (le_refl N)
  rw [hh,integral_Ioc_eq_integral_Ioo] at ht
  have ha : Up (val (addTiles (panel l r N mode) N)) (addTiles (panel l r N mode) N) :=
    ⟨nn _,le_rfl⟩
  exact ht.trans (ha.divNat (by omega : 0 < 2*N)).2

theorem cover (hc : check l r N v g = true) (hl : Dn a l)
    (next : Dn a r → Good a (val v) (val g)) : Good a (val v) (val g) := by
  rcases le_total a (val r) with h|h
  · have hr : Up a r := ⟨(nn _).trans hl,h⟩
    rw [check,decide_eq_true_iff] at hc
    obtain ⟨hn,hg,hv,ht⟩ := hc
    intro F H hF hH h₁ h₂
    have he := total_bound hl hr true hn hg hF h₁
    have hu := add_le_add (total_bound hl hr false hn hg hH h₂) (end_bound hl hr)
    rw [← val_add] at hu
    exact ⟨he.trans (val_mono hv),hu.trans (val_mono ht)⟩
  · exact next h

end Zolotarev.Uniform.Grid
