module

public import Proof.SevenTiles

@[expose] public section

/-!
Numerical rows have real consequences for every scale in their
closed interval. The columns for V and G are verified separately.
-/

noncomputable section
namespace Zolotarev.Seven.Tariff

open MeasureTheory Set Real BerryEsseen Comparison Frequency FP
variable {s x D : ℝ}
variable {i j l r : ℕ}

variable {N g v w : ℕ}

variable (d : ℕ)

def amount (D : ℝ) (mode : Option Bool) :=
  match mode with
  | none => G d D
  | some t => V d D t

lemma bound_ok (hd : 2 ≤ D) (hl : Dn D l) (hr : Up D r) (hl' : 0 < l)
    (mode : Option Bool) (hn : 0 < N) (hg : N%25 = 0) :
    amount d D mode ≤ val (bound d l r N mode) := by
  let f := tile d l r N mode
  have hh : (N:ℝ) / (↑(2*N:ℕ):ℝ) = 1/2 := by
    push_cast
    field_simp
  have hi := density_int d hd mode
  rw [half,← hh,← integrableOn_Ioc_iff_integrableOn_Ioo] at hi
  have ht := sum_tiles (w := f) (by omega : 0 < 2*N) hi
    (fun _ hk _ hs => tile_bound d hd hl hr hl' mode hn hg hk hs) (le_refl N)
  rw [hh,integral_Ioc_eq_integral_Ioo] at ht
  have ha : Up (val (addTiles f N)) (addTiles f N) := ⟨nn _,le_rfl⟩
  have hb := ha.divNat (by omega : 0 < 2*N)
  have hc := (size_up d).sqrt
  have hs : (∫ s in half, density d D mode s) ≤ val (addTiles f N/(2*N)+1) := ht.trans hb.2
  clear ht hb ha hi
  unfold f at hs
  cases mode
  next =>
    change (∫ s in half, body d D s) ≤ _ at hs
    rw [amount,G_eq d hd]
    have he := edge_price d hd hl hr hl'
    have h₁ := add_le_add hs he.2
    exact (mul_le_mul_of_nonneg_left h₁ (sqrt_nonneg _)).trans
      (hc.mul ⟨add_nonneg (nn _) (nn _),(val_add _ _).symm.le⟩).2
  next t =>
    rw [amount,V,bound,Nat.add_zero]
    exact (mul_le_mul_of_nonneg_left hs (sqrt_nonneg _)).trans (hc.mul ⟨nn _,le_rfl⟩).2

lemma val_mono (h : i ≤ j) : val i ≤ val j :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) mp.le

structure Pointwise (D : ℝ) (l g v w : ℕ) : Prop where
  moved : G d D ≤ val g
  basic : V d D false ≤ val v
  tight : l < 21560000000 → V d D true ≤ val w

theorem pointwise (ht : checkedAt d l r N g v w = true)
    (hd : 2 ≤ D) (hl : val l ≤ D) (hr : D ≤ val r) : Pointwise d D l g v w := by
  rw [checkedAt,decide_eq_true_iff] at ht
  obtain ⟨hn,hg,h₀,h₁,h₂,h₃⟩ := ht
  have hh := fun mode => bound_ok d hd hl (show Up D r from ⟨by linarith,hr⟩) h₀ mode hn hg
  refine ⟨(hh none).trans (val_mono h₁),(hh (some false)).trans (val_mono h₂),?_⟩
  intro hd'
  rcases h₃ with h|h
  · exact False.elim ((not_le.mpr hd') h)
  · exact (hh (some true)).trans (val_mono h)

end Zolotarev.Seven.Tariff
