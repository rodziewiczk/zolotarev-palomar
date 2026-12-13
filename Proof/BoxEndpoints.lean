module

public import Proof.BoxBound

@[expose] public section

/-! Outward rounding of equally spaced panel boundaries. -/
namespace Zolotarev.Projection
open Real Seven.FP Set
variable {v y z X d Y : ℝ} {I J A B : Box} {P : Point}
variable {u p w : ℝ} {U W : Box} {mode : Bool}
variable {n : ℕ}
variable {l r N i : ℕ}

noncomputable def stride (l r N : ℕ) := ((r:ℝ)-l)/N
noncomputable def edge (l r N i : ℕ) := (l:ℝ)+i*stride l r N

lemma val_nat (i : ℕ) : val (i*M) = i := by
  rw [val,Nat.cast_mul,mul_div_cancel_right₀ _ mp.ne']

lemma edge_enc (hl : l ≤ r) (hn : 0 < N) (i : ℕ) :
    Enc (edge l r N i) (.pos (l*M+(r-l)*i*M/N) (l*M+(r-l)*i*M/N+1)) := by
  have he : val ((r-l)*i*M) = (r-l:ℝ)*i := by
    rw [val_nat,Nat.cast_mul,Nat.cast_sub hl]
  have hs : edge l r N i = val (l*M) + val ((r-l)*i*M)/N := by
    rw [he,val_nat,edge,stride]
    ring
  rw [hs, Nat.add_assoc]
  exact encPos ((show Dn (val (l*M)) (l*M) from le_rfl).add
    ((show Dn (val ((r-l)*i*M)) ((r-l)*i*M) from le_rfl).divNat hn))
    ((show Up (val (l*M)) (l*M) from ⟨nn _,le_rfl⟩).add
      ((show Up (val ((r-l)*i*M)) ((r-l)*i*M) from ⟨nn _,le_rfl⟩).divNat hn))

lemma cell_enc (hl : l ≤ r) (hn : 0 < N) (hu : u ∈ Ioc (edge l r N i) (edge l r N (i+1))) :
    Enc u (panelRange l r N i) := by
  have ha := (edge_enc hl hn i).lo
  have hb := (edge_enc hl hn (i+1)).hi
  constructor <;> simp only [panelRange,Box.pos] at ha hb ⊢
  · exact ha.trans hu.1.le
  · exact hu.2.trans hb

lemma stride_nn (hl : l ≤ r) (N : ℕ) : 0 ≤ stride l r N :=
  div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hl)) (Nat.cast_nonneg _)

lemma edge_mono (hl : l ≤ r) (N : ℕ) : Monotone (edge l r N) := by
  intro i j h
  exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (stride_nn hl N)) _

lemma edge_zero (l r N : ℕ) : edge l r N 0 = l := by simp [edge]

lemma edge_last (l r : ℕ) (hn : 0 < N) : edge l r N N = r := by
  rw [edge,stride,mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)]
  ring

end Zolotarev.Projection
