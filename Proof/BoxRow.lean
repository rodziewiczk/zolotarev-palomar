module

public import Proof.BoxEndpoints
public import Proof.IntegralCover

@[expose] public section

/-! Any number of panels on any integral subinterval of [0,12]. -/
namespace Zolotarev.Projection
open Real Seven.FP Set
variable {v y z X d Y : ℝ} {I J A B : Box} {P : Point}
variable {u p w : ℝ} {U W : Box} {mode : Bool}
variable {n : ℕ}
variable {l r N i : ℕ}

lemma Roof.plus (R S : Roof) : (R.add S).value = R.value+S.value := by
  simp only [Roof.value,Roof.add,val_add]
  ring

lemma row_cover {g : ℝ → ℝ} (f : ℕ → Roof) (hl : l ≤ r)
    (h : ∀ i < N, ∀ u ∈ Ioc (edge l r N i) (edge l r N (i+1)), Below (g u) (f i))
    (hi : i ≤ N) : Cover g (Ioc l (edge l r N i)) (stride l r N*(rowSum f i).value) := by
  induction i with
  | zero =>
    rw [edge_zero,rowSum,Roof.value,sub_self,mul_zero]
    simpa using cover_const (f := g) (a := (l:ℝ)) (c := 0) le_rfl (by simp)
  | succ i ih =>
    have he := edge_mono hl N (show i ≤ i+1 by omega)
    have h₀ := edge_mono hl N (Nat.zero_le i)
    rw [edge_zero] at h₀
    have hc := (ih (by omega)).append (cover_const he (c := (f i).value) (h i hi)) h₀ he
    have hr : edge l r N (i+1)-edge l r N i = stride l r N := by
      rw [edge,edge,Nat.cast_succ];ring
    rw [hr] at hc
    rw [rowSum,Roof.plus,mul_add]
    exact hc

theorem Window.row (h : Window n p v w mode J W) (hl : l ≤ r) (hr : r ≤ 12)
    (hn : 0 < N) : Cover (need mode n p v w) (Ioc (l:ℝ) r)
      (stride l r N*(rowRoof mode J W l r N).value) := by
  have hh (i : ℕ) (hi : i < N) (u : ℝ) (hu : u ∈ Ioc (edge l r N i) (edge l r N (i+1))) :
      Below (need mode n p v w u) (panelRoof mode J W (panelRange l r N i)) := by
    have hx := edge_mono hl N (Nat.zero_le i)
    have hy := edge_mono hl N (show i+1 ≤ N from hi)
    rw [edge_zero] at hx
    rw [edge_last _ _ hn] at hy
    exact h.panel ⟨lt_of_le_of_lt ((Nat.cast_nonneg _).trans hx) hu.1,
      hu.2.trans (hy.trans (by exact_mod_cast hr))⟩ (cell_enc hl hn hu)
  have hc := row_cover (fun i => panelRoof mode J W (panelRange l r N i))
    hl hh (le_refl N)
  rw [edge_last _ _ hn] at hc
  exact hc

end Zolotarev.Projection
