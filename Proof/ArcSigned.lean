module

public import Proof.ArcValues

@[expose] public section

/-! Clear the positive denominator of the joint test before
squaring. Truncated subtraction implements its positive part. -/

noncomputable section
namespace Zolotarev.Arc
open Real MeasureTheory Set Seven.Direct Seven.Direct.Grid Seven.Tariff Seven.Comparison
variable {p i j k l r e : ℕ} {u t U : ℝ} {b : Bool}


def Test.low (q : Test) : ℝ := (q.c:ℝ)/q.b
def Test.tau (q : Test) : ℝ := (q.a:ℝ)/q.b
lemma Test.pos (q : Test) : 0 < q.tau :=
  div_pos (by exact_mod_cast q.ha) (by exact_mod_cast q.hb)

theorem signed {D X Y Z W : ℕ} {x y : ℝ} (q : Test)
    (hD : 0 < (D:ℝ)) (hx : (D:ℝ)*x+Y ≤ X) (hy : (D:ℝ)*y+W ≤ Z)
    (ht : 4*q.a*D*(8*Z*q.b)+(8*X*q.b-(8*Y*q.b+(q.c+q.a)*D))^2 <
      4*q.a*D*(8*W*q.b+q.c*D)) :
    Joint.test q.low q.tau (8*x) (8*y) < 0 := by
  let E := (D:ℝ)*q.b
  have hb : 0 < (q.b:ℝ) := by exact_mod_cast q.hb
  have he : 0 < E := by unfold E; positivity
  have ha := q.pos
  have h₁ : E*q.tau = (q.a:ℝ)*D := by unfold E Test.tau; field_simp
  have h₂ : E*q.low = (q.c:ℝ)*D := by unfold E Test.low; field_simp
  have hu : E * max (8*x-q.low-q.tau) 0 ≤
      (↑(8*X*q.b-(8*Y*q.b+(q.c+q.a)*D):ℕ):ℝ) := by
    rw [mul_max_of_nonneg _ _ he.le,mul_zero]
    refine max_le ?_ (Nat.cast_nonneg _)
    have hs (m n : ℕ) : (m:ℝ)-n ≤ ↑(m-n:ℕ) := by
      rcases le_total n m with h|h
      · exact le_of_eq (Nat.cast_sub h).symm
      · exact (sub_nonpos.mpr (by exact_mod_cast h)).trans (Nat.cast_nonneg _)
    have hh := hs (8*X*q.b) (8*Y*q.b+(q.c+q.a)*D)
    refine le_trans ?_ hh
    push_cast
    unfold E at *
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hx hb.le]
  have hv : E*(8*y-q.low) ≤ 8*(Z:ℝ)*q.b-(8*(W:ℝ)*q.b+q.c*D) := by
    unfold E at *
    linarith only [h₂,mul_le_mul_of_nonneg_right hy hb.le]
  have hs : (↑(4*q.a*D*(8*Z*q.b)+(8*X*q.b-(8*Y*q.b+(q.c+q.a)*D))^2:ℕ):ℝ) <
      ↑(4*q.a*D*(8*W*q.b+q.c*D):ℕ) := by exact_mod_cast ht
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hs
  have hw := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 4*((q.a:ℝ)*D))
  rw [← h₁] at hw
  have hm := pow_le_pow_left₀ (mul_nonneg he.le (le_max_right _ _)) hu 2
  rw [Joint.test,add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg E)
  have hz : 4*(E*q.tau)*(E*(8*y-q.low)) +
      (E*max (8*x-q.low-q.tau) 0)^2 < 0 := by
    refine lt_of_le_of_lt (add_le_add hw hm) ?_
    rw [h₁]
    linarith only [hs]
  linarith only [hz]

end Zolotarev.Arc
