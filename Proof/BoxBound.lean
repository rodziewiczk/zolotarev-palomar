module

public import Proof.BoxNeed

@[expose] public section

/-! Panels crossing the end of the inner arc also have to cover zero. -/
namespace Zolotarev.Projection
open Real Seven.FP Set
variable {v y z X d Y : ℝ} {I J A B : Box} {P : Point}
variable {u p w : ℝ} {U W : Box} {mode : Bool}
variable {n : ℕ}

structure Window (n : ℕ) (p v w : ℝ) (mode : Bool) (J W : Box) : Prop where
  size : 19 ≤ n
  variance : v ∈ Icc (0.13:ℝ) (1/4)
  identity : v = p*(1-p)
  width_eq : w = width n v
  skew : Enc (1-2*p) J
  spread : Enc w W
  side : mode = true → 0 ≤ 1-2*p

theorem Window.panel (h : Window n p v w mode J W) (hu : u ∈ Ioc (0:ℝ) 12)
    (ha : Enc u U) : Below (need mode n p v w u) (panelRoof mode J W U) := by
  have hw : 0 < w := h.width_eq.symm ▸ width_pos h.size (by linarith only [h.variance.1])
  have ht := ha.times h.spread hu.1.le hw.le
  rw [mul_comm u w] at ht
  have hl := ht.low (mul_pos hw hu.1).le
  have hh := ht.high (mul_pos hw hu.1).le
  have hb (he : w*u ≤ 2) := main_bound h.size h.variance h.identity h.width_eq hu he
    h.skew h.spread ha h.side
  have he (hy : ¬ w*u ≤ 2) : Below (need mode n p v w u) ⟨0,0⟩ := by
    simp [Below,need,hy,Roof.value]
  unfold panelRoof
  dsimp only
  split
  · rename_i hq
    have hx : val (2*M) < val (U.times W).pl :=
      (div_lt_div_iff_of_pos_right mp).mpr (Nat.cast_lt.mpr hq)
    rw [multTwo] at hx
    exact he (not_le_of_gt (hx.trans_le hl))
  split
  · rename_i hq
    apply hb
    rw [← multTwo]
    exact hh.2.trans ((div_le_div_iff_of_pos_right mp).mpr (Nat.cast_le.mpr hq))
  by_cases hy : w*u ≤ 2
  · exact (hb hy).left _
  · exact (he hy).right _

end Zolotarev.Projection
