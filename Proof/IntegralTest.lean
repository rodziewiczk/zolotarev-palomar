module

public import Proof.IntegralPenalty
public import Proof.BoxRow

@[expose] public section

/-! Sufficient inequalities for a whole rectangle. The lower endpoint m
enters the price even when there is no upper endpoint for n. -/
noncomputable section
namespace Zolotarev.Projection
open Real Set MeasureTheory Central BerryEsseen Bridge
variable {n : ℕ} {u p v w d L : ℝ} {mode : Bool} {J W : Box}
open Zolotarev.Uniform (target)
variable {m : ℕ} {a b t q : ℝ}

def score (mode : Bool) (m : ℕ) (p v t L : ℝ) :=
  if mode then L+(t+(charge v+adjustMax m (p-peak))*normalScale)*v
  else m*(L-normalScale*(optimum*(1-2*v)-5/16))+t+normalScale*(charge v+0.14)

def Paid (n : ℕ) (p v : ℝ) : Prop :=
  ∃ M : ℝ, Major n p v M ∧ cost n v M ≤ -penalty n p

lemma price_nonneg (m : ℕ) (ha : 0 ≤ a) : 0 ≤ tailMax m a := by
  unfold tailMax rim
  positivity

lemma score_implies (hm : 19 ≤ m) (hn : m ≤ n) (hv : v ∈ Icc (0.13:ℝ) (1/4))
    (he : v = p*(1-p)) (hw : w = width n v)
    (ht : n*tailPrice n v ≤ t) (ht' : 0 ≤ t) (hs : score mode m p v t L ≤ 0) :
    cost n v (amount mode n p v w L) ≤ -penalty n p := by
  have hh := hm.trans hn
  have hp := normalScale_pos
  have hv' : 0 < v := by linarith only [hv.1]
  suffices hh' : cost n v (amount mode n p v w L)+penalty n p ≤ 0 by linarith only [hh']
  cases mode
  · rw [score,ite_eq_right (by decide)] at hs
    apply nonpos_of_mul_nonpos_right _ hp
    rw [cost_direct hh]
    have hc : 0 ≤ charge v := by
      unfold charge
      have : 0 ≤ 1-2*v := by linarith only [hv.2]
      positivity
    have hg : L-normalScale*(optimum*(1-2*v)-5/16) ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ (show (0:ℝ) < m by exact_mod_cast (show 0 < m by omega))
      linarith only [hs,ht',mul_nonneg hp.le hc,hp]
    have hz : penalty n p ≤ 0.14 := min_le_left _ _
    linarith only [hs,ht,mul_le_mul_of_nonneg_left hz hp.le,
      mul_le_mul_of_nonpos_right (show (m:ℝ) ≤ n by exact_mod_cast hn) hg]
  · rw [score,ite_eq_left rfl] at hs
    apply nonpos_of_mul_nonpos_right _ (mul_pos hv' hp)
    rw [cost_central hh hv.1 he hw]
    linarith only [hs,mul_le_mul_of_nonneg_left ht hv'.le,
      mul_le_mul_of_nonneg_left (adjust_max (p := p) hn le_rfl) (mul_pos hv' hp).le]

theorem Window.paid (h : Window n p v w mode J W) (hm : 19 ≤ m) (hn : m ≤ n)
    (ha : a ∈ Icc (0.13:ℝ) v)
    (hc : Cover (need mode n p v w) (Ioc 0 12) L)
    (hs : score mode m p v (tailMax m a) (L+0.0000001) ≤ 0) :
    Paid n p v :=
  ⟨_,h.major (h.finish hc),score_implies hm hn h.variance h.identity h.width_eq
    (tail_maximum hm hn ha.1 ⟨ha.2,h.variance.2⟩) (price_nonneg m (by linarith [ha.1])) hs⟩

end Zolotarev.Projection
