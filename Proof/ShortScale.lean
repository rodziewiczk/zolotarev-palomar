module

public import Proof.ShortPrices

@[expose] public section

/-! Each successful scale choice pays for a bound on the moment excess.
This makes the next, smaller, scale admissible. -/

noncomputable section
namespace Zolotarev.Short
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Bridge
open Seven.Comparison Seven.FP Seven.Tariff

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b L q₀ R D r₀ u y lam : ℝ}

structure Region (μ : Measure ℝ) (r₀ L q₀ : ℝ) : Prop where
  lower : r₀ ≤ r μ
  len : period μ ≤ L
  bound : max (p μ) (q μ) ≤ q₀

lemma region (hm : Standard μ) (hp : p μ ∈ Icc a b)
    (ha : r₀^2 ≤ a*(1-a)) (hb : b ≤ 1/2)
    (hl : 1 ≤ L*r₀) (hL : 0 ≤ L) (hq : 1-a ≤ q₀) :
    Region μ r₀ L q₀ := by
  have hr : r₀ ≤ r μ := by
    have hh := hm.r_sq
    rw [show q μ=1-p μ by linarith [hm.p_add_q]] at hh
    nlinarith only [hh,hm.r_pos,ha,mul_nonneg (sub_nonneg.mpr hp.1)
      (show 0 ≤ 1-a-p μ by linarith [hp.1,hp.2])]
  refine ⟨hr,?_,max_le (by linarith [hp.1,hp.2]) (by linarith [hm.p_add_q,hp.1])⟩
  rw [period,div_le_iff₀ hm.r_pos]
  exact hl.trans (mul_le_mul_of_nonneg_left hr hL)

lemma allowed (hm : Standard μ) (h : Region μ r₀ L q₀) (he : excess μ ≤ u)
    (hc : lam ∈ Ico (0:ℝ) 1) (ha : 0 < y)
    (hy : y*(1+u) ≤ r₀) (hs : (1-lam)*q₀ ≤ y^2)
    (hl : 5*b*(1-lam) ≤ 3.14*2*y) (hd : L+lam*u ≤ b)
    (hz : 2+u ≤ 1.023*(2+lam*u)) :
    Valid μ lam ∧ zone μ (costScale μ lam) false ∧ costScale μ lam ≤ b := by
  have ht : costScale μ lam ≤ b :=
    (add_le_add h.len (mul_le_mul_of_nonneg_left he hc.1)).trans hd
  have hm' : y ≤ m μ := by
    refine le_trans ?_ (mean_lower hm)
    rw [le_div_iff₀ (by linarith [hm.excess_nonneg] : 0 < 1+excess μ)]
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) ha.le).trans (hy.trans h.lower)
  refine ⟨bounds_valid hm hc ha hm' h.bound ht hs hl,?_,ht⟩
  simp only [zone,costScale,Bool.false_eq_true,ite_false]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hc.1 hm.excess_nonneg)
  · rcases le_total (1.023*lam) 1 with h₁|h₁
    · linarith only [two_period hm,hz,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr h₁)]
    · linarith only [two_period hm,mul_le_mul_of_nonneg_right h₁ hm.excess_nonneg]

end Zolotarev.Short
