module

public import BerryEsseen.Analysis.BinomialStirlingBounds

@[expose] public section

/-! The first two terms of the series for successive logarithmic
remainders already imply the cubic correction. -/
noncomputable section
namespace Zolotarev.Beta
open Set Real Function BerryEsseen Filter
open scoped Topology

def correction (x : ℝ) := 1/(12*x)-1/(360*x^3)

lemma two_terms {x : ℝ} (hx : 0 < x) :
    correction x - correction (x+1) ≤ 1/3*(1/(2*x+1))^2+1/5*((1/(2*x+1))^2)^2 := by
  unfold correction
  field_simp
  ring_nf
  linarith only [sq_nonneg x,hx,pow_pos hx 3,pow_pos hx 4]

lemma step {n : ℕ} (hn : 0 < n) :
    correction n - correction (↑(n+1) : ℝ) ≤
      stirlingLogRemainder n - stirlingLogRemainder (n+1) := by
  rw [stirlingLogRemainder_eq_log_stirlingSeq hn,
    stirlingLogRemainder_eq_log_stirlingSeq (Nat.succ_pos _),sub_sub_sub_cancel_right,
    Nat.cast_add,Nat.cast_one]
  refine (two_terms (Nat.cast_pos.mpr hn)).trans ?_
  cases n with
  | zero => omega
  | succ m =>
    have hs := Stirling.log_stirlingSeq_sdiff_hasSum m
    have he := hs.summable.sum_le_tsum (Finset.range 2) (by intros;positivity)
    rw [hs.tsum_eq] at he
    norm_num [Finset.sum_range_succ] at he ⊢
    exact he

theorem stirling_lower {n : ℕ} (hn : 0 < n) :
    correction n ≤ stirlingLogRemainder n := by
  have ha (j : ℕ) : correction n - stirlingLogRemainder n ≤
      correction (↑(n+j) : ℝ) - stirlingLogRemainder (n+j) := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [← Nat.add_assoc]
      linarith only [ih,step (Nat.add_pos_left hn j)]
  have ht : Tendsto (fun j : ℕ => ((n+j:ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (by simpa [Nat.add_comm] using tendsto_add_atTop_nat n)
  have he : Tendsto (fun j : ℕ => 1/(12*((n+j:ℕ):ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_const_nhds.pos_mul_atTop (by norm_num) ht)
  apply sub_nonpos.mp
  apply ge_of_tendsto' he
  intro j
  have hh := ha j
  unfold correction at *
  linarith only [hh,stirlingLogRemainder_nonneg (Nat.add_pos_left hn j),
    show (0:ℝ) ≤ 1/(360*((n+j:ℕ):ℝ)^3) by positivity]

end Zolotarev.Beta
