module

public import Proof.CentralStability

@[expose] public section

/-!
Two independent estimates suffice. In the first one the third absolute
moment may grow arbitrarily as long as it is o(√n). In the second one
the lower bound on ρ/√n is arbitrary but fixed.
-/
noncomputable section
namespace Zolotarev.Central
open MeasureTheory Real Filter Set Match Frequency Cut Bridge BerryEsseen
open scoped Topology

def score (P : ProbabilityMeasure ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  √n * (closedCDF (normalizedSumLaw P n) x - gaussianCDF x)

def Envelope (P : ProbabilityMeasure ℝ) (n : ℕ) (x : ℝ) : Prop :=
  normalScale * score P n x ≤ shape (p P) x / r P + 2/3 * excess P + tol/2 * ρ P

lemma almost_optimal : ∀ᶠ n : ℕ in atTop, optimum-tol/2 ≤ normalScale * CQ n := by
  have hc : (optimum-tol/2)/normalScale < esseenConstant := by
    rw [div_lt_iff₀ normalScale_pos,optimum_eq,tol]
    linarith
  filter_upwards [eventually_lower hc] with n hn
  rw [div_lt_iff₀ normalScale_pos] at hn
  linarith

theorem window_of_envelope {n : ℕ} {P : ProbabilityMeasure ℝ} {x : ℝ}
    (hn : optimum-tol/2 ≤ normalScale * CQ n)
    (hP : StandardizedLaw P) (hb : Beats P n x) (h : Envelope P n x) :
    Window P x := by
  apply stable hP
  have hm := standard_iff.mp hP
  have hr := hm.r_pos
  have hd : 0 ≤ ρ P := by
    have he := hm.excess_nonneg
    unfold excess at he
    linarith [binary_one hm]
  change CQ n * ρ P < score P n x at hb
  have hh : (optimum-tol/2) * ρ P < normalScale * score P n x :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hn hd)
      (by rw [mul_assoc]; exact mul_lt_mul_of_pos_left hb normalScale_pos)
  have he := mul_lt_mul_of_pos_left (hh.trans_le h) hr
  rw [mul_add,mul_add,mul_div_cancel₀ _ hr.ne'] at he
  linarith only [he]

def SmallRatio : Prop :=
  ∀ (k : ℕ → ℕ) (P : ℕ → ProbabilityMeasure ℝ) (x : ℕ → ℝ),
    Tendsto k atTop atTop → (∀ i, StandardizedLaw (P i)) →
    Tendsto (fun i => ρ (P i) / √(k i)) atTop (𝓝 0) →
    ∀ᶠ i in atTop, Envelope (P i) (k i) (x i)

def PositiveRatio : Prop :=
  ∀ a : ℝ, 0 < a → ∀ᶠ n : ℕ in atTop,
    ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P → ∀ x : ℝ, Beats P n x → ρ P / √n < a

theorem eventual_of_envelope (small : SmallRatio) (large : PositiveRatio) :
    ∀ᶠ n : ℕ in atTop, optimalConstant n = CQ n := by
  apply eventual_of_localization
  by_contra ht
  rw [eventually_atTop] at ht
  push Not at ht
  choose k hge P hs x hb hw using ht
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono hge tendsto_id
  have ha : Tendsto (fun i => ρ (P i) / √(k i)) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro a h
      filter_upwards with i
      have hm := standard_iff.mp (hs i)
      have hd := hm.excess_nonneg
      unfold excess at hd
      exact h.trans_le (div_nonneg (by linarith [binary_one hm]) (sqrt_nonneg _))
    · intro a h
      filter_upwards [hk.eventually (large a h)] with i hi
      exact hi _ (hs i) _ (hb i)
  obtain ⟨i,hi,he⟩ := ((hk.eventually almost_optimal).and (small k P x hk hs ha)).exists
  exact hw i (window_of_envelope hi (hs i) (hb i) he)

end Zolotarev.Central
