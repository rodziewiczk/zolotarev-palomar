module

public import Proof.Zolotarev.GaussianComparison
public import Proof.Zolotarev.PackedModel

@[expose] public section

/-!
The binary inequality can be used at a random threshold. All weights and
the primitive are in units of the normal density at the origin.
-/

noncomputable section
namespace Zolotarev.Cut

open Real Set MeasureTheory ProbabilityTheory

variable {F : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {n : ℕ} {U : Columns n Ω} {s₀ s₁ η t p H r : ℝ} {a : ℕ → ℝ}

def tally (n : ℕ) (a : ℕ → ℝ) (x : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), if x j ≤ t then a j else 0

def switched (U : Columns n Ω) (a : ℕ → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  tally n a (fun j => T U j ω) t

def BinaryBound (F : ℝ → ℝ) (n : ℕ) (p H : ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ r : ℝ, √n*(tally n a Nat.cast (n*p+r) - F (r/√(n*(p*(1-p))))) ≤ H*binaryThird p

lemma Hyp.int_switched (h : Hyp μ U s₀ s₁) (a : ℕ → ℝ) (t : ℝ) :
    Integrable (switched U a t) μ := by
  unfold switched tally
  apply integrable_finsetSum
  intro j _
  have hs : MeasurableSet {ω | T U j ω ≤ t} :=
    measurableSet_le (measurable_const.add (h.measW j)) measurable_const
  refine ((integrable_const (a j) : Integrable _ μ).indicator hs).congr ?_
  exact Filter.Eventually.of_forall fun ω => by simp [Set.indicator]

omit [MeasurableSpace Ω] in
lemma shifted_tally (ha : ∀ j ≤ n, 0 ≤ a j) {ω : Ω} (ho : Ordered U η ω) (t : ℝ) :
    switched U a t ω ≤ tally n a Nat.cast (t-stopped U η t ω+overshoot U η t ω) := by
  unfold switched tally
  apply Finset.sum_le_sum
  intro j hj
  have hn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hs : T U j ω ≤ t
  · rw [ite_eq_left hs, ite_eq_left (shift ho hn hs)]
  · rw [ite_eq_right hs]
    split
    · exact ha j hn
    · exact le_rfl

lemma scales_sample (n : ℕ) (v : ℝ) : scales (n*v) = n*scales v*√n := by
  rw [scale_mul (by positivity),scales,pow_succ,Real.sq_sqrt (by positivity)]
  ring

omit [MeasurableSpace Ω] in
lemma BinaryBound.pointwise (hb : BinaryBound F n p H a) (hf : Bell F)
    (ha : ∀ j ≤ n, 0 ≤ a j) {ω : Ω} (ho : Ordered U η ω)
    (hv : 0 < n*(p*(1-p))) (ht : t = n*p+r) :
    n*scales (p*(1-p))*(√n*switched U a t ω-H*binaryThird p) ≤
      smooth F r (n*(p*(1-p))) (stopped U η t ω) + n*(p*(1-p))*overshoot U η t ω := by
  let x := stopped U η t ω - overshoot U η t ω
  have h₁ := shifted_tally ha ho t
  rw [show t-stopped U η t ω+overshoot U η t ω = n*p+(r-x) by dsimp [x]; linarith] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ (sqrt_nonneg (n:ℝ))
  have hb' := hb (r-x)
  have he := hf.smooth_lip hv r x (stopped U η t ω)
  rw [show x-stopped U η t ω = -overshoot U η t ω by dsimp [x]; ring,
    abs_neg,abs_of_nonneg (overshoot_nonneg _ _ _ _)] at he
  refine le_trans (b := smooth F r (n*(p*(1-p))) x) ?_ ?_
  · rw [smooth,scales_sample,mul_assoc ((n:ℝ)*scales (p*(1-p)))]
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by positivity) (scale_nonneg _))
  · linarith [le_abs_self (smooth F r (n*(p*(1-p))) x -
        smooth F r (n*(p*(1-p))) (stopped U η t ω))]

theorem Hyp.cdf (h : Hyp μ U s₀ s₁) (hb : BinaryBound F n p H a) (hf : Bell F)
    (ha : ∀ j ≤ n, 0 ≤ a j) (ho : ∀ᵐ ω ∂μ, Ordered U η ω) (hn : 0 < (n:ℝ))
    (hv : 0 < n*(p*(1-p))) (ht : t = n*p+r) (w : ℝ) :
    scales (p*(1-p))*(√n*((∫ ω, switched U a t ω ∂μ) - F (r/√w))-H*binaryThird p) ≤
      p*(1-p)*(∫ ω, overshoot U η t ω ∂μ) +
      (selected F U η t r (n*(p*(1-p))) μ - heat F r (n*(p*(1-p))) w 0)/n := by
  have hi := (h.int_switched a t).const_mul (√n)
  have hj := hf.int_smooth (h.int_stopped ho t) hv r
  have hk := (h.int_overshoot η t).const_mul (n*(p*(1-p)))
  have he := integral_mono_ae
    ((hi.sub (integrable_const (H*binaryThird p))).const_mul (n*scales (p*(1-p))))
    (hj.add hk) (ho.mono fun _ hw => hb.pointwise hf ha hw hv ht)
  simp only [Pi.add_apply, Pi.sub_apply, integral_const_mul, integral_sub hi (integrable_const _),
    integral_const, probReal_univ, one_smul, integral_add hj hk] at he
  rw [← sub_le_iff_le_add',le_div_iff₀ hn,heat,spread,arg,sub_zero,scales_sample,selected]
  linarith only [he]

end Zolotarev.Cut
