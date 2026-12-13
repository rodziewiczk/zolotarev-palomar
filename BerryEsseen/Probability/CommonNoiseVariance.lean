module

public import BerryEsseen.Probability.CommonNoiseLaw
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The exact variance at a fixed count

The count `k` selects `k` positive-component noises and `n-k` negative-
component noises. Their sum has variance `(n-k)s₀ + k s₁`; this is generally
different from the marginal budget `n(qs₀+ps₁)`. Only second moments are
required here, with no support bound or fourth-moment hypothesis.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace BerryEsseen.Mixture

/-- Summing a value on an initial segment and another on its complement. -/
theorem sum_count_values (n k : ℕ) (hk : k ≤ n) (s₀ s₁ : ℝ) :
    (∑ i : Fin n, if i.val < k then s₁ else s₀) =
      (n - k : ℕ) * s₀ + (k : ℝ) * s₁ := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < k then s₁ else s₀) n]
  have hn : n = k + (n-k) := by omega
  rw [hn, Finset.sum_range_add]
  have hfirst : (∑ i ∈ Finset.range k, if i < k then s₁ else s₀) = k * s₁ := by
    simp only [Finset.sum_congr rfl (fun i hi => ite_eq_left (Finset.mem_range.mp hi))]
    simp
  have hlast : (∑ i ∈ Finset.range (n-k), if k+i < k then s₁ else s₀) = (n-k : ℕ) * s₀ := by
    simp
  rw [hfirst, hlast]
  rw [show k + (n-k) - k = n-k by omega]
  ring

/-- The fixed-count second moment on the actual paired-noise space. -/
theorem commonNoiseSum_second_moment
    (ν₀ ν₁ : Measure ℝ) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hInt₀ : Integrable (fun x : ℝ => x ^ 2) ν₀)
    (hInt₁ : Integrable (fun x : ℝ => x ^ 2) ν₁)
    (hMean₀ : (∫ x : ℝ, x ∂ν₀) = 0)
    (hMean₁ : (∫ x : ℝ, x ∂ν₁) = 0)
    (n k : ℕ) (hk : k ≤ n) :
    (∫ ω, (commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)) ^ 2
      ∂pairedNoiseLaw ν₀ ν₁ n) =
      (n-k : ℕ) * (∫ x : ℝ, x ^ 2 ∂ν₀) + (k : ℝ) * (∫ x : ℝ, x ^ 2 ∂ν₁) := by
  let μ := pairedNoiseLaw ν₀ ν₁ n
  let X := fun (i : Fin n) (ω : Fin n → ℝ × ℝ) =>
    if i.val < k then (ω i).2 else (ω i).1
  have hXm : ∀ i, Measurable (X i) := by
    intro i
    dsimp [X]
    split <;> fun_prop
  have hXp : ∀ i, MemLp (X i) 2 μ := by
    intro i
    apply (memLp_two_iff_integrable_sq (hXm i).aestronglyMeasurable).2
    dsimp [X]
    split
    · exact (pairedNoiseLaw_snd_preserving ν₀ ν₁ n i).integrable_comp_of_integrable hInt₁
    · exact (pairedNoiseLaw_fst_preserving ν₀ ν₁ n i).integrable_comp_of_integrable hInt₀
  have hX0 : ∀ i, (∫ ω, X i ω ∂μ) = 0 := by
    intro i
    dsimp [X]
    split
    · have hp := pairedNoiseLaw_snd_preserving ν₀ ν₁ n i
      have hi := integral_map (f := fun x : ℝ => x) hp.aemeasurable (by fun_prop)
      rw [hp.map_eq] at hi
      exact hi.symm.trans hMean₁
    · have hp := pairedNoiseLaw_fst_preserving ν₀ ν₁ n i
      have hi := integral_map (f := fun x : ℝ => x) hp.aemeasurable (by fun_prop)
      rw [hp.map_eq] at hi
      exact hi.symm.trans hMean₀
  have hXind : iIndepFun X μ := independent_selectedNoise (pairedNoiseLaw_independent ν₀ ν₁ n) k
  have hsum0 : (∫ ω, (∑ i, X i ω) ∂μ) = 0 := by
    rw [integral_finsetSum _ (fun i _ => (hXp i).integrable (by norm_num))]
    simp [hX0]
  have hv := IndepFun.variance_sum (s := Finset.univ) (fun i _ => hXp i)
    (fun i _ j _ hij => hXind.indepFun hij)
  have hv' : (∫ ω, (∑ i, X i ω) ^ 2 ∂μ) = ∑ i, (∫ ω, X i ω ^ 2 ∂μ) := by
    have hm : Measurable (fun ω => ∑ i, X i ω) :=
      Finset.measurable_sum _ (fun i _ => hXm i)
    have hfun : (∑ i, X i) = (fun ω => ∑ i, X i ω) := by
      funext ω
      simp only [Finset.sum_apply]
    rw [hfun] at hv
    rw [variance_eq_integral hm.aemeasurable, hsum0] at hv
    simp_rw [variance_eq_integral (hXm _).aemeasurable, hX0, sub_zero] at hv
    exact hv
  change (∫ ω, (∑ i, X i ω) ^ 2 ∂μ) = _
  rw [hv']
  have hcomp (i : Fin n) : (∫ ω, X i ω ^ 2 ∂μ) =
      if i.val < k then (∫ x : ℝ, x ^ 2 ∂ν₁) else (∫ x : ℝ, x ^ 2 ∂ν₀) := by
    dsimp [X]
    split
    · have hp := pairedNoiseLaw_snd_preserving ν₀ ν₁ n i
      have hi := integral_map (f := fun x : ℝ => x ^ 2) hp.aemeasurable (by fun_prop)
      rw [hp.map_eq] at hi
      exact hi.symm
    · have hp := pairedNoiseLaw_fst_preserving ν₀ ν₁ n i
      have hi := integral_map (f := fun x : ℝ => x ^ 2) hp.aemeasurable (by fun_prop)
      rw [hp.map_eq] at hi
      exact hi.symm
  simp_rw [hcomp]
  exact sum_count_values n k hk _ _

end BerryEsseen.Mixture
