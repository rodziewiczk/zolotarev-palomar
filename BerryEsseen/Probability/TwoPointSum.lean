module

public import BerryEsseen.Probability.BinomialMixture
public import BerryEsseen.Probability.CommonNoiseVariance

/-!
# Actual iid sums of two-point measures

The general mixture theorem is specialized to Dirac components. Each fixed
count has a deterministic sum, so the binomial mixture becomes a finite sum
of weighted Dirac measures. No CDF or distributional identity is assumed.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal

namespace BerryEsseen.Mixture

/-- A finite product of Dirac coordinates has the deterministic sum. -/
theorem sum_law_pi_dirac (n : ℕ) (a : Fin n → ℝ) :
    (Measure.pi (fun i => Measure.dirac (a i))).map (fun x : Fin n → ℝ => ∑ i, x i) =
      Measure.dirac (∑ i, a i) := by
  have hi (i : Fin n) : ∀ᵐ x ∂Measure.pi (fun i => Measure.dirac (a i)), x i = a i := by
    have h : ∀ᵐ y ∂Measure.dirac (a i), y = a i := by simp
    exact (measurePreserving_eval (fun i => Measure.dirac (a i)) i).quasiMeasurePreserving.ae
      h
  have hall : ∀ᵐ x ∂Measure.pi (fun i => Measure.dirac (a i)), ∀ i, x i = a i :=
    ae_all_iff.mpr hi
  have he : (fun x : Fin n → ℝ => ∑ i, x i) =ᵐ[Measure.pi (fun i => Measure.dirac (a i))]
      (fun _ => ∑ i, a i) := by
    filter_upwards [hall] with x hx
    exact Finset.sum_congr rfl (fun i _ => hx i)
  rw [Measure.map_congr he, Measure.map_const, measure_univ, one_smul]

/-- The canonical count law for Dirac components, including counts zero and n. -/
theorem prefix_sum_law_dirac (n k : ℕ) (hk : k ≤ n) (a b : ℝ) :
    (Measure.pi (fun i : Fin n => if i.val < k then Measure.dirac b else Measure.dirac a)).map
      (fun x : Fin n → ℝ => ∑ i, x i) =
      Measure.dirac ((n-k : ℕ) * a + (k : ℝ) * b) := by
  have hf : (fun i : Fin n => if i.val < k then Measure.dirac b else Measure.dirac a) =
      (fun i : Fin n => Measure.dirac (if i.val < k then b else a)) := by
    funext i
    split_ifs <;> rfl
  rw [hf, sum_law_pi_dirac, sum_count_values n k hk]

/-- The actual iid two-point sum law with arbitrary nonnegative weights. -/
theorem iid_sum_law_two_dirac (a b : ℝ) (q p : ℝ≥0) (n : ℕ) :
    (Measure.pi (fun _ : Fin n => q • Measure.dirac a + p • Measure.dirac b)).map
      (fun x : Fin n → ℝ => ∑ i, x i) =
      ∑ k ∈ Finset.range (n+1), binomialWeight n q p k •
        Measure.dirac ((n-k : ℕ) * a + (k : ℝ) * b) := by
  rw [iid_sum_law_two_component]
  apply Finset.sum_congr rfl
  intro k hk
  rw [prefix_sum_law_dirac n k (by have := Finset.mem_range.mp hk; omega)]

end BerryEsseen.Mixture
