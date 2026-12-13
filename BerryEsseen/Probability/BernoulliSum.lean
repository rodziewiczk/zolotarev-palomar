module

public import BerryEsseen.Probability.BernoulliModel
public import BerryEsseen.Probability.TwoPointSum

/-!
# The actual normalized Bernoulli sum and both sides of its jumps

The iid law is a finite weighted Dirac sum at the standardized count atoms.
Consequently its closed CDF includes count k at the kth atom, while its
strict CDF stops before k. These identities make no sharp-error claim.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal

namespace BerryEsseen

/-- Location of the kth normalized Bernoulli sum atom. -/
def bernoulliSumAtom (p : ℝ) (n k : ℕ) : ℝ :=
  ((k : ℝ) - (n : ℝ) * p) / Real.sqrt ((n : ℝ) * (p * (1-p)))

/-- Its exact real binomial mass. -/
def bernoulliSumMass (p : ℝ) (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * p ^ k * (1-p) ^ (n-k)

/-- The binomial masses sum to one; the algebraic identity holds for all real p. -/
theorem sum_bernoulliSumMass (p : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), bernoulliSumMass p n j) = 1 := by
  calc
    (∑ j ∈ Finset.range (n+1), bernoulliSumMass p n j) = (p + (1-p)) ^ n := by
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro j _
      unfold bernoulliSumMass
      ring
    _ = 1 := by simp

theorem bernoulliSumMass_eq_weight (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (n k : ℕ) :
    (Mixture.binomialWeight n (Real.toNNReal (1-p)) (Real.toNNReal p) k : ℝ) =
      bernoulliSumMass p n k := by
  simp [Mixture.binomialWeight, bernoulliSumMass, hp.1.le,
    sub_nonneg.mpr hp.2.le]

private theorem standardizedBernoulli_coe_nnreal (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (standardizedBernoulli p hp : Measure ℝ) =
      Real.toNNReal (1-p) • Measure.dirac (-p / Real.sqrt (p*(1-p))) +
      Real.toNNReal p • Measure.dirac ((1-p) / Real.sqrt (p*(1-p))) := by
  exact standardizedBernoulli_coe p hp

/-- Sum of k positive atoms and n-k negative atoms, on the normalized scale. -/
theorem bernoulliSumAtom_eq_normalized (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    ((n-k : ℕ) * (-p / Real.sqrt (p*(1-p))) +
      (k : ℝ) * ((1-p) / Real.sqrt (p*(1-p)))) / Real.sqrt (n : ℝ) =
      bernoulliSumAtom p n k := by
  have hs := sqrt_mul_one_sub_pos_of_mem_Ioo hp
  have hn' : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [bernoulliSumAtom, Real.sqrt_mul (Nat.cast_nonneg n), Nat.cast_sub hk]
  field_simp
  ring

/-- Exact law of an actual iid standardized Bernoulli sum. -/
theorem normalizedSumLaw_standardizedBernoulli (p : ℝ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) (hn : 0 < n) :
    normalizedSumLaw (standardizedBernoulli p hp) n =
      ∑ k ∈ Finset.range (n+1),
        Mixture.binomialWeight n (Real.toNNReal (1-p)) (Real.toNNReal p) k •
          Measure.dirac (bernoulliSumAtom p n k) := by
  have hm : Measurable (fun x : Fin n → ℝ => ∑ i, x i) := by fun_prop
  have hd : Measurable (fun x : ℝ => x / Real.sqrt (n : ℝ)) := by fun_prop
  rw [normalizedSumLaw]
  change (Measure.pi (fun _ : Fin n => (standardizedBernoulli p hp : Measure ℝ))).map
    ((fun x : ℝ => x / Real.sqrt (n : ℝ)) ∘ (fun x : Fin n → ℝ => ∑ i, x i)) = _
  rw [← Measure.map_map hd hm, standardizedBernoulli_coe_nnreal,
    Mixture.iid_sum_law_two_dirac, Measure.map_finset_sum hd.aemeasurable]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Measure.map_smul _ hd.aemeasurable, Measure.map_dirac' hd,
    bernoulliSumAtom_eq_normalized p hp n k hn (by have := Finset.mem_range.mp hk; omega)]

/-- Ordering the standardized atoms is exactly ordering their integer counts. -/
theorem bernoulliSumAtom_le_iff (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (n : ℕ) (hn : 0 < n) (j k : ℕ) :
    bernoulliSumAtom p n j ≤ bernoulliSumAtom p n k ↔ j ≤ k := by
  have hs : 0 < Real.sqrt ((n : ℝ) * (p * (1-p))) :=
    Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) (mul_one_sub_pos_of_mem_Ioo hp))
  simp only [bernoulliSumAtom, div_le_div_iff_of_pos_right hs, sub_le_sub_iff_right,
    Nat.cast_le]

/-- Strict ordering retains the jump at the reference count. -/
theorem bernoulliSumAtom_lt_iff (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (n : ℕ) (hn : 0 < n) (j k : ℕ) :
    bernoulliSumAtom p n j < bernoulliSumAtom p n k ↔ j < k := by
  have hs : 0 < Real.sqrt ((n : ℝ) * (p * (1-p))) :=
    Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) (mul_one_sub_pos_of_mem_Ioo hp))
  simp only [bernoulliSumAtom, div_lt_div_iff_of_pos_right hs, sub_lt_sub_iff_right,
    Nat.cast_lt]

/-- Closed CDF at count k includes the mass at k, even at both endpoint counts. -/
theorem closedCDF_standardizedBernoulli_sum (p : ℝ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : k ≤ n) :
    closedCDF (normalizedSumLaw (standardizedBernoulli p hp) n) (bernoulliSumAtom p n k) =
      ∑ j ∈ Finset.range (k+1), bernoulliSumMass p n j := by
  classical
  rw [closedCDF, normalizedSumLaw_standardizedBernoulli p hp n hn, Mixture.real_finset_sum]
  simp only [measureReal_nnreal_smul_apply, Measure.dirac_real_apply, Set.indicator_apply,
    Pi.one_apply, Set.mem_Iic,
    bernoulliSumAtom_le_iff p hp n hn, bernoulliSumMass_eq_weight p hp]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have he : (Finset.range (n+1)).filter (fun j => j ≤ k) = Finset.range (k+1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [he]

/-- At the last count atom, the closed CDF is exactly one. -/
theorem closedCDF_standardizedBernoulli_sum_last (p : ℝ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) (hn : 0 < n) :
    closedCDF (normalizedSumLaw (standardizedBernoulli p hp) n) (bernoulliSumAtom p n n) = 1 := by
  rw [closedCDF_standardizedBernoulli_sum p hp n hn n le_rfl, sum_bernoulliSumMass]

/-- Strict CDF at count k stops before k; in particular it is zero at k=0. -/
theorem strictCDF_standardizedBernoulli_sum (p : ℝ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : k ≤ n) :
    (normalizedSumLaw (standardizedBernoulli p hp) n).real (Set.Iio (bernoulliSumAtom p n k)) =
      ∑ j ∈ Finset.range k, bernoulliSumMass p n j := by
  classical
  rw [normalizedSumLaw_standardizedBernoulli p hp n hn, Mixture.real_finset_sum]
  simp only [measureReal_nnreal_smul_apply, Measure.dirac_real_apply, Set.indicator_apply,
    Pi.one_apply, Set.mem_Iio,
    bernoulliSumAtom_lt_iff p hp n hn, bernoulliSumMass_eq_weight p hp]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have he : (Finset.range (n+1)).filter (fun j => j < k) = Finset.range k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [he]

/-- The jump at the kth atom is exactly its binomial mass. -/
theorem cdfJump_standardizedBernoulli_sum (p : ℝ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : k ≤ n) :
    closedCDF (normalizedSumLaw (standardizedBernoulli p hp) n) (bernoulliSumAtom p n k) -
      (normalizedSumLaw (standardizedBernoulli p hp) n).real
        (Set.Iio (bernoulliSumAtom p n k)) = bernoulliSumMass p n k := by
  rw [closedCDF_standardizedBernoulli_sum p hp n hn k hk,
    strictCDF_standardizedBernoulli_sum p hp n hn k hk, Finset.sum_range_succ]
  ring

end BerryEsseen
