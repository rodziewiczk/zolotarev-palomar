module

public import Proof.CountBridge
public import BerryEsseen.Probability.BernoulliSum
public import BerryEsseen.Analysis.GaussianPhase

@[expose] public section

/-!
The binary constant is the supremum of the actual normalized scores
of standardized Bernoulli laws. No maximizing parameter is assumed.
-/

noncomputable section
namespace Zolotarev.Bridge

open MeasureTheory Set Real ProbabilityTheory BerryEsseen Cut

def binaryScores (n : ℕ) : Set ℝ :=
  {c | ∃ (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1), c = normalizedScore (standardizedBernoulli p hp) n}

def CQ (n : ℕ) : ℝ := sSup (binaryScores n)

def normalScale := √(2*π)

lemma normalScale_pos : 0 < normalScale := by unfold normalScale; positivity

theorem normal_bell : Bell (fun x => normalScale*gaussianCDF x) := by
  intro x
  convert (hasDerivAt_gaussianCDF x).const_mul normalScale using 1
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,← mul_assoc]
  rw [← show normalScale = √(2*π) from rfl, mul_inv_cancel₀ normalScale_pos.ne', one_mul]
  congr 1
  ring

variable {p : ℝ} {n : ℕ}

lemma binaryScores_subset (n : ℕ) : binaryScores n ⊆ scoreSet n := by
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨_,standardizedBernoulli_standardized p hp,rfl⟩

theorem CQ_le (n : ℕ) : CQ n ≤ optimalConstant n := by
  have hp : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have h : (binaryScores n).Nonempty := ⟨_,_,hp,rfl⟩
  exact csSup_le_csSup (scoreSet_bddAbove n) h (binaryScores_subset n)

theorem score_le_CQ (hp : p ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    normalizedScore (standardizedBernoulli p hp) n ≤ CQ n :=
  le_csSup ((scoreSet_bddAbove n).mono (binaryScores_subset n)) ⟨_,hp,rfl⟩

theorem binary_error (hp : p ∈ Ioo (0:ℝ) 1) (n : ℕ) (x : ℝ) :
    √n*(closedCDF (normalizedSumLaw (standardizedBernoulli p hp) n) x - gaussianCDF x)
      ≤ CQ n * binaryThird p := by
  have h := (div_le_iff₀ (standardizedBernoulli_standardized p hp).thirdAbsoluteMoment_pos).mp
    (score_le_CQ hp n)
  rw [thirdAbsoluteMoment_standardizedBernoulli] at h
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (cdfError_le_kolmogorovDistance _ _ _)) (sqrt_nonneg _)).trans h

lemma tally_cdf (hp : p ∈ Ioo (0:ℝ) 1) (hn : 0 < n) (r d : ℝ) :
    tally n (weights n p d) Nat.cast (n*p+r) =
      d*closedCDF (normalizedSumLaw (standardizedBernoulli p hp) n)
        (r/√(n*(p*(1-p)))) := by
  have hv := mul_pos (show (0:ℝ) < n by exact_mod_cast hn) (mul_pos hp.1 (sub_pos.mpr hp.2))
  rw [closedCDF,normalizedSumLaw_standardizedBernoulli p hp n hn,
    Mixture.real_finset_sum,Finset.mul_sum,tally]
  apply Finset.sum_congr rfl
  intro j _
  simp only [weights,measureReal_nnreal_smul_apply,Measure.dirac_real_apply,Set.indicator_apply,
    Pi.one_apply,mem_Iic,bernoulliSumAtom,div_le_div_iff_of_pos_right (sqrt_pos_of_pos hv),
    sub_le_iff_le_add',mul_ite,mul_one,mul_zero]

theorem binary_bound (hp : p ∈ Ioo (0:ℝ) 1) (hn : 0 < n) :
    BinaryBound (fun x => normalScale*gaussianCDF x) n p (normalScale*CQ n)
      (weights n p normalScale) := by
  intro r
  rw [tally_cdf hp hn]
  linarith only [mul_le_mul_of_nonneg_left (binary_error hp n (r/√(n*(p*(1-p)))))
    normalScale_pos.le]

end Zolotarev.Bridge
