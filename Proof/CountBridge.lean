module

public import Proof.Zolotarev.CoupledCount
public import BerryEsseen.Probability.Basic
public import BerryEsseen.Probability.BinomialMixture
public import BerryEsseen.Probability.AffineSum

@[expose] public section

/-!
The actual iid CDF in the random-cut comparison. The binomial expansion
and the affine transport are imported from the public BerryEsseen proof.
-/

noncomputable section
namespace Zolotarev.Bridge

open MeasureTheory Set Real BerryEsseen BerryEsseen.Mixture Cut

def weights (n : ℕ) (p d : ℝ) (j : ℕ) :=
  d * (binomialWeight n (1-p).toNNReal p.toNNReal j : ℝ)

def mixture (μ ν : Measure ℝ) (p : ℝ) :=
  (1-p).toNNReal • μ + p.toNNReal • shiftOneLaw ν

def Rescaled (P : ProbabilityMeasure ℝ) (μ ν : Measure ℝ) (p w : ℝ) : Prop :=
  (P : Measure ℝ) = (mixture μ ν p).map (fun x => (x-p)/√w)

variable {P : ProbabilityMeasure ℝ} {μ ν : Measure ℝ}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {γ : Measure (ℝ × ℝ)}
  {s : Rates} {n : ℕ} {p y r u τ N V R E m S H w d : ℝ} {F : ℝ → ℝ}

instance mixture_finite (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p : ℝ) : IsFiniteMeasure (mixture μ ν p) := by
  unfold mixture
  infer_instance

lemma weights_nonneg (hd : 0 ≤ d) (n : ℕ) (p : ℝ) : ∀ j ≤ n, 0 ≤ weights n p d j :=
  fun _ _ => mul_nonneg hd (by positivity)

lemma closed_mix [IsProbabilityMeasure γ]
    (hl : MeasurePreserving Prod.fst γ μ) (hu : MeasurePreserving Prod.snd γ ν)
    (n : ℕ) (p d t : ℝ) :
    (∫ ω, switched (coord n) (weights n p d) t ω ∂sampleLaw n γ) =
      d*(Measure.pi (fun _ : Fin n => mixture μ ν p)).real {x | (∑ i, x i) ≤ t} := by
  rw [switched_integral,mixture,iid_closedProbability_commonNoise,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [weights,position_event hl hu,mul_assoc]
  rfl

lemma closed_rescaled (hP : Rescaled P μ ν p w) (hw : 0 < w) (hn : 0 < n) (r : ℝ) :
    closedCDF (normalizedSumLaw P n) (r/√(n*w)) =
      (Measure.pi (fun _ : Fin n => mixture μ ν p)).real {x | (∑ i, x i) ≤ n*p+r} := by
  rw [show r/√(n*w) = ((n*p+r-n*p)/√w)/√n by
        rw [Real.sqrt_mul (by positivity)]
        ring,
      closedCDF_normalizedSumLaw_raw P n hn, show (P : Measure ℝ) = _ from hP]
  exact (raw_sum_closedProbability_affine (mixture μ ν p) p (√w) (by positivity)
    n (n*p+r)).symm

theorem closed_strict (b : LocalBounds s n μ ν p y r u τ N V R E m S)
    (g : Groups μ ν p y (thirdAbsoluteMoment P))
    (hP : Rescaled P μ ν p (p*(1-p)+variance μ ν p)) (hd : 0 < d)
    (hf : Bell (fun x => d*gaussianCDF x))
    (hb : BinaryBound (fun x => d*gaussianCDF x) n p (d*H) (weights n p d))
    (hH : 99/100 ≤ d*H) :
    let x := r/√(n*(p*(1-p)+variance μ ν p))
    √n*(closedCDF (normalizedSumLaw P n) x - gaussianCDF x) < H*thirdAbsoluteMoment P := by
  obtain ⟨γ,h,hs⟩ := b.exists_strict g hf (weights_nonneg hd.le _ _) hb hH
  let := h.prob
  have hn : 0 < n := by have := b.size; omega
  have hw := add_pos (mul_pos b.prob_open.1 (sub_pos.mpr b.prob_open.2)) g.nonbinary
  rw [closed_mix h.left h.right,← closed_rescaled hP hw hn r] at hs
  dsimp only
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [hs]

end Zolotarev.Bridge
