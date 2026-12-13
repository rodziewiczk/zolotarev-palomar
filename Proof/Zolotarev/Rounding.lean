module

public import Proof.Zolotarev.Residual

@[expose] public section

/-!
Independent randomized rounding as a product with a discrete probability
measure. The mean is preserved, and so is the mean distance to every
integer-valued random variable independent of the rounding.
-/

noncomputable section
namespace Zolotarev.Cut

open MeasureTheory Set

def rounded (k : ℕ) (γ : ℝ) : Measure ℕ :=
  ENNReal.ofReal (1-γ) • Measure.dirac k + ENNReal.ofReal γ • Measure.dirac (k+1)

def mix (k : ℕ) (γ : ℝ) (f : ℕ → ℝ) := (1-γ)*f k + γ*f (k+1)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {γ : ℝ} {k : ℕ}

theorem prob_rounded (k : ℕ) (hγ : γ ∈ Icc (0:ℝ) 1) :
    IsProbabilityMeasure (rounded k γ) := by
  constructor
  simp [rounded,Measure.add_apply,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hγ.2) hγ.1]

lemma int_weighted (k : ℕ) (f : ℕ → ℝ) (w : ℝ) :
    Integrable f (ENNReal.ofReal w • Measure.dirac k) :=
  (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top

lemma int_rounded (k : ℕ) (γ : ℝ) (f : ℕ → ℝ) :
    Integrable f (rounded k γ) :=
  (int_weighted k f _).add_measure (int_weighted (k+1) f _)

theorem mean_rounded (k : ℕ) (hγ : γ ∈ Icc (0:ℝ) 1) (f : ℕ → ℝ) :
    (∫ j, f j ∂rounded k γ) = mix k γ f := by
  unfold rounded
  rw [integral_add_measure (int_weighted _ _ _) (int_weighted _ _ _)]
  simp [integral_smul_measure, ENNReal.toReal_ofReal hγ.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hγ.2),mix,smul_eq_mul]

lemma round_mean (k : ℕ) (hγ : γ ∈ Icc (0:ℝ) 1) :
    (∫ j, (j:ℝ) ∂rounded k γ) = k+γ := by
  rw [mean_rounded k hγ,mix]
  push_cast
  ring

lemma mix_abs (k l : ℕ) (hγ : γ ∈ Icc (0:ℝ) 1) :
    mix k γ (fun j => |(l:ℝ)-j|) = |(l:ℝ)-(k+γ)| := by
  unfold mix
  push_cast
  rcases le_or_gt l k with h|h
  · have hh : (l:ℝ) ≤ k := by exact_mod_cast h
    rw [abs_of_nonpos (sub_nonpos.mpr hh),abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith [hγ.1])]
    ring
  · have hh : (k:ℝ)+1 ≤ l := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith),abs_of_nonneg (sub_nonneg.mpr hh),
      abs_of_nonneg (by linarith [hγ.2])]
    ring

theorem rounded_product (k : ℕ) (hγ : γ ∈ Icc (0:ℝ) 1)
    {f : ℕ × Ω → ℝ} (hm : ∀ j, Measurable fun ω => f (j,ω))
    (hi : ∀ j, Integrable (fun ω => f (j,ω)) μ) :
    (∫ z, f z ∂(rounded k γ).prod μ) = mix k γ (fun j => ∫ ω, f (j,ω) ∂μ) := by
  let _ := prob_rounded k hγ
  have he : Integrable f ((rounded k γ).prod μ) := (integrable_prod_iff
    (measurable_from_prod_countable_right hm).aestronglyMeasurable).mpr
    ⟨Filter.Eventually.of_forall hi,int_rounded _ _ _⟩
  rw [integral_prod f he,mean_rounded k hγ]

theorem rounded_distance (k : ℕ) (hγ : γ ∈ Icc (0:ℝ) 1) {f : Ω → ℕ}
    (hm : Measurable (fun ω => (f ω:ℝ))) (hi : Integrable (fun ω => (f ω:ℝ)) μ) :
    (∫ z, |(f z.2:ℝ)-z.1| ∂(rounded k γ).prod μ) =
    ∫ ω, |(f ω:ℝ)-(k+γ)| ∂μ := by
  have hm' (j : ℕ) : Measurable (fun ω => |(f ω:ℝ)-j|) :=
    continuous_abs.measurable.comp (hm.sub measurable_const)
  have hh (j : ℕ) : Integrable (fun ω => |(f ω:ℝ)-j|) μ :=
    (hi.sub (integrable_const _)).abs
  rw [rounded_product k hγ (f := fun z => |(f z.2:ℝ)-z.1|) hm' hh,mix,
    ← integral_const_mul,← integral_const_mul,← integral_add ((hh k).const_mul _) ((hh (k+1)).const_mul _)]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun ω => mix_abs k (f ω) hγ))

end Zolotarev.Cut
