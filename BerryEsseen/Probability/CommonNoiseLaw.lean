module

public import BerryEsseen.Probability.CommonNoise
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Laws of the common paired-noise construction

The underlying probability space is the finite product of the same pair law
`ν₀.prod ν₁`. Choosing the shifted second coordinate at the first `k` places
and the first coordinate elsewhere gives the canonical count law. The result
is an equality of measures, so it preserves atoms and every measurable event.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace BerryEsseen.Mixture

/-- A concrete common probability space carrying the two noise arrays. -/
def pairedNoiseLaw (ν₀ ν₁ : Measure ℝ) (n : ℕ) : Measure (Fin n → ℝ × ℝ) :=
  Measure.pi (fun _ : Fin n => ν₀.prod ν₁)

/-- The label-one summand law includes the deterministic unit label. -/
def shiftOneLaw (ν₁ : Measure ℝ) : Measure ℝ := ν₁.map (fun x => 1 + x)

instance pairedNoiseLaw_isProbability (ν₀ ν₁ : Measure ℝ)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁] (n : ℕ) :
    IsProbabilityMeasure (pairedNoiseLaw ν₀ ν₁ n) := by
  unfold pairedNoiseLaw
  infer_instance

instance shiftOneLaw_isProbability (ν₁ : Measure ℝ) [IsProbabilityMeasure ν₁] :
    IsProbabilityMeasure (shiftOneLaw ν₁) := by
  unfold shiftOneLaw
  infer_instance

/-- Every first-coordinate projection has the original label-zero law. Its
measure-preserving form also transports support and integrability facts. -/
theorem pairedNoiseLaw_fst_preserving (ν₀ ν₁ : Measure ℝ)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁] (n : ℕ) (i : Fin n) :
    MeasurePreserving (fun ω : Fin n → ℝ × ℝ => (ω i).1)
      (pairedNoiseLaw ν₀ ν₁ n) ν₀ :=
  measurePreserving_fst.comp (measurePreserving_eval (fun _ : Fin n => ν₀.prod ν₁) i)

/-- Every second-coordinate projection has the original label-one noise law. -/
theorem pairedNoiseLaw_snd_preserving (ν₀ ν₁ : Measure ℝ)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁] (n : ℕ) (i : Fin n) :
    MeasurePreserving (fun ω : Fin n → ℝ × ℝ => (ω i).2)
      (pairedNoiseLaw ν₀ ν₁ n) ν₁ :=
  measurePreserving_snd.comp (measurePreserving_eval (fun _ : Fin n => ν₀.prod ν₁) i)

/-- The coordinate pairs are genuinely mutually independent under the
constructed product law. -/
theorem pairedNoiseLaw_independent (ν₀ ν₁ : Measure ℝ)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁] (n : ℕ) :
    iIndepFun (fun (i : Fin n) (ω : Fin n → ℝ × ℝ) => ω i)
      (pairedNoiseLaw ν₀ ν₁ n) :=
  iIndepFun_pi (fun _ => aemeasurable_id)

theorem integrable_pairedNoiseLaw_fst (ν₀ ν₁ : Measure ℝ)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁] (n : ℕ) (i : Fin n)
    (hInt : Integrable (fun x : ℝ => x) ν₀) :
    Integrable (fun ω : Fin n → ℝ × ℝ => (ω i).1) (pairedNoiseLaw ν₀ ν₁ n) :=
  (pairedNoiseLaw_fst_preserving ν₀ ν₁ n i).integrable_comp_of_integrable hInt

theorem integrable_pairedNoiseLaw_snd (ν₀ ν₁ : Measure ℝ)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁] (n : ℕ) (i : Fin n)
    (hInt : Integrable (fun x : ℝ => x) ν₁) :
    Integrable (fun ω : Fin n → ℝ × ℝ => (ω i).2) (pairedNoiseLaw ν₀ ν₁ n) :=
  (pairedNoiseLaw_snd_preserving ν₀ ν₁ n i).integrable_comp_of_integrable hInt

/-- Any almost-sure label-zero property holds for its concrete coordinate. -/
theorem ae_pairedNoiseLaw_fst (ν₀ ν₁ : Measure ℝ)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁] (n : ℕ) (i : Fin n)
    {P : ℝ → Prop} (hP : ∀ᵐ x ∂ν₀, P x) :
    ∀ᵐ ω ∂pairedNoiseLaw ν₀ ν₁ n, P (ω i).1 :=
  (pairedNoiseLaw_fst_preserving ν₀ ν₁ n i).quasiMeasurePreserving.ae hP

/-- Any almost-sure label-one property holds for its concrete coordinate. -/
theorem ae_pairedNoiseLaw_snd (ν₀ ν₁ : Measure ℝ)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁] (n : ℕ) (i : Fin n)
    {P : ℝ → Prop} (hP : ∀ᵐ x ∂ν₁, P x) :
    ∀ᵐ ω ∂pairedNoiseLaw ν₀ ν₁ n, P (ω i).2 :=
  (pairedNoiseLaw_snd_preserving ν₀ ν₁ n i).quasiMeasurePreserving.ae hP

private theorem sum_initial_ones (n k : ℕ) (hk : k ≤ n) :
    (∑ i : Fin n, if i.val < k then (1 : ℝ) else 0) = k := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < k then (1 : ℝ) else 0) n,
    ← Finset.sum_filter]
  have he : (Finset.range n).filter (fun i => i < k) = Finset.range k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [he]
  simp

/-- The deterministic count is exactly the sum of its unit labels. This
includes `n=0`, `k=0`, and `k=n`. -/
theorem commonCountPosition_eq_sum_shifted (n k : ℕ) (hk : k ≤ n)
    (ω : Fin n → ℝ × ℝ) :
    commonCountPosition n k (fun i => (ω i).1) (fun i => (ω i).2) =
      ∑ i : Fin n, if i.val < k then 1 + (ω i).2 else (ω i).1 := by
  have he (i : Fin n) : (if i.val < k then 1 + (ω i).2 else (ω i).1) =
      (if i.val < k then (1 : ℝ) else 0) +
        (if i.val < k then (ω i).2 else (ω i).1) := by
    split <;> simp
  simp_rw [he]
  rw [Finset.sum_add_distrib, sum_initial_ones n k hk]
  rfl

private theorem shifted_coordinate_law (ν₀ ν₁ : Measure ℝ)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (n k : ℕ) (i : Fin n) :
    (ν₀.prod ν₁).map (fun x : ℝ × ℝ => if i.val < k then 1 + x.2 else x.1) =
      if i.val < k then shiftOneLaw ν₁ else ν₀ := by
  by_cases hi : i.val < k
  · simp only [ite_eq_left hi, shiftOneLaw]
    have hm : Measurable (fun x : ℝ => 1 + x) := measurable_const.add measurable_id
    rw [show (fun x : ℝ × ℝ => 1 + x.2) = (fun x : ℝ => 1 + x) ∘ Prod.snd from rfl,
      ← Measure.map_map hm measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  · simp only [ite_eq_right hi, Measure.map_fst_prod, measure_univ, one_smul]

/-- The count position on one common paired-noise space has exactly the
canonical product-sum law with `k` shifted label-one coordinates. No equality
of laws is supplied as a hypothesis. -/
theorem commonCountPosition_law (ν₀ ν₁ : Measure ℝ)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (n k : ℕ) (hk : k ≤ n) :
    (pairedNoiseLaw ν₀ ν₁ n).map
        (fun ω => commonCountPosition n k (fun i => (ω i).1) (fun i => (ω i).2)) =
      (Measure.pi (fun i : Fin n => if i.val < k then shiftOneLaw ν₁ else ν₀)).map
        (fun x => ∑ i : Fin n, x i) := by
  let g (i : Fin n) (x : ℝ × ℝ) : ℝ := if i.val < k then 1 + x.2 else x.1
  have hg : ∀ i, Measurable (g i) := by
    intro i
    dsimp [g]
    split <;> fun_prop
  have hG : Measurable (fun ω : Fin n → ℝ × ℝ => fun i => g i (ω i)) := by
    exact Measurable.of_eval (fun i => (hg i).comp (measurable_pi_apply i))
  have hsum : Measurable (fun x : Fin n → ℝ => ∑ i, x i) :=
    Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
  have hmap : (pairedNoiseLaw ν₀ ν₁ n).map (fun ω i => g i (ω i)) =
      Measure.pi (fun i : Fin n => if i.val < k then shiftOneLaw ν₁ else ν₀) := by
    rw [pairedNoiseLaw, Measure.pi_map_pi (fun i => (hg i).aemeasurable)]
    congr 1
    funext i
    exact shifted_coordinate_law ν₀ ν₁ n k i
  have he : (fun ω : Fin n → ℝ × ℝ => commonCountPosition n k (fun i => (ω i).1) (fun i => (ω i).2)) =
      (fun x : Fin n → ℝ => ∑ i, x i) ∘ (fun ω i => g i (ω i)) := by
    funext ω
    exact commonCountPosition_eq_sum_shifted n k hk ω
  rw [he, ← Measure.map_map hsum hG, hmap]

end BerryEsseen.Mixture
