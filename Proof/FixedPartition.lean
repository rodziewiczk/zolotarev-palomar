module

public import Proof.Zolotarev.FixedChoice
public import Proof.Zolotarev.FixedMass
public import BerryEsseen.Probability.PartitionThirdMoments

@[expose] public section

/-! Conditional means at the fixed threshold, with a strictly positive gap. -/

noncomputable section
namespace Zolotarev.SplitAt

open MeasureTheory Set Real BerryEsseen BerryEsseen.Mixture Match Cut

def ray (z : ℝ) : Set ℝ := Ioi (-z)

lemma measurable_ray (z : ℝ) : MeasurableSet (ray z) := measurableSet_Ioi

def prob (z : ℝ) (P : ProbabilityMeasure ℝ) : ℝ := P (ray z)
def center (P : ProbabilityMeasure ℝ) (s : Set ℝ) :=
  ∫ x, x ∂(partitionComponent P s : Measure ℝ)
def gap (z : ℝ) (P : ProbabilityMeasure ℝ) := center P (ray z) - center P (ray z)ᶜ
def noise (z : ℝ) (P : ProbabilityMeasure ℝ) (s : Set ℝ) :=
  partitionNoise P s (center P s) (gap z P)
def left (z : ℝ) (P : ProbabilityMeasure ℝ) := noise z P (ray z)ᶜ
def right (z : ℝ) (P : ProbabilityMeasure ℝ) := noise z P (ray z)
def width (z : ℝ) (P : ProbabilityMeasure ℝ) := (gap z P)⁻¹^2

instance noise_prob (z : ℝ) (P : ProbabilityMeasure ℝ) (s : Set ℝ) :
    IsProbabilityMeasure (noise z P s) := by unfold noise; infer_instance

instance left_prob (z : ℝ) (P : ProbabilityMeasure ℝ) : IsProbabilityMeasure (left z P) := noise_prob _ _ _
instance right_prob (z : ℝ) (P : ProbabilityMeasure ℝ) : IsProbabilityMeasure (right z P) := noise_prob _ _ _

structure Valid (z : ℝ) (P : ProbabilityMeasure ℝ) : Prop where
  law : StandardizedLaw P
  level : 0 < z
  mass : prob z P ∈ Ioo (0:ℝ) 1

variable {z : ℝ} {P : ProbabilityMeasure ℝ} {s : Set ℝ}

lemma compl (z : ℝ) (P : ProbabilityMeasure ℝ) : (P (ray z)ᶜ : ℝ) = 1-prob z P := by
  have he := partition_masses_add P (ray z) (measurable_ray z)
  have hf := congrArg (fun x : NNReal => (x:ℝ)) he
  push_cast at hf
  unfold prob
  linarith

lemma inside (hs : MeasurableSet s) (hm : P s ≠ 0) :
    ∀ᵐ x ∂(partitionComponent P s : Measure ℝ), x ∈ s := by
  rw [partitionComponent_eq_inv_mass_smul P s hm]
  exact Measure.ae_smul_measure (ae_restrict_mem hs) _

namespace Valid

variable (h : Valid z P)
include h

lemma pos : 0 < prob z P := h.mass.1

lemma neg : 0 < 1-prob z P := sub_pos.mpr h.mass.2

lemma right_ne : P (ray z) ≠ 0 := by
  intro he
  have hf := h.pos
  simp [prob,he] at hf

lemma left_ne : P (ray z)ᶜ ≠ 0 := by
  intro he
  have hf := h.neg
  rw [← compl z P,he] at hf
  simp at hf

lemma mean : (1-prob z P)*center P (ray z)ᶜ + prob z P * center P (ray z) = 0 := by
  have he := integral_marginal_partition P (ray z) (measurable_ray z) h.law.integrable_id
  rw [compl,h.law.mean_zero] at he
  exact he

lemma low_center : center P (ray z)ᶜ = -prob z P*gap z P := by
  unfold gap
  linarith only [h.mean]

lemma high_center : center P (ray z) = (1-prob z P)*gap z P := by
  unfold gap
  linarith only [h.mean]

lemma gap_pos : 0 < gap z P := by
  have hi := integrable_partitionComponent P _ h.left_ne h.law.integrable_id
  have he := integral_mono_ae hi (integrable_const (-z))
    ((inside (measurable_ray z).compl h.left_ne).mono fun _ hx => le_of_not_gt hx)
  rw [integral_const,probReal_univ,one_smul] at he
  change center P (ray z)ᶜ ≤ _ at he
  rw [h.low_center] at he
  exact pos_of_mul_pos_right (show 0 < prob z P * gap z P by linarith [h.level]) h.pos.le

lemma root : √(width z P) = (gap z P)⁻¹ :=
  sqrt_sq (inv_pos.mpr h.gap_pos).le

lemma noise_law (hm : P s ≠ 0) : Noise (noise z P s) :=
  ⟨integral_partitionNoise_centered P _ hm h.law.integrable_id _,
   partitionNoise_integrable_abs_cube P _ hm h.law.integrable_id h.law.integrable_sq
    h.law.integrable_abs_cube _ _⟩

end Valid
end Zolotarev.SplitAt


namespace Zolotarev.Quarter

open MeasureTheory Set Real BerryEsseen Match Cut SplitAt

structure Input (P : ProbabilityMeasure ℝ) : Prop where
  law : StandardizedLaw P
  near : Near P
  bound : 7*excess P ≤ 0.11

namespace Input
variable {P : ProbabilityMeasure ℝ} (h : Input P)
include h

lemma bounds : prob (1/4) P ∈ Icc (0.408:ℝ) 0.51 := by
  have he := h.near.mass h.bound
  simpa only [prob,ray,upperSet,ProbabilityMeasure.coeFn_def,Measure.real,ENNReal.coe_toNNReal_eq_toReal] using he

lemma valid : Valid (1/4) P :=
  ⟨h.law,by norm_num,by linarith [h.bounds.1],by linarith [h.bounds.2]⟩

end Input
end Zolotarev.Quarter
