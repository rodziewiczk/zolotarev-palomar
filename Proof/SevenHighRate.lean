module

public import Proof.SevenJ

@[expose] public section

/-!
Derivatives of the reflected high-frequency allowance. The margin
below 3.8 ensures smoothness even at the smallest scale 2.
-/

noncomputable section
namespace Zolotarev.Seven.Comparison

open MeasureTheory Match Phase Frequency Set Real BerryEsseen

variable (k : ℕ)
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {D H t lam s : ℝ}

open Filter
open scoped Topology

def aRate (D s : ℝ) :=
  ‖prawitzKernelK2 (1-s)‖ * ((sampleSize k)*aProfile s / D^3) * (√(1 - aProfile s / D^2))^(k+1)

def rateA (D : ℝ) := ∫ s in half, aRate k D s

lemma profile_lt (hs : s ∈ half) : aProfile s < 3.8 := by
  unfold aProfile
  split
  next h =>
    have hp : π*s ≤ 1.14 := by nlinarith [pi_lt_d2,hs.1]
    have hn : 0 ≤ π*s := mul_nonneg pi_pos.le hs.1.le
    have hc : 0.35 ≤ cos (π*s) := by
      nlinarith [show 1-(π*s)^2/2 ≤ cos (π*s) from Real.one_sub_sq_div_two_le_cos]
    rw [mul_assoc,Real.cos_two_mul]
    nlinarith
  next _ =>
    let y := 2*π*(1-s)
    have hy : 0 < y := mul_pos (by positivity) (by linarith [hs.2])
    change y^2*(1-y/5) < 3.8
    nlinarith only [mul_nonneg (sq_nonneg (y-10/3)) (show 0 ≤ y+5/3 by linarith)]

lemma aRate_deriv (hs : s ∈ half) (hd : 1.95 < D) :
    HasDerivAt (fun z => aDensity k z s) (aRate k D s) D := by
  have hp : 0 < D := by linarith
  have hu : 0 < 1 - aProfile s / D^2 := by
    rw [sub_pos,div_lt_iff₀ (by positivity)]
    nlinarith [profile_lt hs]
  have he : HasDerivAt (fun z : ℝ => 1 - aProfile s / z^2) (2*aProfile s/D^3) D := by
    convert ((hasDerivAt_const D (aProfile s)).div
      ((hasDerivAt_id' D).pow 2) (show D^2 ≠ 0 by positivity)).const_sub 1 using 1
    dsimp
    field_simp
    ring
  have hh := ((he.sqrt hu.ne').pow (sampleSize k)).const_mul ‖prawitzKernelK2 (1-s)‖
  convert hh using 1
  · rfl
  unfold aRate
  have hv := Real.sqrt_pos.mpr hu
  rw [show sampleSize k - 1 = (k+1)+1 by unfold sampleSize; omega]
  generalize √(1 - aProfile s / D^2) = u at hv ⊢
  rw [pow_succ u (k+1)]
  field_simp

lemma aRate_bound : ∃ B : ℝ, ∀ s ∈ half, ∀ D ∈ Ioi (1.95:ℝ), ‖aRate k D s‖ ≤ B := by
  obtain ⟨C,hC,h⟩ := k_bound
  refine ⟨2*C*((sampleSize k:ℝ)*4),fun s hs D hd => ?_⟩
  have hh := h (1-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have hk : ‖prawitzKernelK2 (1-s)‖ ≤ 2*C := by
    linarith [mul_le_mul_of_nonneg_right hs.2.le (norm_nonneg (prawitzKernelK2 (1-s)))]
  have hu : √(1 - aProfile s / D^2) ≤ 1 :=
    sqrt_le_iff.mpr ⟨by norm_num,by linarith [div_nonneg (a_nonneg hs) (sq_nonneg D)]⟩
  change 1.95 < D at hd
  have hp : 0 < D := by linarith
  have hs₀ := a_nonneg hs
  have hc : (sampleSize k)*aProfile s / D^3 ≤ ((sampleSize k:ℝ)*4) := by
    apply (div_le_self (by positivity) (one_le_pow₀ (by linarith : 1 ≤ D))).trans
    exact mul_le_mul_of_nonneg_left (by linarith [profile_lt hs]) (by positivity)
  rw [aRate,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (sqrt_nonneg _) hu)).trans
    (mul_le_mul hk hc (by positivity) (by positivity))

lemma rateA_deriv (hd : 1.95 < D) :
    IntegrableOn (aRate k D) half ∧ HasDerivAt (A k) (rateA k D) D := by
  obtain ⟨B,hb⟩ := aRate_bound k
  have hc : ∀ᵐ s ∂volume.restrict half, s ∈ half :=
    ae_restrict_mem (show MeasurableSet half from measurableSet_Ioo)
  have hi : IntegrableOn (fun _ : ℝ => B) half := by
    unfold half
    exact integrableOn_const (by simp)
  have hj : Measurable (aRate k D) := by
    have ha : Measurable aProfile :=
      Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) (by fun_prop)
    have hk := measurable_prawitzKernelK2
    unfold aRate
    fun_prop
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := aDensity k) (F' := aRate k) (bound := fun _ => B) (Ioi_mem_nhds hd)
    (Eventually.of_forall fun z => (a_int k z).aestronglyMeasurable) (a_int k D)
    hj.aestronglyMeasurable (hc.mono fun s hs => hb s hs) hi
    (hc.mono fun _ hs _ hz => aRate_deriv k hs hz)

end Zolotarev.Seven.Comparison
