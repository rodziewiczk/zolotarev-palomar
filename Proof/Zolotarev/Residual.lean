module

public import Proof.Zolotarev.MixedMoment
public import Proof.Zolotarev.Energy

@[expose] public section

/-!
Second moment at the nearest deterministic reference and a bound
on the expected distance from a real-valued reference.
-/

noncomputable section
namespace Zolotarev.Cut

open MeasureTheory

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {U : Columns n Ω} {s₀ s₁ η : ℝ} {k : ℕ}

def errorTerm (U : Columns n Ω) (η t : ℝ) (ω : Ω) :=
  (L U η t ω:ℝ) - (t+1/2-η) + stopped U η t ω

def varianceAt (U : Columns n Ω) (μ : Measure Ω) (η t : ℝ) :=
  ∫ ω, stopped U η t ω ^ 2 ∂μ

lemma nearest {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) n) :
    ∃ k : ℕ, k ≤ n ∧ ((k:ℝ)-z)^2 ≤ 1/4 := by
  let k := ⌊z+1/2⌋₊
  have hu : (k:ℝ) ≤ z+1/2 := Nat.floor_le (by linarith [hz.1])
  have hl : z+1/2 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hh : k < n+1 := by exact_mod_cast (show (k:ℝ) < n+1 by linarith [hz.2])
  refine ⟨k,by omega,?_⟩
  nlinarith

lemma mean_abs_bound {f : Ω → ℝ} {M : ℝ} (hi : Integrable f μ)
    (hi₂ : Integrable (fun ω => f ω^2) μ) (hM : 0 < M) (hu : (∫ ω, f ω ^ 2 ∂μ) ≤ M) :
    (∫ ω, |f ω| ∂μ) ≤ Real.sqrt M :=
  Real.le_sqrt_of_sq_le (Phase.mean_abs_sq_le hi hi₂ hM hu)

namespace Hyp

variable (h : Hyp μ U s₀ s₁)
include h

lemma lp_L (η t : ℝ) : MemLp (fun ω => (L U η t ω:ℝ)) 2 μ :=
  MemLp.of_bound (h.int_L η t).aestronglyMeasurable (n:ℝ) (Filter.Eventually.of_forall
    fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast L_le U η t ω)

lemma lp_stopped (ho : ∀ᵐ ω ∂μ, Ordered U η ω) (t : ℝ) :
    MemLp (stopped U η t) 2 μ :=
  (memLp_two_iff_integrable_sq (h.int_stopped ho t).aestronglyMeasurable).mpr
    (h.int_stopped_sq ho t)

lemma lp_error (ho : ∀ᵐ ω ∂μ, Ordered U η ω) (t : ℝ) :
    MemLp (errorTerm U η t) 2 μ :=
  ((h.lp_L η t).sub (memLp_const (t+1/2-η))).add (h.lp_stopped ho t)

theorem error_at (ho : ∀ᵐ ω ∂μ, Ordered U η ω) (t : ℝ) (hk : k ≤ n) :
    (∫ ω, errorTerm U η t ω ^ 2 ∂μ) ≤
      ((k:ℝ) - (t+1/2-η))^2 + varianceAt U μ η t := by
  let z := t+1/2-η
  let f (ω : Ω) := ((L U η t ω:ℝ) - z)^2
  have hf : Integrable f μ := ((h.lp_L η t).sub (memLp_const z)).integrable_sq
  have hg := h.int_middle η t k
  have hm := h.int_mixed ho t
  have hw := h.int_stopped ho t
  have hw₂ := h.int_stopped_sq ho t
  have hu := integral_mono_ae (hf.add (hg.const_mul 2))
    (integrable_const (((k:ℝ)-z)^2)) (ho.mono fun ω hω => displacement_sq hω hk t)
  simp only [Pi.add_apply,integral_const,probReal_univ,one_smul] at hu
  rw [integral_add hf (hg.const_mul _),integral_const_mul,h.mixed_identity ho] at hu
  have he (ω : Ω) : errorTerm U η t ω ^ 2 =
      f ω + 2*mixed U η t ω - (2*z)*stopped U η t ω + stopped U η t ω ^ 2 := by
    unfold errorTerm mixed f z
    ring
  have hi : Integrable (fun ω => f ω + 2*mixed U η t ω) μ := hf.add (hm.const_mul _)
  have hj : Integrable (fun ω =>
      f ω + 2*mixed U η t ω - (2*z)*stopped U η t ω) μ := hi.sub (hw.const_mul _)
  simp_rw [he]
  rw [integral_add hj hw₂,integral_sub hi (hw.const_mul _),
    integral_add hf (hm.const_mul _),integral_const_mul,integral_const_mul,
    h.mean_stopped ho,mul_zero,sub_zero]
  exact add_le_add_left hu _

theorem error_square (ho : ∀ᵐ ω ∂μ, Ordered U η ω) {t : ℝ}
    (hz : t+1/2-η ∈ Set.Icc (0:ℝ) n) :
    (∫ ω, errorTerm U η t ω ^ 2 ∂μ) ≤ 1/4 + varianceAt U μ η t := by
  obtain ⟨k,hk,hk'⟩ := nearest hz
  exact (h.error_at ho t hk).trans (add_le_add_left hk' _)

lemma shifted_square (ho : ∀ᵐ ω ∂μ, Ordered U η ω) (t r : ℝ) :
    (∫ ω, (stopped U η t ω - r)^2 ∂μ) = varianceAt U μ η t + r^2 := by
  have he (w : ℝ) : (w-r)^2 = w^2 + (r^2-2*r*w) := by ring
  have hi := h.int_stopped ho t
  have hj : Integrable (fun ω => r^2-2*r*stopped U η t ω) μ :=
    (integrable_const _).sub (hi.const_mul _)
  simp_rw [he]
  rw [integral_add (h.int_stopped_sq ho t) hj,integral_sub (integrable_const _) (hi.const_mul _),
    integral_const_mul,h.mean_stopped ho,mul_zero,sub_zero,integral_const,probReal_univ,one_smul]
  rfl

theorem mean_distance (ho : ∀ᵐ ω ∂μ, Ordered U η ω) {t z V R : ℝ}
    (ht : t+1/2-η ∈ Set.Icc (0:ℝ) n) (hv : varianceAt U μ η t ≤ V)
    (hR : 0 < R) (hz : |t+1/2-η-z| ≤ R) :
    (∫ ω, |(L U η t ω:ℝ)-z| ∂μ) ≤ Real.sqrt (1/4+V) + Real.sqrt (V+R^2) := by
  have h₀ : 0 ≤ V := (integral_nonneg (fun _ => sq_nonneg _)).trans hv
  let d := t+1/2-η-z
  let g (ω : Ω) := stopped U η t ω - d
  have hi := h.lp_error ho t
  have hj : MemLp g 2 μ := (h.lp_stopped ho t).sub (memLp_const d)
  have hm := (hi.integrable (by norm_num)).abs
  have hn := (hj.integrable (by norm_num)).abs
  have hc : (∫ ω, |(L U η t ω:ℝ)-z| ∂μ) ≤
      ∫ ω, |errorTerm U η t ω| + |g ω| ∂μ := by
    apply integral_mono (((h.int_L η t).sub (integrable_const z)).abs) (hm.add hn)
    intro ω
    have he : (L U η t ω:ℝ)-z = errorTerm U η t ω - g ω := by unfold errorTerm g d; ring
    change |(L U η t ω:ℝ)-z| ≤ |errorTerm U η t ω| + |g ω|
    rw [he]
    exact abs_sub _ _
  rw [integral_add hm hn] at hc
  refine hc.trans (add_le_add
    (mean_abs_bound (hi.integrable (by norm_num)) hi.integrable_sq (by positivity)
      ((h.error_square ho ht).trans (add_le_add_right hv _)))
    (mean_abs_bound (hj.integrable (by norm_num)) hj.integrable_sq (by positivity) ?_))
  unfold g
  rw [h.shifted_square ho]
  exact add_le_add hv (sq_le_sq.mpr (by rw [abs_of_pos hR]; exact hz))

end Hyp
end Zolotarev.Cut
