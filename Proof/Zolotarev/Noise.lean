module

public import Proof.Zolotarev.RayCosts
public import Proof.Zolotarev.Rays

@[expose] public section

/-!
Scalar noise moments and the signed cubic expansion. Absolute
integrability of the third power is the only tail hypothesis.
-/

noncomputable section
namespace Zolotarev.Cut

open MeasureTheory Match

structure Noise (ν : Measure ℝ) : Prop where
  center : (∫ u, u ∂ν) = 0
  third : Integrable (fun u => |u|^3) ν

def cube (ν : Measure ℝ) := ∫ u, |u|^3 ∂ν
def above (ν : Measure ℝ) := ∫ u, up u ^ 3 ∂ν
def below (ν : Measure ℝ) := ∫ u, down u ^ 3 ∂ν
def displaced (ν : Measure ℝ) (p e : ℝ) := ∫ u, |p+e*u|^3 ∂ν

namespace Noise

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] (h : Noise ν)
include h

omit [IsProbabilityMeasure ν] in
lemma int_cube : Integrable (fun u => u^3) ν := by
  apply integrable_norm_iff (measurable_id.pow_const 3).aestronglyMeasurable |>.mp
  simpa only [Real.norm_eq_abs,abs_pow,id_eq] using h.third

omit [IsProbabilityMeasure ν] in
lemma int_above : Integrable (fun u => up u^3) ν := by
  apply h.third.mono' (by unfold up; fun_prop)
  exact Filter.Eventually.of_forall (fun u => by
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (up_nonneg u) _),← cube_split]
    exact le_add_of_nonneg_right (pow_nonneg (down_nonneg u) _))

omit [IsProbabilityMeasure ν] in
lemma int_below : Integrable (fun u => down u^3) ν := by
  apply h.third.mono' (by unfold down; fun_prop)
  exact Filter.Eventually.of_forall (fun u => by
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (down_nonneg u) _),← cube_split]
    exact le_add_of_nonneg_left (pow_nonneg (up_nonneg u) _))

omit [IsProbabilityMeasure ν] in
lemma cube_eq : cube ν = above ν + below ν := by
  unfold cube above below
  rw [← integral_add h.int_above h.int_below]
  simp_rw [cube_split]

lemma int_sq : Integrable (fun u => u^2) ν := by
  apply ((integrable_const 1).add h.third).mono' (measurable_id.pow_const 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun u => by
    rw [Real.norm_eq_abs,abs_pow]
    change |u|^2 ≤ 1+|u|^3
    rcases le_or_gt |u| 1 with hi|hi
    · nlinarith [abs_nonneg u,pow_nonneg (abs_nonneg u) 3]
    · nlinarith [mul_nonneg (sq_nonneg |u|) (sub_nonneg.mpr hi.le)])

lemma int_id : Integrable (fun u => u) ν :=
  ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr h.int_sq).integrable
    (by norm_num)

lemma int_displaced (p e : ℝ) : Integrable (fun u => |p+e*u|^3) ν := by
  have he (u : ℝ) : (p+e*u)^3 = p^3 + (3*p^2*e)*u + (3*p*e^2)*u^2 + e^3*u^3 := by ring
  have hi : Integrable (fun u => (p+e*u)^3) ν := by
    simp_rw [he]
    exact (((integrable_const _).add (h.int_id.const_mul _)).add
      (h.int_sq.const_mul _)).add (h.int_cube.const_mul _)
  simpa only [abs_pow] using hi.abs

lemma int_budget (s : Rates) (p : ℝ) :
    Integrable (fun u => s.budget p u) ν ∧ Integrable (fun u => s.budget p (-u)) ν := by
  have h₀ (u : ℝ) : s.budget p u = (s.A*(3*p-s.B))*u^2+s.A*u^3 := by
    unfold Rates.budget; ring
  have h₁ (u : ℝ) : s.budget p (-u) = (s.A*(3*p-s.B))*u^2-s.A*u^3 := by
    unfold Rates.budget; ring
  simp_rw [h₁,h₀]
  exact ⟨(h.int_sq.const_mul _).add (h.int_cube.const_mul _),
    (h.int_sq.const_mul _).sub (h.int_cube.const_mul _)⟩

lemma int_cost₀ (s : Rates) : Integrable s.cost₀ ν :=
  (h.third.const_mul _).add (h.int_sq.const_mul _)

lemma int_cost₁ (s : Rates) : Integrable s.cost₁ ν :=
  ((h.int_above.const_mul _).add (h.int_below.const_mul _)).add (h.int_sq.const_mul _)

lemma mean_cost₀ (s : Rates) : (∫ u, s.cost₀ u ∂ν) = s.X₀*cube ν+s.d₀*second ν := by
  unfold Rates.cost₀
  rw [integral_add (h.third.const_mul _) (h.int_sq.const_mul _),
    integral_const_mul,integral_const_mul]
  rfl

lemma mean_cost₁ (s : Rates) :
    (∫ u, s.cost₁ u ∂ν) = s.Z₁*above ν+s.X₁*below ν+s.d₁*second ν := by
  have hi : Integrable (fun u => s.Z₁*up u^3+s.X₁*down u^3) ν :=
    (h.int_above.const_mul _).add (h.int_below.const_mul _)
  change (∫ u, s.Z₁*up u^3+s.X₁*down u^3+s.d₁*u^2 ∂ν) = _
  rw [integral_add hi (h.int_sq.const_mul _),
    integral_add (h.int_above.const_mul _) (h.int_below.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul]
  rfl

end Noise
end Zolotarev.Cut
