module

public import Proof.Zolotarev.Rectangles
public import Mathlib.Probability.Independence.CharacteristicFunction

@[expose] public section

/-!
Weighted interpolation at the generator coordinate. A supporting affine
function of the complex value replaces the quadratic term at each point.
This avoids any differentiability requirement on the complex modulus.
-/

noncomputable section
namespace Zolotarev.Grid

open Set
open scoped ComplexConjugate

variable {l r M : ℝ}

lemma curvature_of_support {f : ℝ → ℝ}
    (hs : ∀ x ∈ Icc l r, ∃ g : ℝ → ℝ, Curvature l r M g ∧
      f x = g x ∧ ∀ y ∈ Icc l r, g y ≤ f y) :
    Curvature l r M f := by
  refine ⟨convex_Icc l r, ?_⟩
  intro u hu v hv a b ha hb hab
  obtain ⟨g,hg,he,hg'⟩ := hs _ ((convex_Icc l r) hu hv ha hb hab)
  have hc := hg.2 hu hv ha hb hab
  simp only [he]
  exact hc.trans (add_le_add (smul_le_smul_of_nonneg_left (add_le_add_left (hg' u hu) _) ha)
    (smul_le_smul_of_nonneg_left (add_le_add_left (hg' v hv) _) hb))

lemma curvature_project {F G H : ℝ → ℂ}
    (h₁ : ∀ x ∈ Icc l r, HasDerivAt F (G x) x)
    (h₂ : ∀ x ∈ Icc l r, HasDerivAt G (H x) x)
    (P : ℂ) (hb : ∀ x ∈ Icc l r, ‖H x‖ * ‖P‖ ≤ M) (a c : ℝ) :
    Curvature l r M (fun x => (F x * P).re - (x+a)*c) := by
  apply curvature_of_deriv (g := fun x => (G x * P).re - c)
    (h := fun x => (H x * P).re)
  · intro x hx
    have d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((h₁ x hx).mul_const P)
    simpa [Function.comp_def] using! d.sub (((hasDerivAt_id' x).add_const a).mul_const c)
  · intro x hx
    have d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((h₂ x hx).mul_const P)
    exact d.sub_const _
  · intro x hx
    apply (abs_le.mp _).1
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul]
    exact hb x hx

lemma curvature_modulus {F G H : ℝ → ℂ}
    (h₁ : ∀ x ∈ Icc l r, HasDerivAt F (G x) x)
    (h₂ : ∀ x ∈ Icc l r, HasDerivAt G (H x) x)
    (hb : ∀ x ∈ Icc l r, ‖H x‖ ≤ M) :
    Curvature l r M (fun x => ‖F x‖) := by
  apply curvature_of_support
  intro x _
  let P := conj (F x) / (‖F x‖ : ℂ)
  have hp : ‖P‖ ≤ 1 := by
    simp only [P,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_norm]
    exact div_self_le_one _
  have hk (y : ℝ) : ‖F y‖ * ‖P‖ ≤ ‖F y‖ := mul_le_of_le_one_right (norm_nonneg _) hp
  refine ⟨_,curvature_project h₁ h₂ P (fun y hy =>
    (mul_le_of_le_one_right (norm_nonneg _) hp).trans (hb y hy)) 0 0, ?_, ?_⟩
  · have he : F x * P = (‖F x‖ : ℂ) := by
      unfold P
      rw [← mul_div_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
      by_cases hz : F x = 0
      · simp [hz]
      · rw [sq,mul_div_cancel_right₀ _ (by exact_mod_cast (norm_pos_iff.mpr hz).ne')]
    simp [he]
  · intro y _
    simp only [mul_zero,sub_zero]
    apply (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ?_)
    rw [norm_mul]
    exact hk y

def quadratic (K : ℂ) (V : ℝ) (u : ℂ) : ℝ := (u*K).re + V * ‖u‖^2

lemma tangent_identity (K u v : ℂ) (V : ℝ) :
    quadratic K V v - ((v * (K + (2:ℂ) * V * conj u)).re - V*‖u‖^2) =
      V * ‖v-u‖^2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_sub, quadratic, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re,Complex.add_re,Complex.mul_im,Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im,show (2:ℂ).re = 2 by norm_num,
    show (2:ℂ).im = 0 by norm_num]
  ring

/-- Only the numerator (x+a)U(x) needs derivative bounds. -/
theorem weighted_quadratic_curvature {a V : ℝ} {K : ℂ} {U G H : ℝ → ℂ}
    (ha : 0 < l+a) (hV : 0 ≤ V) (hu : ∀ x ∈ Icc l r, ‖U x‖ ≤ 1)
    (h₁ : ∀ x ∈ Icc l r, HasDerivAt (fun y => ((y+a : ℝ) : ℂ) * U y) (G x) x)
    (h₂ : ∀ x ∈ Icc l r, HasDerivAt G (H x) x)
    (hb : ∀ x ∈ Icc l r, ‖H x‖ ≤ (l+a)*M) :
    Curvature l r ((l+a) * (M * (‖K‖ + 2*V)))
      (fun x => (x+a)*quadratic K V (U x)) := by
  apply curvature_of_support
  intro x hx
  let P := K + (2:ℂ) * V * conj (U x)
  have hp : ‖P‖ ≤ ‖K‖ + 2*V := by
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    simp only [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hV,Complex.norm_conj]
    exact mul_le_of_le_one_right (by positivity) (hu x hx)
  have hd (y : ℝ) (hy : y ∈ Icc l r) : ‖H y‖ * ‖P‖ ≤ (l+a) * (M * (‖K‖ + 2*V)) := by
    rw [← mul_assoc]
    exact mul_le_mul (hb y hy) hp (norm_nonneg _) ((norm_nonneg _).trans (hb y hy))
  have he (y : ℝ) :
      (y+a)*quadratic K V (U y) -
      ((((y+a : ℝ) : ℂ) * U y * P).re - (y+a)*(V*‖U x‖^2)) =
      (y+a) * (V * ‖U y - U x‖^2) := by
    rw [← tangent_identity K (U x) (U y) V, mul_assoc ((y+a : ℝ) : ℂ)]
    change _ - ((((y+a : ℝ) : ℂ) * (U y * P)).re - _) =
      (y+a) * (quadratic K V (U y) - ((U y * P).re - _))
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    ring
  refine ⟨_,curvature_project h₁ h₂ P hd a (V * ‖U x‖^2), ?_, ?_⟩
  · apply sub_eq_zero.mp
    simpa only [sub_self,norm_zero,show (0:ℝ)^2=0 by norm_num,mul_zero] using he x
  · intro y hy
    apply sub_nonneg.mp
    rw [he]
    exact mul_nonneg (by linarith [hy.1]) (by positivity)

end Zolotarev.Grid
