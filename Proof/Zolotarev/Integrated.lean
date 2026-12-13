module

public import Proof.Zolotarev.ComplexChord

@[expose] public section

/-!
Curvature rules for integrated generators. All inequalities are applied
before integration, including the convexity of the modulus term.
-/

noncomputable section
namespace Zolotarev.Grid

open MeasureTheory Set

variable {l r M N : ℝ} {F G : ℝ → ℝ}

lemma Curvature.add (hf : Curvature l r M F) (hg : Curvature l r N G) :
    Curvature l r (M+N) (fun x => F x + G x) := by
  refine ⟨convex_Icc l r,?_⟩
  intro u hu v hv a b ha hb hab
  have h₁ := hf.2 hu hv ha hb hab
  have h₂ := hg.2 hu hv ha hb hab
  simp only [smul_eq_mul] at h₁ h₂ ⊢
  linear_combination h₁ + h₂

lemma Curvature.scale (hf : Curvature l r M F) {c : ℝ} (hc : 0 ≤ c) :
    Curvature l r (c*M) (fun x => c * F x) := by
  refine ⟨convex_Icc l r,?_⟩
  intro u hu v hv a b ha hb hab
  have hh := hf.2 hu hv ha hb hab
  simp only [smul_eq_mul] at hh ⊢
  linear_combination c * hh

lemma Curvature.affine_add (hf : Curvature l r M F) (a b : ℝ) :
    Curvature l r M (fun x => a*x + b + F x) := by
  refine ⟨convex_Icc l r,?_⟩
  intro u hu v hv c d hc hd hcd
  have hh := hf.2 hu hv hc hd hcd
  simp only [smul_eq_mul] at hh ⊢
  linear_combination hh - b * hcd

lemma Curvature.enlarge (hf : Curvature l r M F) (h : M ≤ N) :
    Curvature l r N F := by
  refine ⟨convex_Icc l r,?_⟩
  intro u hu v hv a b ha hb hab
  have hh := hf.2 hu hv ha hb hab
  have he : a*u^2+b*v^2 - (a*u+b*v)^2 = a*b*(u-v)^2 := by
    linear_combination -(a*u^2+b*v^2) * hab
  have hn : 0 ≤ a*u^2+b*v^2 - (a*u+b*v)^2 := he ▸ (by positivity)
  have he' := mul_nonneg (sub_nonneg.mpr h) hn
  simp only [smul_eq_mul] at hh ⊢
  linear_combination hh + he'/2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem curvature_integral {f : Ω → ℝ → ℝ} {m : Ω → ℝ}
    (hi : ∀ x ∈ Icc l r, Integrable (fun ω => f ω x) μ)
    (hm : Integrable m μ)
    (hc : ∀ᵐ ω ∂μ, Curvature l r (m ω) (f ω)) :
    Curvature l r (∫ ω, m ω ∂μ) (fun x => ∫ ω, f ω x ∂μ) := by
  let g (x : ℝ) (ω : Ω) := f ω x + m ω * (x^2/2)
  have hg (x : ℝ) (hx : x ∈ Icc l r) : Integrable (g x) μ :=
    (hi x hx).add (hm.mul_const _)
  have he (x : ℝ) (hx : x ∈ Icc l r) :
      (∫ ω, f ω x ∂μ) + (∫ ω, m ω ∂μ) / 2 * x^2 = ∫ ω, g x ω ∂μ := by
    unfold g
    rw [integral_add (hi x hx) (hm.mul_const _), integral_mul_const]
    ring
  refine ⟨convex_Icc l r, ?_⟩
  intro u hu v hv a b ha hb hab
  have hx := (convex_Icc l r) hu hv ha hb hab
  have hx' : a*u+b*v ∈ Icc l r := hx
  simp only [he _ hu,he _ hv,he _ hx',smul_eq_mul]
  have hh : (∫ ω, g (a*u+b*v) ω ∂μ) ≤ ∫ ω, a*g u ω + b*g v ω ∂μ := by
    apply integral_mono_ae (hg _ hx') (((hg u hu).const_mul a).add ((hg v hv).const_mul b))
    filter_upwards [hc] with ω hω
    have hh := hω.2 hu hv ha hb hab
    simp only [smul_eq_mul] at hh
    dsimp [g]
    linear_combination hh
  rw [integral_add ((hg u hu).const_mul a) ((hg v hv).const_mul b),
    integral_const_mul, integral_const_mul] at hh
  exact hh

/-- Integrated constant used for the generator's third coordinate. -/
theorem weighted_integral {K : Ω → ℂ} {V : Ω → ℝ} {U G H : Ω → ℝ → ℂ}
    {a : ℝ} (ha : 0 < l+a)
    (hV : ∀ ω, 0 ≤ V ω)
    (hu : ∀ ω x, x ∈ Icc l r → ‖U ω x‖ ≤ 1)
    (h₁ : ∀ ω x, x ∈ Icc l r →
      HasDerivAt (fun y => ((y+a : ℝ) : ℂ) * U ω y) (G ω x) x)
    (h₂ : ∀ ω x, x ∈ Icc l r → HasDerivAt (G ω) (H ω x) x)
    (hb : ∀ ω x, x ∈ Icc l r → ‖H ω x‖ ≤ (l+a)*M)
    (hi : ∀ x ∈ Icc l r, Integrable (fun ω => quadratic (K ω) (V ω) (U ω x)) μ)
    (hk : Integrable (fun ω => ‖K ω‖) μ)
    (hv : Integrable V μ) :
    Curvature l r ((l+a) * (M * ((∫ ω, ‖K ω‖ ∂μ) + 2*(∫ ω, V ω ∂μ))))
      (fun x => (x+a) * ∫ ω, quadratic (K ω) (V ω) (U ω x) ∂μ) := by
  have hm : Integrable (fun ω => ‖K ω‖ + 2*V ω) μ := hk.add (hv.const_mul _)
  have hc := curvature_integral (l := l) (r := r)
    (f := fun ω x => (x+a) * quadratic (K ω) (V ω) (U ω x))
    (m := fun ω => (l+a)*(M*(‖K ω‖+2*V ω)))
    (fun x hx => (hi x hx).const_mul _)
    ((hm.const_mul _).const_mul _)
    (Filter.Eventually.of_forall fun ω => weighted_quadratic_curvature ha
      (hV ω) (hu ω) (h₁ ω) (h₂ ω) (hb ω))
  simpa only [integral_const_mul,integral_add hk (hv.const_mul _)] using hc

end Zolotarev.Grid
