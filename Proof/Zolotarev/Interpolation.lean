module

public import Proof.Zolotarev.Hermite
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
Scalar interpolation with an explicit one-sided curvature bound.
The formulation permits degenerate closed intervals. Applying it to
an affine denominator times a function also handles a weighted chord.
-/

noncomputable section
namespace Zolotarev.Grid

open Set

def Curvature (l r M : ℝ) (f : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Icc l r) (fun x => f x + M / 2 * x ^ 2)

def Error (l r M : ℝ) := M * (r-l)^2 / 8

variable {l r M x C a : ℝ} {f : ℝ → ℝ}

theorem curvature_of_deriv {g h : ℝ → ℝ}
    (h₁ : ∀ x ∈ Icc l r, HasDerivAt f (g x) x)
    (h₂ : ∀ x ∈ Icc l r, HasDerivAt g (h x) x)
    (hb : ∀ x ∈ Icc l r, -M ≤ h x) : Curvature l r M f := by
  let F (x : ℝ) := f x + M / 2 * x^2
  let G (x : ℝ) := g x + M * x
  have hd (x : ℝ) (hx : x ∈ Icc l r) : HasDerivAt F (G x) x := by
    convert (h₁ x hx).add (((hasDerivAt_id' x).pow 2).const_mul (M/2)) using 1
    unfold G
    ring
  have he (x : ℝ) (hx : x ∈ Icc l r) : HasDerivAt G (h x + M) x := by
    simpa [G] using! (h₂ x hx).add ((hasDerivAt_id' x).const_mul M)
  have hc : ContinuousOn F (Icc l r) := fun y hy => (hd y hy).continuousAt.continuousWithinAt
  have hg (x : ℝ) (hx : x ∈ interior (Icc l r)) :
      HasDerivAt (deriv F) (h x + M) x := by
    have hu : deriv F =ᶠ[nhds x] G := by
      exact Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hx)
        (fun y hy => (hd y hy).deriv)
    exact (he x (interior_subset hx)).congr_of_eventuallyEq hu
  refine convexOn_of_deriv2_nonneg (convex_Icc l r) hc
    (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    (fun y hy => (hg y hy).differentiableAt.differentiableWithinAt) ?_
  intro y hy
  change 0 ≤ deriv (deriv F) y
  rw [(hg y hy).deriv]
  linarith [hb y (interior_subset hy)]

/-- Ordinary chord weights, also used to interpolate an affine numerator. -/
structure Chord (l r x : ℝ) where
  left : ℝ
  right : ℝ
  left_nonneg : 0 ≤ left
  right_nonneg : 0 ≤ right
  sum : left + right = 1
  bary : left * l + right * r = x

theorem chord_exists (hx : x ∈ Icc l r) : Nonempty (Chord l r x) := by
  rcases (hx.1.trans hx.2).lt_or_eq with he | he
  · have hl := sub_pos.mpr he
    refine ⟨⟨(r-x)/(r-l), (x-l)/(r-l),
      div_nonneg (sub_nonneg.mpr hx.2) hl.le, div_nonneg (sub_nonneg.mpr hx.1) hl.le,
      ?_, ?_⟩⟩
    · field_simp
      ring
    · field_simp
      ring
  · exact ⟨⟨1,0,zero_le_one,le_rfl,by norm_num,by linarith [hx.1,hx.2]⟩⟩

namespace Chord

variable (w : Chord l r x)

lemma affine (a : ℝ) : w.left * (l+a) + w.right * (r+a) = x+a := by
  linear_combination w.bary + a * w.sum

lemma quad : w.left * l^2 + w.right * r^2 - x^2 = (x-l)*(r-x) := by
  linear_combination (r+l) * w.bary - l*r * w.sum

lemma interpolate (hlr : l ≤ r) (hM : 0 ≤ M) (hc : Curvature l r M f) :
    f x ≤ w.left * f l + w.right * f r + Error l r M := by
  have hh := hc.2 (left_mem_Icc.mpr hlr) (right_mem_Icc.mpr hlr)
    w.left_nonneg w.right_nonneg w.sum
  simp only [smul_eq_mul, w.bary] at hh
  unfold Error
  linear_combination hh + M/2 * w.quad + M/8 * sq_nonneg (2*x-l-r)

end Chord

/-- Two endpoint bounds imply a bound throughout the closed interval. -/
theorem interpolate (hx : x ∈ Icc l r) (hM : 0 ≤ M)
    (hc : Curvature l r M f) (hl : f l ≤ C) (hr : f r ≤ C) :
    f x ≤ C + Error l r M := by
  obtain ⟨w⟩ := chord_exists hx
  refine (w.interpolate (hx.1.trans hx.2) hM hc).trans (add_le_add_left ?_ _)
  linear_combination mul_le_mul_of_nonneg_left hl w.left_nonneg +
    mul_le_mul_of_nonneg_left hr w.right_nonneg + C * w.sum

/-- Weighted interpolation with positive affine denominator. The curvature
bound for the numerator already includes the minimum denominator. -/
theorem weighted (hx : x ∈ Icc l r) (ha : 0 < l+a) (hM : 0 ≤ M)
    (hc : Curvature l r ((l+a)*M) (fun y => (y+a)*f y))
    (hl : f l ≤ C) (hr : f r ≤ C) :
    f x ≤ C + Error l r M := by
  obtain ⟨w⟩ := chord_exists hx
  have hr' : 0 < r+a := by linarith [hx.1,hx.2]
  have hx' : 0 < x+a := by linarith [hx.1]
  apply le_of_mul_le_mul_left _ hx'
  refine (w.interpolate (hx.1.trans hx.2) (mul_nonneg ha.le hM) hc).trans ?_
  have hE : 0 ≤ Error l r M := by unfold Error; positivity
  have hL := mul_le_mul_of_nonneg_left hl (mul_nonneg w.left_nonneg ha.le)
  have hR := mul_le_mul_of_nonneg_left hr (mul_nonneg w.right_nonneg hr'.le)
  have hX := mul_le_mul_of_nonneg_right hx.1 hE
  unfold Error at *
  linear_combination hL + hR + hX + C * w.affine a

end Zolotarev.Grid
