module

public import Proof.SevenNormalNodes

@[expose] public section

/-!
Scalar interpolation. Only a lower bound for the second derivative
is required. The same estimate can be added and integrated.
-/

noncomputable section
namespace Zolotarev.Seven.Direct

open MeasureTheory Set Real BerryEsseen Comparison Phase Match Filter Bridge
open scoped Topology
variable {s x y r t : ℝ}

def Chord (D : Set ℝ) (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ l ∈ D, ∀ h ∈ D, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
    f (a*l+b*h) ≤ a*f l+b*f h+c*(h-l)^2/4

variable {D : Set ℝ} {f g h : ℝ → ℝ} {c d : ℝ}

lemma convex_chord (hc : 0 ≤ c) (hf : ConvexOn ℝ D (fun u => f u+c*u^2)) :
    Chord D f c := by
  intro l hl z hz a b ha hb hs
  have hh := hf.2 hl hz ha hb hs
  simp only [smul_eq_mul] at hh
  have he : a*l^2+b*z^2-(a*l+b*z)^2 = a*b*(z-l)^2 := by
    linear_combination -(a*l^2+b*z^2)*hs
  have ho : a*b ≤ 1/4 := by nlinarith [sq_nonneg (a-b)]
  have hu := mul_le_mul_of_nonneg_right ho (show 0 ≤ c*(z-l)^2 by positivity)
  linarith only [hh,hu,congrArg (fun w : ℝ => c*w) he]

lemma chord_deriv (hD : Convex ℝ D) (hc : 0 ≤ c)
    (hf : ∀ u ∈ D, HasDerivAt f (g u) u)
    (hg : ∀ u ∈ D, HasDerivAt g (h u) u)
    (hu : ∀ u ∈ D, -2*c ≤ h u) : Chord D f c := by
  let F (u : ℝ) := f u+c*u^2
  let G (u : ℝ) := g u+2*c*u
  have hF (u : ℝ) (ht : u ∈ D) : HasDerivAt F (G u) u := by
    convert (hf u ht).fun_add (((hasDerivAt_id' u).pow 2).const_mul c) using 1
    unfold G
    norm_num
    ring
  have hG (u : ℝ) (ht : u ∈ D) : HasDerivAt G (h u+2*c) u := by
    simpa only [mul_one] using (hg u ht).fun_add ((hasDerivAt_id' u).const_mul (2*c))
  have hm : MonotoneOn G D := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg hD
      (fun z hz => (hG z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hG z (interior_subset hz)).hasDerivWithinAt) ?_
    intro z hz
    linarith only [hu z (interior_subset hz)]
  apply convex_chord hc
  exact MonotoneOn.convexOn_of_deriv hD (f := F)
    (fun z hz => (hF z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hF z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    ((hm.congr (f₂ := deriv F) (fun z hz => (hF z hz).deriv.symm)).mono interior_subset)

lemma Chord.add (hf : Chord D f c) (hg : Chord D g d) :
    Chord D (fun u => f u+g u) (c+d) := by
  intro l hl z hz a b ha hb hs
  linarith only [hf l hl z hz a b ha hb hs,hg l hl z hz a b ha hb hs]

lemma Chord.relax (hf : Chord D f c) (hd : c ≤ d) : Chord D f d := by
  intro l hl z hz a b ha hb hs
  linarith only [hf l hl z hz a b ha hb hs,mul_le_mul_of_nonneg_right hd (sq_nonneg (z-l))]

end Zolotarev.Seven.Direct
