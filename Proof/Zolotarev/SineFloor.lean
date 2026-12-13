module

public import Proof.Zolotarev.PhaseFees

@[expose] public section

/-!
A rational lower bound on the distance in phase throughout a closed
interval. The integer i can be any candidate next lattice point.
-/

noncomputable section
namespace Zolotarev.Phase

open Frequency Set
open scoped Real

lemma primitive_nonneg {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hf : 0 ≤ f 0) (hg : ∀ x, 0 ≤ x → 0 ≤ g x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hh : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    (fun x hu => by rw [(hd x).deriv]; exact hg x (interior_subset hu))
  exact hf.trans (hh (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx)

lemma cos_fourth {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x^2/2 + x^4/24 := by
  rw [← sub_nonneg]
  apply primitive_nonneg (f := fun z => 1-z^2/2+z^4/24-Real.cos z)
    (g := fun z => Real.sin z - z + z^3/6) _ (by norm_num)
    (fun z hz => by linarith [sin_lower z hz]) hx
  intro z
  have h := hasDerivAt_id' z
  convert ((((h.pow 2).div_const 2).const_sub 1).add
    ((h.pow 4).div_const 24)).sub (Real.hasDerivAt_cos z) using 1
  norm_num
  ring

lemma sin_fifth {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x^3/6 + x^5/120 := by
  rw [← sub_nonneg]
  apply primitive_nonneg (f := fun z => z-z^3/6+z^5/120-Real.sin z)
    (g := fun z => 1-z^2/2+z^4/24-Real.cos z) _ (by norm_num)
    (fun _ hz => sub_nonneg.mpr (cos_fourth hz)) hx
  intro z
  have h := hasDerivAt_id' z
  convert (((h.sub ((h.pow 3).div_const 6)).add
    ((h.pow 5).div_const 120))).sub (Real.hasDerivAt_sin z) using 1
  norm_num
  ring

lemma cos_sixth {x : ℝ} (hx : 0 ≤ x) :
    1 - x^2/2 + x^4/24 - x^6/720 ≤ Real.cos x := by
  rw [← sub_nonneg]
  apply primitive_nonneg (f := fun z => Real.cos z - (1-z^2/2+z^4/24-z^6/720))
    (g := fun z => z-z^3/6+z^5/120-Real.sin z) _ (by norm_num)
    (fun _ hz => sub_nonneg.mpr (sin_fifth hz)) hx
  intro z
  have h := hasDerivAt_id' z
  convert (Real.hasDerivAt_cos z).sub (((((h.pow 2).div_const 2).const_sub 1).add
    ((h.pow 4).div_const 24)).sub ((h.pow 6).div_const 720)) using 1
  norm_num
  ring

def sin7 (x : ℝ) := x*(1-x^2/6+x^4/120-x^6/5040)

lemma sin_seventh {x : ℝ} (hx : 0 ≤ x) : sin7 x ≤ Real.sin x := by
  have hh : 0 ≤ Real.sin x - (x-x^3/6+x^5/120-x^7/5040) := by
    apply primitive_nonneg (f := fun z => Real.sin z - (z-z^3/6+z^5/120-z^7/5040))
      (g := fun z => Real.cos z-(1-z^2/2+z^4/24-z^6/720)) _ (by norm_num)
      (fun _ hz => sub_nonneg.mpr (cos_sixth hz)) hx
    intro z
    have h := hasDerivAt_id' z
    convert (Real.hasDerivAt_sin z).sub (((h.sub ((h.pow 3).div_const 6)).add
      ((h.pow 5).div_const 120)).sub ((h.pow 7).div_const 5040)) using 1
    norm_num
    ring
  unfold sin7
  linarith

def clearance (i : ℤ) (l r : ℝ) := max 0 (min (i-r) (l-(i-1)))

theorem phase_floor {p l r t : ℝ} (hp : 0 ≤ p) (hπ : p ≤ π) (i : ℤ)
    (ht : t ∈ Icc l r) :
    2 * sin7 (p * clearance i l r) ≤ 2 * |Real.sin (π*t)| := by
  let d := clearance i l r
  let z := π*(i-t)
  have he : |Real.sin z| = |Real.sin (π*t)| := by
    rw [show z = i*π-π*t by unfold z; ring,Real.sin_int_mul_pi_sub]
    simp [abs_mul,abs_zpow]
  have hd : 0 ≤ d := le_max_left _ _
  rcases hd.eq_or_lt with h|h
  · rw [← show 0 = clearance i l r from h]
    simp [sin7]
  have hd' : d = min (i-r) (l-(i-1)) := by
    unfold d clearance at *
    rcases lt_max_iff.mp h with u|u
    · exact False.elim ((lt_irrefl _) u)
    · exact max_eq_right u.le
  have h₁ : d ≤ i-t := by rw [hd']; exact (min_le_left _ _).trans (by linarith [ht.2])
  have h₂ : d ≤ 1-(i-t) := by rw [hd']; exact (min_le_right _ _).trans (by linarith [ht.1])
  have hu : p*d ≤ z := (mul_le_mul_of_nonneg_right hπ hd).trans
    (mul_le_mul_of_nonneg_left h₁ Real.pi_pos.le)
  have hv : p*d ≤ π-z := by
    have hv' := mul_le_mul_of_nonneg_left h₂ Real.pi_pos.le
    unfold z
    linarith [mul_le_mul_of_nonneg_right hπ hd]
  have hm : -(π/2) ≤ p*d := by linarith [Real.pi_pos,mul_nonneg hp hd]
  have hh : Real.sin (p*d) ≤ Real.sin z := by
    rcases le_total z (π/2) with hz|hz
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two hm hz hu
    · rw [← Real.sin_pi_sub z]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two hm (by linarith) hv
  rw [← he]
  exact mul_le_mul_of_nonneg_left ((sin_seventh (mul_nonneg hp hd)).trans
    (hh.trans (le_abs_self _))) (by norm_num)

end Zolotarev.Phase
