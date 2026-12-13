module

public import Proof.SevenAllowanceCap

@[expose] public section

/-!
Comparison with the regular part of the cotangent. The integrating
factor removes the pole, leaving an equation with nonnegative damping.
-/

noncomputable section
namespace Zolotarev.Seven.Direct

open MeasureTheory Set Real BerryEsseen Comparison Phase Match Filter
open scoped Topology
variable {s x y r t : ℝ}

lemma damped {f b g : ℝ → ℝ} {e : ℝ} (he : 0 ≤ e)
    (hf : Continuous f) (h0 : f 0 = 0)
    (hd : ∀ u ∈ Ioo (0:ℝ) r, HasDerivAt f (g u - b u*f u) u)
    (hb : ∀ u ∈ Ioo (0:ℝ) r, 0 ≤ b u)
    (hg : ∀ u ∈ Ioo (0:ℝ) r, |g u| ≤ e) (hr : 0 < r) :
    |f r| ≤ 2*e*r := by
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr.le)
    hf.abs.continuousOn
  have hc : Continuous (fun u => (f u)^2-2*e*|f z| *u) := by fun_prop
  have ha : AntitoneOn (fun u => (f u)^2-2*e*|f z| *u) (Icc 0 r) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 r) hc.continuousOn
      (f' := fun u => 2*(f u)^(2-1)*(g u-b u*f u)-2*e*|f z| *1) ?_ ?_
    · intro u hu
      rw [interior_Icc] at hu
      exact (((hd u hu).pow 2).sub ((hasDerivAt_id' u).const_mul _)).hasDerivWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hh := (le_abs_self (f u*g u)).trans (by
        rw [abs_mul]
        exact mul_le_mul (show |f u| ≤ |f z| from hm (Ioo_subset_Icc_self hu))
          (hg u hu) (abs_nonneg _) (abs_nonneg _) : |f u*g u| ≤ |f z| *e)
      norm_num
      nlinarith only [hh,mul_nonneg (hb u hu) (sq_nonneg (f u))]
  have hh := ha (left_mem_Icc.mpr hr.le) hz hz.1
  dsimp at hh
  rw [h0] at hh
  have hi := mul_le_mul_of_nonneg_left hz.2 (show 0 ≤ 2*e*|f z| by positivity)
  have he' : |f z| ≤ 2*e*r := by
    by_contra! h
    nlinarith only [hh,hi,sq_abs (f z),mul_pos (sub_pos.mpr h)
      (show 0 < |f z| by exact lt_of_le_of_lt (by positivity) h)]
  exact (show |f r| ≤ |f z| from hm (right_mem_Icc.mpr hr.le)).trans he'

def tau := π/2

def discrepancy (P : ℝ → ℝ) (r : ℝ) :=
  sinc (tau*r) - P r * sin (tau*r) - cos (tau*r)

def residual (P Q : ℝ → ℝ) (r : ℝ) := tau*(1+P r ^ 2)-2*P r/r-Q r

lemma tau_pos : 0 < tau := by unfold tau; positivity

lemma discrepancy_deriv {P Q : ℝ → ℝ} (hr : 0 < r) (hp : HasDerivAt P (Q r) r) :
    HasDerivAt (discrepancy P)
      (sin (tau*r)*residual P Q r - (1/r-tau*P r) * discrepancy P r) r := by
  have ht := tau_pos
  have hu := (hasDerivAt_id' r).const_mul tau
  have hn := (Real.hasDerivAt_sin _).comp r hu
  have hc := (Real.hasDerivAt_cos _).comp r hu
  have hd : HasDerivAt (fun x => sin (tau*x)/(tau*x) - P x*sin (tau*x) - cos (tau*x)) _ r :=
    ((hn.div hu (show tau*r ≠ 0 by positivity)).sub (hp.mul hn)).sub hc
  have hh : discrepancy P =ᶠ[𝓝 r] (fun x => sin (tau*x)/(tau*x) - P x*sin (tau*x) - cos (tau*x)) := by
    filter_upwards [eventually_gt_nhds hr] with x hx
    rw [discrepancy,sinc_of_ne_zero (show tau*x ≠ 0 by positivity)]
  convert hd.congr_of_eventuallyEq hh using 1
  rw [residual,discrepancy,sinc_of_ne_zero (show tau*r ≠ 0 by positivity)]
  simp only [Function.comp_apply]
  field_simp
  ring

lemma gap_approx {P Q : ℝ → ℝ} {e : ℝ} (he : 0 ≤ e)
    (hp : ∀ u, HasDerivAt P (Q u) u) (hb : ∀ u ∈ Ioo (0:ℝ) 1, tau*P u ≤ 1)
    (hg : ∀ u ∈ Ioo (0:ℝ) 1, |residual P Q u| ≤ e) (hr : r ∈ Ioo (0:ℝ) 1) :
    |1/(tau*r)-cos (tau*r)/sin (tau*r)-P r| ≤ 2*e := by
  have hc : Continuous P := continuous_iff_continuousAt.mpr fun u => (hp u).continuousAt
  have hf : Continuous (discrepancy P) := by
    unfold discrepancy
    exact ((continuous_sinc.comp (by fun_prop : Continuous (fun u => tau*u))).sub
      (hc.mul (by fun_prop))).sub (by fun_prop)
  have hl := damped (f := discrepancy P) (r := r)
    (b := fun u => 1/u-tau*P u) (g := fun u => sin (tau*u)*residual P Q u) he hf
    (by simp [discrepancy]) (fun u hu => discrepancy_deriv hu.1 (hp u)) (by
      intro u hu
      have hh := hu.2.trans hr.2
      exact sub_nonneg.mpr ((hb u ⟨hu.1,hh⟩).trans
        ((le_div_iff₀ hu.1).mpr (by linarith)))) (by
      intro u hu
      rw [abs_mul]
      exact (mul_le_mul (abs_sin_le_one _) (hg u ⟨hu.1,hu.2.trans hr.2⟩)
        (abs_nonneg _) zero_le_one).trans (one_mul e).le) hr.1
  have ht := tau_pos
  have hd := hr.1
  have hs : r ≤ sin (tau*r) := by
    convert Real.mul_le_sin (by positivity : 0 ≤ tau*r) (by unfold tau; nlinarith [hr.2,pi_pos]) using 1
    unfold tau
    field_simp
  have hw := hd.trans_le hs
  have hh : discrepancy P r = (1/(tau*r)-cos (tau*r)/sin (tau*r)-P r)*sin (tau*r) := by
    rw [discrepancy,sinc_of_ne_zero (show tau*r ≠ 0 by positivity)]
    field_simp
    ring
  rw [hh,abs_mul,abs_of_pos hw] at hl
  exact le_of_mul_le_mul_right (hl.trans (mul_le_mul_of_nonneg_left hs (by positivity))) hw

end Zolotarev.Seven.Direct
