module

public import Proof.Zolotarev.BellVariance

@[expose] public section

/-!
Comparison with an increment of Gaussian variance. The outside
normalization is held fixed across the full replacement chain.
-/

noncomputable section
namespace Zolotarev.Cut

open Real Set

def heat (F : ℝ → ℝ) (r v w x : ℝ) := scales v*spread F r x w

def attenuate (v w : ℝ) := scales v/scales w

variable {v w m t : ℝ} {F : ℝ → ℝ}

lemma heat_eq (hw : 0 < w) (F : ℝ → ℝ) (r v x : ℝ) :
    heat F r v w x = attenuate v w * smooth F r w x := by
  have hh : scales w ≠ 0 := by unfold scales; positivity
  rw [heat,attenuate,smooth,← mul_assoc,div_mul_cancel₀ _ hh]
  rfl

lemma heat_self (F : ℝ → ℝ) (r v x : ℝ) : heat F r v v x = smooth F r v x := rfl

lemma increasing_ray {f g : ℝ → ℝ} (hd : ∀ z, w ≤ z → HasDerivAt f (g z) z)
    (hg : ∀ z, w ≤ z → 0 ≤ g z) {x : ℝ} (hx : w ≤ x) : f w ≤ f x := by
  have hh : MonotoneOn f (Ici w) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hd z (interior_subset hz)).hasDerivWithinAt)
    (fun z hz => hg z (interior_subset hz))
  exact hh self_mem_Ici hx hx

lemma rate_change (r x : ℝ) (hm : 0 < m) (hv : m^2 ≤ v) (hw : v ≤ w)
    (ht : w ≤ t) :
    0 ≤ scales v*rate r x t - scales v*rate r x w + 2/(5*m)*(t-w) := by
  have hw' : 0 < w := lt_of_lt_of_le (by positivity) (hv.trans hw)
  have he := increasing_ray (w := w) (x := t)
    (f := fun z => scales v*rate r x z+2/(5*m)*z)
    (g := fun z => scales v*accel r x z+2/(5*m))
    (fun z hz => by
      convert ((rate_deriv r x (hw'.trans_le hz)).const_mul (scales v)).add
        ((hasDerivAt_id' z).const_mul (2/(5*m))) using 1
      ring)
    (fun z hz => by linarith [(abs_le.mp (accel_bound r x hm hv (hw.trans hz))).1]) ht
  linarith

theorem Bell.heat_change (hf : Bell F) (r x : ℝ) (hm : 0 < m) (hv : m^2 ≤ v)
    (hw : v ≤ w) (ht : 0 ≤ t) :
    heat F r v w x+attenuate v w*curve r w x*t/2 ≤ heat F r v (w+t) x+t^2/(5*m) := by
  have hw' : 0 < w := lt_of_lt_of_le (by positivity) (hv.trans hw)
  have he := increasing_ray (w := w) (x := w+t)
    (f := fun z => heat F r v z x - scales v*rate r x w*z + (z-w)^2/(5*m))
    (g := fun z => scales v*rate r x z - scales v*rate r x w + 2/(5*m)*(z-w))
    (fun z hz => by
      convert (((hf.spread_deriv r x (hw'.trans_le hz)).const_mul (scales v)).sub
        ((hasDerivAt_id' z).const_mul (scales v*rate r x w))).add
        ((((hasDerivAt_id' z).sub_const w).pow 2).div_const (5*m)) using 1
      · rfl
      ring)
    (fun _ hz => rate_change r x hm hv hw hz) (le_add_of_nonneg_right ht)
  have hh : attenuate v w * curve r w x = 2*(scales v*rate r x w) := by
    have hh := rate_curve r x hw'
    have hne : scales w ≠ 0 := by unfold scales; positivity
    unfold attenuate
    field_simp
    linarith [congrArg (fun z => scales v*z) hh]
  rw [hh]
  linear_combination he

end Zolotarev.Cut
