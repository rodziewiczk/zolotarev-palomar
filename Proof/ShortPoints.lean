module

public import Proof.ThreeData
public import Proof.ShortGrid

@[expose] public section

/-! Pointwise enclosures at a node and its reflection. -/

noncomputable section
namespace Zolotarev.Short.Grid

open MeasureTheory Match Frequency Band Set Real BerryEsseen
open Seven.FP Seven.Tariff Seven.Comparison

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H s x a b : ℝ} {i j v w k N d : ℕ}

lemma reflected_cos (s : ℝ) : cos (y (1-s)) = cos (y s) := by
  rw [show y (1-s) = 2*π-y s by unfold y; ring,Real.cos_two_pi_sub]

lemma power_bound (hm : Standard μ) (hv : Dn (r μ ^ 2) v)
    (hs : s ∈ half) (hi : Dn s i) (hj : Up s j) (hx : cos (y x) = cos (y s)) :
    Up ‖F μ x‖ (power v i j) := by
  have he := (hv.mul (dist_bounds hs hi hj).1).sqrtSub
  have hr := hm.r_pos
  have hh : ‖F μ x‖^2 = 1 - r μ ^ 2 * (2*(1-cos (y s))) := by
    rw [F,binary_square hm,show y x*r μ*Phase.period μ = y x by unfold Phase.period; field_simp,hx]
    ring
  rw [← Real.sqrt_sq (norm_nonneg (F μ x)),hh]
  exact he

omit [IsProbabilityMeasure μ] in
lemma radius (hr : 0 ≤ r μ) (hw : Up (r μ ^ 2) w) : Up (r μ) (root w) := by
  simpa only [Real.sqrt_sq hr] using hw.sqrt

omit [IsProbabilityMeasure μ] in
lemma scale_bound (hr : 0 ≤ r μ) (hw : Up (r μ ^ 2) w) (hj : Up s j) :
    Up ((2*π*r μ)^3*s^2/6) (perUnit w j) := by
  have hh := ((((pi_hi.mulNat 2).mul (radius hr hw)).pow 3).mul hj.square).divNat (show 0<6 by decide)
  norm_num only [Nat.cast_ofNat] at hh
  exact hh

omit [IsProbabilityMeasure μ] in
lemma t_bound (hr : 0 ≤ r μ) (hw : Up (r μ ^ 2) w) (hj : Up s j) :
    Up (T μ s) (cubicT w j) := by
  rw [show T μ s = s*((2*π*r μ)^3*s^2/6) by unfold T y; ring]
  exact hj.mul (scale_bound hr hw hj)

lemma double_upper (hs : s ∈ half) (hi : Dn s i) (hj : Up s j) :
    Up (sin (y s)) (2*up (sineU i j) (root (M-dn (sineL i j) (sineL i j)))) := by
  obtain ⟨hl,hu⟩ := sine_bounds hs hi hj
  have hh : 0 ≤ cos (π*s) := Real.cos_nonneg_of_mem_Icc
    ⟨by nlinarith [hs.1,pi_pos],by nlinarith [hs.2,pi_pos]⟩
  have he := hl.square.sqrtSub
  rw [show 1-sin (π*s)^2=cos (π*s)^2 by linarith [sin_sq_add_cos_sq (π*s)],
    sqrt_sq hh] at he
  rw [y,mul_assoc,Real.sin_two_mul, mul_assoc]
  simpa only [Nat.cast_ofNat] using (hu.mul he).mulNat 2

omit [IsProbabilityMeasure μ] in
lemma l_bound (hr : 0 ≤ r μ) (hw : Up (r μ ^ 2) w)
    (hs : s ∈ half) (hi : Dn s i) (hj : Up s j) :
    Up (L μ (1-s)) (lossL w i j) := by
  have hz := xu (one_up.sub hi (by linarith [hs.2]))
  have hp := hz.mulNat 2
  norm_num only [Nat.cast_ofNat] at hp
  have hc : Up 1.48 14800000000 := by norm_num [Up,val,M]
  have h := (hc.mul ((radius hr hw).pow 3)).mul
    ((dist_bounds hs hi hj).2.add (hp.mul (double_upper hs hi hj)))
  rw [L,reflected_cos,show sin (y (1-s)) = -sin (y s) by
    rw [show y (1-s) = 2*π-y s by unfold y; ring,Real.sin_two_pi_sub]]
  convert h using 1
  · unfold y
    ring
  · rfl

end Zolotarev.Short.Grid
