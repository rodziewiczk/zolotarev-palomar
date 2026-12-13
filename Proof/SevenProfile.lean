module

public import Proof.SevenGrid
public import Proof.SevenKernel

@[expose] public section

/-!
Comparison between the integer operations and the two pieces of the
large-moment modulus profile.
-/

noncomputable section
namespace Zolotarev.Seven.Grid

open MeasureTheory Set Real Smoothing Frequency FP

variable {l r x y : ℕ} {b s : ℝ}

lemma invLo_le (hb : Up b r) : Dn (1/(b+4/5)) (invLo r) :=
  (hb.add (show Up (4/5) 8000000000 by norm_num [Up,val,M])).recip (by linarith [hb.1])

lemma scale_le (hb : Dn b l) : Up (scale b) (spHi l) := by
  have hh := (hb.add (show Dn (4/5) 8000000000 by norm_num [Dn,val,M])).inv
    (by omega)
  simpa only [Nat.cast_ofNat,scale,spHi,invHi,mul_one_div] using hh.mulNat 6

lemma scale_ge (hb : Up b r) : Dn (scale b) (spLo r) := by
  simpa only [Nat.cast_ofNat,scale,spLo,mul_one_div] using (invLo_le hb).mulNat 6

lemma prof_ge (hx : Dn s x) (hy : Up s y) (hs : 6*s ≤ 4) :
    Dn (largeProfile (6*s)) (profLo x y) := by
  have hs₀ := hy.1
  have hu : Up (6*s) (6*y) := by simpa only [Nat.cast_ofNat] using hy.mulNat 6
  have hl : Dn (6*s) (6*x) := by simpa only [Nat.cast_ofNat] using hx.mulNat 6
  have hc : Up 4 (4*M) := by norm_num [Up,val,M]
  have hw := hu.mul (hc.sub hl hs)
  have he : Up (6*s/5) (6*y/5+1) := by
    simpa only [Nat.cast_ofNat] using hu.divNat (show 0 < 5 by decide)
  have hf : Up (6*s*(4-6*s)/280) (FP.up (6*y) (4*M-6*x)/280+1) := by
    simpa only [Nat.cast_ofNat] using hw.divNat (show 0 < 280 by decide)
  have ha := (one_dn.sub he (by linarith)).sub hf (by nlinarith [sq_nonneg (6*s-2)])
  rw [largeProfile,ite_eq_left hs]
  exact hl.square.mul ha

lemma arc_ge (hx : Dn s x) (hy : Up s y) (hs : 4 < 6*s) (hs' : s ≤ 1) :
    Dn (largeProfile (6*s)) (arcLo x y) := by
  let w := 3.14 - 3*s
  have h₀ : 0 ≤ w := by unfold w; linarith
  have h₁ : w ≤ 1.14 := by unfold w; linarith
  have hu : Up (3*s) (3*y) := by simpa only [Nat.cast_ofNat] using hy.mulNat 3
  have hl : Dn (3*s) (3*x) := by simpa only [Nat.cast_ofNat] using hx.mulNat 3
  have hw : Up w (31400000000-3*x) :=
    (show Up 3.14 31400000000 by norm_num [Up,val,M]).sub hl (by linarith)
  have hd : Dn w (31400000000-3*y) :=
    (show Dn 3.14 31400000000 by norm_num [Dn,val,M]).sub hu (by linarith)
  have he : w^3/6 ≤ w := by
    nlinarith [mul_le_mul_of_nonneg_right (show w^2 ≤ 1.14^2 by nlinarith) h₀]
  have ht := hd.sub (show Up (w^3/6) (pwr (31400000000-3*x) 3 /6+1) by
    simpa only [Nat.cast_ofNat] using (hw.pow 3).divNat (show 0<6 by decide)) he
  have hm : Real.sin w ≤ Real.sin (π-3*s) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
      (by linarith [pi_lt_d2]) (by unfold w; linarith [pi_gt_d2])
  rw [Real.sin_pi_sub] at hm
  have hf := (ht.mono ((BerryEsseen.sub_cube_div_six_le_sin h₀).trans hm)).square.mulNat 4
  rw [largeProfile,ite_eq_right (not_le.mpr hs),show 6*s=2*(3*s) by ring,Real.cos_two_mul']
  apply hf.mono
  push_cast
  linarith [Real.sin_sq_add_cos_sq (3*s)]

lemma cap_le {v : ℕ} (hr : Up b r) (hv : Dn (largeProfile (6*s)) v) :
    Up (modCap b s) (cap r v) := by
  rw [modCap,div_eq_mul_inv,← inv_pow,← one_div]
  exact (hv.mul (invLo_le hr).square).sqrtSub

end Zolotarev.Seven.Grid
