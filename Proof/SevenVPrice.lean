module

public import Proof.SevenTrigPrice

@[expose] public section

/-!
Cost of replacing the characteristic function on the lower band.
-/

noncomputable section
namespace Zolotarev.Seven.Tariff

open MeasureTheory Set Real BerryEsseen Comparison Frequency FP
variable {s x D : ℝ}
variable {i j l r : ℕ}

lemma factor_nonneg {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ π) (hd : 2 ≤ D) :
    1.023*y/5 ≤ 1 ∧ (y/D)^2*(1-1.023*y/5) ≤ 1 := by
  refine ⟨by linarith [pi_lt_d2],?_⟩
  have hp : 0 < D := by linarith
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have he : y^2*(1-y/5) < 4 := by
    nlinarith only [mul_nonneg (sq_nonneg (y-10/3)) (show 0 ≤ y+5/3 by linarith)]
  nlinarith [pow_nonneg hy 3]

lemma radial_price (hs : s ∈ half) (hi : Dn s i) (hj : Up s j) (hd : 2 ≤ D)
    (hl : Dn D l) (hr : Up D r) (hl' : 0 < l) (tight : Bool) :
    Up (radial D (2*π*s) tight) (radialU l r i j tight) := by
  have hp : 0 < D := by linarith
  have hu : Up (2*π*s) (2*xU j) := by
    rw [mul_assoc]
    exact (xu hj).mulNat 2
  have hx : Dn (2*π*s) (2*xL i) := by
    rw [mul_assoc]
    exact (xl hi).mulNat 2
  cases tight
  · have hh := factor_nonneg hu.1 (by nlinarith only [hs.2,pi_pos]) hd
    have hc : Up 1.023 10230000000 := by norm_num [Up,val,M]
    have he := (hc.mul hu).divNat (show 0<5 by decide)
    rw [Nat.cast_ofNat] at he
    have hg : Dn (2*π*s / D) (dn (2*xL i) (recip r)) := by
      rw [div_eq_mul_one_div]
      exact hx.mul (hr.recip hp)
    have hf := one_up.sub (hg.square.mul (one_dn.sub he hh.1)) hh.2
    simp only [radial,radialU,Bool.false_eq_true,ite_false]
    exact hf
  · have hc : Up 0.06 600000000 := by norm_num [Up,val,M]
    have hg : Up (2*π*s / D) (FP.up (2*xU j) (inv l)) := by
      rw [div_eq_mul_one_div]
      exact hu.mul (hl.inv hl')
    have he := (hc.mul (hg.pow 3)).divNat (show 0<3 by decide)
    rw [Nat.cast_ofNat] at he
    have hf := (p_cap hs hi hj hd hr).add he
    simp only [radial,radialU,ite_true]
    exact hf

lemma size_up (d : ℕ) : Up (sampleSize d : ℝ) (sampleSize d*M) := by
  simpa only [mul_one] using one_up.mulNat (sampleSize d)

lemma power_price {t : ℝ} {a : ℕ} (ht : Up t a) (d : ℕ) :
    Up ((√t)^(d+2)) (halfPower d a) := by
  unfold halfPower
  split
  · rw [show d+2 = 2*(d/2+1) by omega,pow_mul,sq_sqrt ht.1]
    exact ht.pow _
  exact ht.sqrt.pow _

lemma v_price (d : ℕ) (hs : s ∈ half) (hi : Dn s i) (hj : Up s j) (hd : 2 ≤ D)
    (hl : Dn D l) (hr : Up D r) (hl' : 0 < l) (tight : Bool) :
    Up (vDensity d D tight s) (vU d l r i j tight) := by
  have hc := (size_up d).divNat (show 0<12 by decide)
  rw [Nat.cast_ofNat] at hc
  have hu : Up (2*π/D) (FP.up (2*piU) (inv l)) := by
    rw [div_eq_mul_one_div]
    exact (pi_hi.mulNat 2).mul (hl.inv hl')
  have hh := (((hc.mul (ku hs hi hj)).mul (hu.pow 3)).mul hj.square).mul
    ((power_price (radial_price hs hi hj hd hl hr hl' tight) d).add (power_price (p_cap hs hi hj hd hr) d))
  rw [vDensity,show (sampleSize d:ℝ)/12 * ‖prawitzKernelK2 s‖ * (2*π/D*s)^3 =
    (sampleSize d:ℝ)/12 * (s*‖prawitzKernelK2 s‖) * (2*π/D)^3 * s^2 by ring]
  exact hh

end Zolotarev.Seven.Tariff
