module

public import Proof.SevenKPrice

@[expose] public section

/-!
Enclosures of the trigonometric weights entering both integrals.
-/

noncomputable section
namespace Zolotarev.Seven.Tariff

open MeasureTheory Set Real BerryEsseen Comparison Frequency FP
variable {s x D : ℝ}
variable {i j l r : ℕ}

lemma sine_bounds (hs : s ∈ half) (hi : Dn s i) (hj : Up s j) :
    Dn (sin (π*s)) (sineL i j) ∧ Up (sin (π*s)) (sineU i j) := by
  obtain ⟨hl,hu⟩ := cot_domain hs
  have hh : (π*s)^2 ≤ 5/2 := by nlinarith [pi_lt_d2]
  have h₃ : (π*s)^3/6 ≤ π*s := by
    linarith [mul_le_mul_of_nonneg_right hh hl.le]
  have h₇ : (π*s)^7/5040 ≤ π*s-(π*s)^3/6+(π*s)^5/120 := by
    linarith [mul_le_mul_of_nonneg_right hh (pow_nonneg hl.le 5),pow_nonneg hl.le 5]
  have a₃ := ((xu hj).pow 3).divNat (show 0<6 by decide)
  have b₃ := (lpow (xl hi) 3).divNat (show 0<6 by decide)
  have a₅ := ((xu hj).pow 5).divNat (show 0<120 by decide)
  have b₅ := (lpow (xl hi) 5).divNat (show 0<120 by decide)
  have a₇ := ((xu hj).pow 7).divNat (show 0<5040 by decide)
  norm_num only [Nat.cast_ofNat] at a₃ b₃ a₅ b₅ a₇
  exact ⟨((((xl hi).sub a₃ h₃).add b₅).sub a₇ h₇).mono (septic_le_sin_of_nonneg hl.le),
    (((xu hj).sub b₃ h₃).add a₅).mono (Real.sin_nonneg_of_nonneg_of_le_pi hl.le
      (by linarith [pi_pos])) (sin_le_quintic_of_nonneg hl.le)⟩

lemma dist_bounds (hs : s ∈ half) (hi : Dn s i) (hj : Up s j) :
    Dn (2*(1-cos (2*π*s))) (distL i j) ∧ Up (2*(1-cos (2*π*s))) (distU i j) := by
  obtain ⟨ha,hb⟩ := sine_bounds hs hi hj
  rw [show 2*(1-cos (2*π*s)) = 4*sin (π*s)^2 by
    rw [mul_assoc,Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (π*s)]]
  exact ⟨ha.square.mulNat 4,hb.square.mulNat 4⟩

lemma a_bounds (hs : s ∈ half) (hi : Dn s i) (hj : Up s j)
    {line : Bool} (hc : line = true ↔ s ≤ 0.36) :
    Dn (aProfile s) (aL i j line) ∧ Up (aProfile s) (aU i j line) := by
  by_cases hh : s ≤ 0.36
  · rw [aProfile,ite_eq_left hh,aL,aU,ite_eq_left (hc.mpr hh),ite_eq_left (hc.mpr hh)]
    exact dist_bounds hs hi hj
  have hn := mt hc.mp hh
  rw [aProfile,ite_eq_right hh,aL,aU,ite_eq_right hn,ite_eq_right hn,mul_assoc (2:ℝ) π]
  have hw : s ≤ 1 := by linarith [hs.2]
  have hu : 2*(π*(1-s))/5 ≤ 1 := by nlinarith [pi_pos,pi_lt_d2]
  have h₁ := (xl (one_dn.sub hj hw)).mulNat 2
  have h₂ := (xu (one_up.sub hi hw)).mulNat 2
  have h₃ := h₁.divNat (show 0<5 by decide)
  have h₄ := h₂.divNat (show 0<5 by decide)
  norm_num only [Nat.cast_ofNat] at h₁ h₂ h₃ h₄
  exact ⟨h₁.square.mul (one_dn.sub h₄ hu),h₂.square.mul (one_up.sub h₃ hu)⟩

lemma subtract_profile (hd : 2 ≤ D) (hr : Up D r) (ha : Dn x i) (hc : x ≤ 4) :
    Up (1-x/D^2) (oneMinus r i) := by
  have hp : 0 < D := by linarith
  have hv : x/D^2 ≤ 1 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  apply one_up.sub _ hv
  rw [div_eq_mul_inv,← inv_pow,← one_div]
  exact ha.mul (hr.recip hp).square

lemma p_cap (hs : s ∈ half) (hi : Dn s i) (hj : Up s j) (hd : 2 ≤ D) (hr : Up D r) :
    Up (chord D (2*π*s)) (pU r i j) :=
  subtract_profile hd hr (dist_bounds hs hi hj).1 (by linarith [Real.neg_one_le_cos (2*π*s)])

end Zolotarev.Seven.Tariff
