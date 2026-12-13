module

public import Proof.SevenCot
public import Proof.SevenPriceGrid

@[expose] public section

/-!
Enclosures of the pole-cancelled kernel, its derivative and the
reflected kernel on one panel. The endpoint s = 1/2 is included.
-/

noncomputable section
namespace Zolotarev.Seven.Tariff

open MeasureTheory Set Real BerryEsseen Comparison Frequency FP
variable {s x D : ℝ}
variable {i j l r : ℕ}

lemma lpow (h : Dn x i) (n : ℕ) : Dn (x^n) (powL i n) := by
  induction n with
  | zero => rw [pow_zero]; exact one_dn
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma pi_lo : Dn π piL := by
  norm_num [Dn,val,M,piL]
  linarith [Real.pi_gt_d6]

lemma pi_hi : Up π piU := by
  norm_num [Up,val,M,piU]
  constructor <;> linarith [Real.pi_lt_d6,Real.pi_pos]

lemma xl (h : Dn s i) : Dn (π*s) (xL i) := pi_lo.mul h
lemma xu (h : Up s j) : Up (π*s) (xU j) := pi_hi.mul h

lemma gapLo (hs : s ∈ half) (hi : Dn s i) : Dn (cotGap s) (dlL i) := by
  obtain ⟨hl,hu⟩ := cot_domain hs
  have hh := ((xl hi).divNat (show 0<3 by decide)).add
    ((lpow (xl hi) 3).divNat (show 0<45 by decide))
  norm_num only [Nat.cast_ofNat] at hh
  exact hh.mono (cot_lower hl hu)

lemma gapHi (hs : s ∈ half) (hj : Up s j) : Up (cotGap s) (duU j) := by
  obtain ⟨hl,hu⟩ := cot_domain hs
  have hh := ((xu hj).divNat (show 0<3 by decide)).add
    (((xu hj).pow 3).divNat (show 0<45 by decide))
  have hc : Up 0.003 30000000 := by norm_num [Up,val,M]
  norm_num only [Nat.cast_ofNat] at hh
  exact (hh.add (hc.mul ((xu hj).pow 5))).mono (gap_bound hs).1 (cot_upper hl hu)

lemma lenHi {y : ℝ} (ha : Up x i) (hb : Up y j) :
    Up (√(x^2 + y^2)) (hyp i j) :=
  (ha.square.add hb.square).sqrt

lemma norm_weighted (hs : s ∈ half) :
    s*‖prawitzKernelK2 s‖ = √((s*(1-s))^2 + (1/π-s*(1-s)*cotGap s)^2) := by
  have hh := hs.1
  have he : s*prawitzCotReal s = 1/π-s*(1-s)*cotGap s := by
    unfold prawitzCotReal cotGap
    have hu := Real.sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hh) (by nlinarith [hs.2,pi_pos])
    field_simp
    ring
  have hw : s*‖prawitzKernelK2 s‖ = ‖weighted s‖ := by
    rw [weighted,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
  rw [hw,weighted_eq,he,Complex.norm_eq_sqrt_sq_add_sq]
  simp

lemma ku (hs : s ∈ half) (hi : Dn s i) (hj : Up s j) :
    Up (s*‖prawitzKernelK2 s‖) (kU i j) := by
  have hl : s ≤ 1 := by linarith [hs.2]
  have hc : Up (1/π) 3183110000 := by
    refine ⟨by positivity,?_⟩
    rw [div_le_iff₀ pi_pos]
    norm_num [val,M]
    linarith [pi_gt_d6]
  rw [norm_weighted hs]
  exact lenHi (hj.mul (one_up.sub hi hl))
    (hc.sub ((hi.mul (one_dn.sub hj hl)).mul (gapLo hs hi)) (gap_signs hs).2)

lemma slopeHi (hs : s ∈ half) (hi : Dn s i) (hj : Up s j) :
    Up ‖slopeK s‖ (slopeU i j) := by
  have ha : Dn (2*s) (2*i) := by simpa only [Nat.cast_ofNat] using hi.mulNat 2
  have h₁ := one_up.sub ha (by linarith [hs.2])
  have h₂ := (((xu hj).mul (one_up.sub hi (by linarith [hs.2]))).mul
    (one_up.add (gapHi hs hj).square)).sub (gapLo hs hi) (gap_signs hs).1
  have he : ‖slopeK s‖ = √((1-2*s)^2 + (π*s*(1-s)*(1+cotGap s^2) - cotGap s)^2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp [slopeK]
    unfold slopeIm
    congr 1
    ring
  rw [he]
  exact lenHi h₁ h₂

lemma bu (hs : s ∈ half) (hj : Up s j) :
    Up ‖prawitzKernelK2 (1-s)‖ (bU j) := by
  rw [norm_prawitzKernelK2_eq_of_ne_one (by linarith [hs.1] : 1-s ≠ 1),
    sub_sub_cancel,abs_of_pos hs.1]
  exact hj.mul (one_up.add (gapHi hs hj).square).sqrt

end Zolotarev.Seven.Tariff
