module

public import Proof.SevenVPrice

@[expose] public section

/-!
Cost of moving both terms in the binary reference, including its endpoint.
-/

noncomputable section
namespace Zolotarev.Seven.Tariff

open MeasureTheory Set Real BerryEsseen Comparison Frequency FP
variable {s x D : ℝ}
variable {i j l r : ℕ}

variable (d : ℕ)

def body (D s : ℝ) := aRate d D s + jDensity d D s / D

def endpoint (D : ℝ) := 1/2 * ‖prawitzKernelK2 (1/2)‖ * P D (1/2)^(sampleSize d) / D

lemma g_price (hs : s ∈ half) (hi : Dn s i) (hj : Up s j) (hd : 2 ≤ D)
    (hl : Dn D l) (hr : Up D r) (hl' : 0 < l)
    {line : Bool} (hc : line = true ↔ s ≤ 0.36) :
    Up (body d D s) (gU d l r i j line) := by
  obtain ⟨ha,hb⟩ := a_bounds hs hi hj hc
  have ht := (subtract_profile hd hr ha (by linarith [profile_lt hs])).sqrt
  have hu : Up (sampleSize d*aProfile s / D^3) (FP.up (sampleSize d*aU i j line) (pwr (inv l) 3)) := by
    rw [div_eq_mul_inv,← inv_pow,← one_div]
    exact (hb.mulNat (sampleSize d)).mul ((hl.inv hl').pow 3)
  have he := ((bu hs hj).mul hu).mul (ht.pow (d+1))
  have hv := (slopeHi hs hi hj).mul ((p_cap hs hi hj hd hr).sqrt.pow (sampleSize d))
  rw [body,div_eq_mul_one_div]
  exact he.add (hv.mul (hl.inv hl'))

lemma half_K : Up (1/2 * ‖prawitzKernelK2 (1/2)‖) 2965000000 := by
  have he : prawitzCotReal (1/2) = 1/π := by
    rw [prawitzCotReal,show π*(1/2) = π/2 by ring,Real.cos_pi_div_two]
    ring
  have hu : 1/π ≤ (0.318311:ℝ) := by rw [div_le_iff₀ pi_pos]; linarith [pi_gt_d6]
  have hk : ‖prawitzKernelK2 (1/2)‖ ≤ 0.593 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq,prawitzKernelK2_re,prawitzKernelK2_im,he,sqrt_le_iff]
    exact ⟨by norm_num,by linarith [pow_le_pow_left₀ (by positivity) hu 2]⟩
  refine ⟨by positivity,?_⟩
  norm_num [val,M]
  linarith

lemma edge_price (hd : 2 ≤ D) (hl : Dn D l) (hr : Up D r) (hl' : 0 < l) :
    Up (endpoint d D) (edge d l r) := by
  have ha : Dn 4 (4*M) := by norm_num [Dn,val,M]
  have hh := (subtract_profile hd hr ha le_rfl).sqrt
  rw [endpoint,div_eq_mul_one_div,P,chord,show 2*π*(1/2) = π by ring,Real.cos_pi,
    show (2:ℝ)*(1- -1) = 4 by norm_num]
  exact (half_K.mul (hh.pow (sampleSize d))).mul (hl.inv hl')

lemma body_int (hd : 2 ≤ D) : IntegrableOn (body d D) half :=
  (rateA_deriv d (show 1.95 < D by linarith)).1.add ((j_int d D).div_const D)

lemma G_eq (hd : 2 ≤ D) : G d D = √(sampleSize d)*((∫ s in half, body d D s) + endpoint d D) := by
  have hi := (rateA_deriv d (show 1.95 < D by linarith)).1
  unfold G rateA J body endpoint
  rw [integral_add hi ((j_int d D).div_const D),integral_div]
  ring

end Zolotarev.Seven.Tariff
