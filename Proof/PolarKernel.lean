module

public import Proof.PolarExpand

@[expose] public section

/-! Regularize the cotangent at zero and relate the upper band to
the low-frequency modulus up to angle two. -/
noncomputable section
namespace Zolotarev.Projection
open Real Set
variable {v y p z : ℝ}
open Seven.Comparison BerryEsseen
open Seven.Direct (gen phaseAt)
variable {u s w : ℝ} {n : ℕ}

def gapCoef (s : ℝ) := cotGap s/(2*π*s)

lemma gap_bounds (hs : s ∈ half) (he : 2*π*s = y) :
    gapCoef s ∈ Icc (1/6+y^2/360) (1/6+y^2/360+0.000094*y^4) := by
  obtain ⟨hl,hu⟩ := Seven.Tariff.cot_domain hs
  have ha := Seven.Tariff.cot_lower hl hu
  have hb := Seven.Tariff.cot_upper hl hu
  unfold Seven.Tariff.du Seven.Tariff.dl at *
  have hp := hs.1
  have ht : 0 < 2*π*s := by positivity
  rw [← he,gapCoef,cotGap,mem_Icc,le_div_iff₀ ht,div_le_iff₀ ht]
  constructor
  · linarith only [ha]
  · linarith only [hb,pow_pos hl 5]

lemma low_parts (hs : s ∈ half) (he : 2*π*s = y) :
    (prawitzKernelK2 s).re = 1-s ∧
    (prawitzKernelK2 s).im = 2/y-(1-s)*y*gapCoef s := by
  refine ⟨prawitzKernelK2_re _,?_⟩
  have := hs.1
  rw [prawitzKernelK2_im,← he,gapCoef,cotGap,prawitzCotReal]
  field_simp
  ring

lemma reflected_eq (hs : s ∈ half) (he : 2*π*s = y) (hy : y ≤ 2) :
    upper n v s = s*√(1+y^2*(gapCoef s)^2)*√(factor v y)^n := by
  have ht : s ≤ 0.36 := by
    linarith only [he,hy,mul_le_mul_of_nonneg_right pi_gt_three.le hs.1.le,hs.1]
  rw [upper,aProfile,ite_eq_left ht,he,
    norm_prawitzKernelK2_eq_of_ne_one (by linarith [hs.1] : 1-s ≠ 1),
    sub_sub_cancel,abs_of_pos hs.1,← mul_pow,gapCoef,he,mul_div_cancel₀ _ (by
      rw [← he];have := hs.1;positivity),factor,← mul_assoc v 2,mul_comm v 2]
  rfl

lemma kernel_polar (he : v = p*(1-p)) (hv : v ∈ Icc (0.13:ℝ) (1/4))
    (hy : y ∈ Ioc (0:ℝ) 2) (hs : 2*π*s = y)
    (ht : n*v*y^2 = u^2) :
    ∃ a ∈ Icc (-0.000018:ℝ) 0.000016, ∃ b ∈ Icc (-0.00006:ℝ) 0.00035,
      let r := exp (-(y^2*u^2*logPoly v a (y^2)))
      let h := (1-2*p)*u^2*(1/6+y^2*argPoly v b (y^2))
      √(factor v y)^n = exp (-u^2/2)*r ∧
      kernel n p s = prawitzKernelK2 s * (↑(exp (-u^2/2)*r : ℝ)*turn (-(y*h))) := by
  obtain ⟨a,ha,hl⟩ := log_expansion hv hy
  obtain ⟨b,hb,hp⟩ := phase_expansion he hv hy
  have hh := modulus hv hy ht hl
  refine ⟨a,ha,b,hb,hh,?_⟩
  rw [kernel,one_turn he hs (Ioc_subset_Icc_self hy),mul_pow,← Complex.ofReal_pow,
    power_turn,hh,hp]
  congr 3
  rw [← ht]
  ring

end Zolotarev.Projection
