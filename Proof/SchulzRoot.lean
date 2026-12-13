module

public import Proof.SchulzCoord

@[expose] public section

/-! A cube root makes the curvature estimate a sum of squares. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}

def root (p : ℝ) := j.L p ^ (1/3:ℝ)
def gap (p : ℝ) := j.h p^2/j.root p^2-2*j.K p/j.v

lemma root_pos (ha : p ∈ Ioo (0:ℝ) 1) : 0 < j.root p := Real.rpow_pos_of_pos (j.lp ha) _

lemma cube (ha : p ∈ Ioo (0:ℝ) 1) : j.root p^3 = j.L p := by
  rw [root,← rpow_mul_natCast (j.lp ha).le]
  norm_num

lemma root_deriv (ha : p ∈ Ioo (0:ℝ) 1) :
    HasDerivAt j.root ((1-2*p)/(3*j.v*j.root p^2)) p := by
  have hh := (j.L_deriv p).rpow_const (p := (1/3:ℝ)) (.inl (j.lp ha).ne')
  rw [rpow_sub_one (j.lp ha).ne'] at hh
  change HasDerivAt j.root ((1-2*p)/j.v*(1/3)*(j.root p/j.L p)) p at hh
  have := j.vp
  have := j.root_pos ha
  rw [← j.cube ha] at hh
  convert hh using 1
  field_simp

lemma cube_var (ha : p ∈ Ioo (0:ℝ) 1) : p*(1-p) = j.v*j.root p^3 := by
  rw [j.cube ha,L,mul_div_cancel₀ _ j.vp.ne']

lemma gap_deriv (ha : p ∈ Ioo (0:ℝ) 1) :
    HasDerivAt j.gap (2*j.h p/(j.v*j.root p^5)*
      (j.root p^3-j.h p*(1-2*p)/3-j.root p^2)) p := by
  have := j.vp
  have := j.root_pos ha
  have he := ((j.h_deriv p).pow 2).div ((j.root_deriv ha).pow 2) (by change j.root p^2 ≠ 0; positivity)
  have hg := he.sub (((j.K_deriv ha).const_mul 2).div_const j.v)
  have hv : p-j.s = j.h p*j.v := by rw [h,div_mul_cancel₀ _ j.vp.ne']
  rw [j.cube_var ha,hv] at hg
  convert hg using 1
  · rfl
  · simp only [Pi.pow_apply]
    push_cast
    field_simp

lemma gap_sign (ha : p ∈ Ioo (0:ℝ) 1) :
    0 ≤ j.root p^3-j.h p*(1-2*p)/3-j.root p^2 := by
  have he : j.root p^3-j.h p*(1-2*p) = 1+j.v*j.h p^2 := by
    rw [j.cube ha,j.L_eq]
    have hh : 1-2*p = j.r-2*j.v*j.h p := by
      rw [mul_assoc,h,mul_div_cancel₀ _ j.vp.ne',r]
      linarith only [j.sum]
    rw [hh]
    ring
  linarith only [he,mul_nonneg (sq_nonneg (j.root p-1))
    (show 0 ≤ 2*j.root p+1 by linarith only [j.root_pos ha]),mul_nonneg j.vp.le (sq_nonneg (j.h p))]

lemma radius_le (ha : p ∈ Ioo j.s 1) : j.t p*j.root p ≤ j.h p := by
  have hm : MonotoneOn j.gap (Ico j.s 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
    · exact fun _ h => (j.gap_deriv (j.inside h)).continuousAt.continuousWithinAt
    · exact fun _ h => (j.gap_deriv (j.inside (interior_subset h))).differentiableAt.differentiableWithinAt
    rw [interior_Ico]
    intro x h
    have hh := j.inside (Ioo_subset_Ico_self h)
    have := j.hp h
    have := j.vp
    have := j.root_pos hh
    rw [(j.gap_deriv hh).deriv]
    exact mul_nonneg (by positivity) (j.gap_sign hh)
  have hh := Ioo_subset_Ico_self ha
  have he := hm ⟨le_rfl,j.slt⟩ hh ha.1.le
  rw [gap,gap,j.K_zero,← j.t_sq hh,show j.h j.s = 0 by simp [h]] at he
  have ht := j.root_pos (j.inside hh)
  have hl : j.t p^2 ≤ j.h p^2/j.root p^2 := by simpa using (by simpa using he : 0 ≤ j.h p^2/j.root p^2-j.t p^2)
  apply le_of_sq_le_sq _ (j.hp ha).le
  rw [mul_pow]
  exact (le_div_iff₀ (by positivity)).mp hl

end Jump
end Zolotarev.Schulz
