module

public import Proof.SchulzCentre
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-! We use the Bernoulli parameter itself as the independent variable.
The likelihood coordinate increases from zero to infinity. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}

def h (p : ℝ) := (p-j.s)/j.v
def L (p : ℝ) := p*(1-p)/j.v
def K (p : ℝ) := -j.s*log (p/j.s)-j.w*log ((1-p)/j.w)
def t (p : ℝ) := √(2*j.K p/j.v)
def rate (p : ℝ) := j.h p/(p*(1-p))
def speed (p : ℝ) := j.rate p/j.t p

lemma inside (hp : p ∈ Ico j.s 1) : p ∈ Ioo (0:ℝ) 1 :=
  ⟨j.sp.trans_le hp.1,hp.2⟩
lemma hp (ha : p ∈ Ioo j.s 1) : 0 < j.h p := div_pos (sub_pos.mpr ha.1) j.vp
lemma lp (ha : p ∈ Ioo (0:ℝ) 1) : 0 < j.L p :=
  div_pos (mul_pos ha.1 (sub_pos.mpr ha.2)) j.vp
lemma L_eq (p : ℝ) : j.L p = 1+j.r*j.h p-j.v*j.h p^2 := by
  have := j.vp
  unfold L h
  field_simp
  unfold v r
  linarith only [congrArg (fun z : ℝ => z*p) j.sum]

lemma h_deriv (p : ℝ) : HasDerivAt j.h (1/j.v) p :=
  ((hasDerivAt_id' p).sub_const j.s).div_const _
lemma L_deriv (p : ℝ) : HasDerivAt j.L ((1-2*p)/j.v) p := by
  unfold L
  convert ((hasDerivAt_id' p).mul ((hasDerivAt_id' p).const_sub 1)).div_const j.v using 1
  ring
lemma K_deriv (ha : p ∈ Ioo (0:ℝ) 1) :
    HasDerivAt j.K ((p-j.s)/(p*(1-p))) p := by
  have hs := j.sp
  have hw := j.wp
  have h₀ := ha.1
  have h₁ := sub_pos.mpr ha.2
  have he := ((hasDerivAt_id' p).div_const j.s).log (by dsimp;positivity)
  have hf := (((hasDerivAt_id' p).const_sub 1).div_const j.w).log (by dsimp;positivity)
  unfold K
  convert (he.const_mul (-j.s)).sub (hf.const_mul j.w) using 1
  field_simp
  linarith only [congrArg (fun z : ℝ => z*p) j.sum]

lemma K_mono : StrictMonoOn j.K (Ico j.s 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
  · intro p hp
    exact (j.K_deriv (j.inside hp)).continuousAt.continuousWithinAt
  rw [interior_Ico]
  intro p hp
  have hh := j.inside (Ioo_subset_Ico_self hp)
  rw [(j.K_deriv hh).deriv]
  exact div_pos (sub_pos.mpr hp.1) (mul_pos hh.1 (sub_pos.mpr hp.2))

lemma K_zero : j.K j.s = 0 := by simp [K,j.comp,j.sp.ne',j.wp.ne']
lemma K_nn (ha : p ∈ Ico j.s 1) : 0 ≤ j.K p := by
  rw [← j.K_zero]
  exact j.K_mono.monotoneOn ⟨le_rfl,j.slt⟩ ha ha.1
lemma K_pos (ha : p ∈ Ioo j.s 1) : 0 < j.K p := by
  rw [← j.K_zero]
  exact j.K_mono ⟨le_rfl,j.slt⟩ (Ioo_subset_Ico_self ha) ha.1

lemma t_zero : j.t j.s = 0 := by simp [t,j.K_zero]
lemma t_sq (ha : p ∈ Ico j.s 1) : j.t p^2 = 2*j.K p/j.v :=
  sq_sqrt (div_nonneg (mul_nonneg (by norm_num) (j.K_nn ha)) j.vp.le)
lemma tp (ha : p ∈ Ioo j.s 1) : 0 < j.t p :=
  sqrt_pos.mpr (div_pos (mul_pos (by norm_num) (j.K_pos ha)) j.vp)

lemma t_mono : StrictMonoOn j.t (Ico j.s 1) := by
  intro a ha b hb hab
  exact sqrt_lt_sqrt (div_nonneg (mul_nonneg (by norm_num) (j.K_nn ha)) j.vp.le)
    ((div_lt_div_iff_of_pos_right j.vp).mpr
      (mul_lt_mul_of_pos_left (j.K_mono ha hb hab) (by norm_num)))
lemma rate_pos (ha : p ∈ Ioo j.s 1) : 0 < j.rate p :=
  div_pos (j.hp ha) (mul_pos (j.sp.trans ha.1) (sub_pos.mpr ha.2))
lemma speed_pos (ha : p ∈ Ioo j.s 1) : 0 < j.speed p :=
  div_pos (j.rate_pos ha) (j.tp ha)
lemma t_cont (ha : p ∈ Ioo (0:ℝ) 1) : ContinuousAt j.t p :=
  ((continuousAt_const.mul (j.K_deriv ha).continuousAt).div_const j.v).sqrt
lemma t_deriv (ha : p ∈ Ioo j.s 1) : HasDerivAt j.t (j.speed p) p := by
  have he := j.K_deriv (j.inside (Ioo_subset_Ico_self ha))
  have hs := j.K_pos ha
  have hv := j.vp
  have ht := j.tp ha
  have hh := ((he.const_mul 2).div_const j.v).sqrt (by positivity)
  change HasDerivAt j.t (_ / (2*j.t p)) p at hh
  have h₀ := j.sp.trans ha.1
  have h₁ := sub_pos.mpr ha.2
  convert hh using 1
  unfold speed rate h
  field_simp

end Jump
end Zolotarev.Schulz
