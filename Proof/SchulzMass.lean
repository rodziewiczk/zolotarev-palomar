module

public import Proof.SchulzBarrier

@[expose] public section

/-! Exact derivatives of the binomial mass and CDF at the fixed jump. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}
open Filter

lemma mean_w : (j.n:ℝ)*j.w = ((j.n-j.k:ℕ):ℝ) := j.flip.mean
lemma step_choose : ((j.n-1).choose j.k : ℝ) = (j.n.choose j.k : ℝ)*j.w := by
  have he := Nat.choose_mul_succ_eq (j.n-1) j.k
  rw [Nat.sub_add_cancel j.nn] at he
  apply mul_right_cancel₀ j.nr.ne'
  rw [mul_assoc,mul_comm j.w,j.mean_w]
  exact_mod_cast he

lemma mass_tilt (hp : p ∈ Ioo (0:ℝ) 1) :
    j.mass p = j.mass j.s * exp (-j.n*j.K p) := by
  have hs := j.sp
  have hw := j.wp
  have h₀ := hp.1
  have h₁ := sub_pos.mpr hp.2
  have he : -(j.n:ℝ)*j.K p = j.k*log (p/j.s)+((j.n-j.k:ℕ):ℝ)*log ((1-p)/j.w) := by
    rw [← j.mean,← j.mean_w,K]
    ring
  unfold mass
  rw [he,exp_add,exp_nat_mul,exp_nat_mul,exp_log (by positivity),exp_log (by positivity),
    bernoulliSumMass,bernoulliSumMass,j.comp,div_pow,div_pow]
  field_simp

lemma mass_eq (hp : p ∈ Ico j.s 1) :
    j.mass p = j.mass j.s*exp (-(j.m*j.t p^2/2)) := by
  rw [j.mass_tilt (j.inside hp),j.t_sq hp,m]
  have := j.vp
  congr 2
  field_simp

lemma rate_identity (hp : p ∈ Ioo j.s 1) :
    j.speed p*j.m*j.t p = j.n*((p-j.s)/(p*(1-p))) := by
  have := j.tp hp
  have := j.vp
  rw [speed,rate,h,m]
  field_simp

lemma mass_deriv (hp : p ∈ Ioo j.s 1) :
    HasDerivAt j.mass (-(j.mass p * j.speed p * j.m * j.t p)) p := by
  have hh := j.inside (Ioo_subset_Ico_self hp)
  have he := (((j.K_deriv hh).const_mul (-(j.n:ℝ))).exp.const_mul (j.mass j.s))
  have hg := he.congr_of_eventuallyEq (f₁ := j.mass)
    (by filter_upwards [isOpen_Ioo.mem_nhds hh] with z hz using j.mass_tilt hz)
  convert hg using 1
  rw [j.mass_tilt hh]
  linear_combination -(j.mass j.s*exp (-j.n*j.K p))*j.rate_identity hp

lemma cdf_deriv (hp : p ∈ Ioo j.s 1) : HasDerivAt j.cdf
    (-(j.mass p * j.speed p * j.m * j.t p * (j.w+j.xi p))) p := by
  have h₀ := j.sp.trans hp.1
  have h₁ := sub_pos.mpr hp.2
  have h₂ := sub_pos.mpr hp.1
  have ht' : (p-j.s)*(j.w+j.xi p) = p*j.w := by
    rw [xi,h,one_div,inv_div,mul_add,mul_div_cancel₀ _ h₂.ne',v]
    ring
  convert hasDerivAt_sum_bernoulliSumMass j.interior p using 1
  · rfl
  rw [show j.mass p*j.speed p*j.m*j.t p = j.mass p*(j.speed p*j.m*j.t p) by ring,
    j.rate_identity hp,mass,bernoulliSumMass,j.step_choose,
    show j.n-j.k = j.n-1-j.k+1 by have := j.interior; omega,pow_succ]
  rw [mul_assoc _ ((j.n:ℝ)*_),mul_assoc (j.n:ℝ),div_mul_eq_mul_div,ht']
  field_simp

end Jump
end Zolotarev.Schulz
