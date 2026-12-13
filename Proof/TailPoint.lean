module

public import Proof.TailArc
public import Proof.PolarPoint

@[expose] public section

/-! A compact tail estimate and a Gaussian polynomial for the discarded
frequencies. The latter also covers the part past the half-period. -/
noncomputable section
namespace Zolotarev.Projection
open Real Set
variable {v y p z : ℝ}
open Seven.Comparison BerryEsseen
open Seven.Direct (gen phaseAt)
variable {u s w : ℝ} {n : ℕ}

def radius (n : ℕ) (v : ℝ) := √((n:ℝ)*v)
def rim (n : ℕ) (v : ℝ) := √(1-2.8*v)^n
def cutoff (n : ℕ) (v : ℝ) := Ioc (2*radius n v) (π*radius n v)
def flatTail (n : ℕ) (v u : ℝ) := (cutoff n v).indicator (fun _ => 2*rim n v) u
def bellTail (w u : ℝ) := (0.21*u+w*(2*u+u^3)/24)*exp (-u^2/2)

lemma approx_high (hu : 3 ≤ u) (hy : 2 ≤ w*u) : ‖approx w u‖ ≤ bellTail w u := by
  have hh : 0 ≤ 2/(w*u) := div_nonneg (by norm_num) (by linarith)
  have he : 2/(w*u) ≤ 1 := (div_le_one (by linarith)).mpr hy
  have ht : 1/2 ≤ w*(2*u+u^3)/24 := by
    have hc : 11 ≤ 2+u^2 := by nlinarith
    linarith only [mul_le_mul hy hc (by norm_num) (by linarith : 0 ≤ w*u)]
  have ha : |2/(w*u)-w*(2*u+u^3)/24| ≤ w*(2*u+u^3)/24 := by
    rw [abs_le]
    constructor <;> linarith
  unfold approx
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity),abs_mul,abs_of_pos (exp_pos _),
    bellTail,← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le

lemma actual_high (he : v = p*(1-p)) (hv : 0 < v) (hs : s ∈ half)
    (hy : 2 ≤ 2*π*s) :
    ‖kernel n p s‖ + upper n v s ≤ 2*rim n v := by
  have hm := cos_two (y := 2*π*s) ⟨hy,by nlinarith only [pi_pos,hs.2]⟩
  have hk : ‖gen s p‖^n ≤ rim n v := by
    rw [gen_size he]
    apply pow_le_pow_left₀ (sqrt_nonneg _)
    apply sqrt_le_sqrt
    unfold factor
    linarith only [mul_le_mul_of_nonneg_left hm hv.le]
  have hu : √(1-v*aProfile s)^n ≤ rim n v := by
    apply pow_le_pow_left₀ (sqrt_nonneg _)
    apply sqrt_le_sqrt
    linarith only [mul_le_mul_of_nonneg_left (profile_high hs hy) hv.le]
  rw [kernel,upper,norm_mul,norm_pow,norm_mul,Seven.Direct.phase_norm,one_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hk (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hu (norm_nonneg _))).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (kernel_pair hs hy) (by unfold rim;positivity)

lemma radius_floor (hn : 19 ≤ n) (hv : 0.13 ≤ v) : 1.5 ≤ radius n v := by
  have hn' : 19 ≤ (n:ℝ) := by exact_mod_cast hn
  exact le_sqrt_of_sq_le (by nlinarith)

lemma exterior (hn : 19 ≤ n) (he : v = p*(1-p)) (hv : 0.13 ≤ v)
    (hw : w = width n v) (hy : 2*radius n v < u) :
    envelope n p v w u ≤ (flatTail n v u + bellTail w u)/(2*π) := by
  have hr := radius_floor hn hv
  have hr' : 0 < radius n v := by linarith
  have ht : 2 ≤ w*u := by
    change w = 1/radius n v at hw
    rw [hw,one_div,inv_mul_eq_div,le_div_iff₀ hr']
    exact hy.le
  let s := stepSize w*u
  have ha : 2*π*s = w*u := by unfold s stepSize;field_simp
  have hs : ‖half.indicator (kernel n p) s‖ + half.indicator (upper n v) s ≤ flatTail n v u := by
    by_cases h : s ∈ half
    · have hh : u ∈ cutoff n v := by
        refine ⟨hy,?_⟩
        have hu : w*u ≤ π := by nlinarith only [ha,h.2,pi_pos]
        change w = 1/radius n v at hw
        rwa [hw,one_div,inv_mul_eq_div,div_le_iff₀ hr'] at hu
      rw [flatTail,indicator_of_mem hh,indicator_of_mem h,indicator_of_mem h]
      exact actual_high he (by linarith) h (ha ▸ ht)
    · rw [indicator_of_notMem h,indicator_of_notMem h,norm_zero,add_zero]
      exact indicator_nonneg (by intro _ _;unfold rim;positivity) _
  apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ 2*π)
  change ‖half.indicator (kernel n p) s-approx w u‖ + half.indicator (upper n v) s ≤ _
  linarith only [hs,norm_sub_le (half.indicator (kernel n p) s) (approx w u),
    approx_high (by linarith : 3 ≤ u) ht]

end Zolotarev.Projection
