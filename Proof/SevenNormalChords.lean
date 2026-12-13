module

public import Proof.SevenNormalChange

@[expose] public section

/-! Uniform interpolation costs for the two parameters of the normal term. -/

noncomputable section
namespace Zolotarev.Seven.Direct

open MeasureTheory Set Real BerryEsseen Comparison Phase Match Filter Bridge
open scoped Topology
variable {s x y r t : ℝ}

variable (m : Model)
variable {p : ℝ}

lemma accel_bound (hp : p ∈ band) (t : ℝ) :
    accel m p t ≤ 78+36*|argument m p t| := by
  obtain ⟨hl,_,hd,hq,hf⟩ := band_bounds m hp
  have ht := band_time m hp
  have h₁ := mul_le_mul (show 2*m.n*freq m p ≤ 2*13 by linarith) hd (abs_nonneg _) (by norm_num)
  have he : m.n/variance m p+3*drift m p^2 ≤ 36 := by
    nlinarith only [hq,sq_abs (drift m p),pow_le_pow_left₀ (abs_nonneg _) hd 2]
  have h₂ := mul_le_mul_of_nonneg_right he (abs_nonneg (argument m p t))
  rw [accel]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (le_abs_self (drift m p)) (by positivity : 0 ≤ 2*m.n*freq m p),
    mul_le_mul_of_nonneg_left (le_abs_self (argument m p t)) (by positivity : 0 ≤ m.n/variance m p+3*drift m p^2)]

lemma speed_bound (hp : p ∈ band) (t : ℝ) :
    speed m p t ^ 2 ≤ 338+18*argument m p t^2 := by
  obtain ⟨hl,_,hd,_,hu⟩ := band_bounds m hp
  have he : drift m p ^ 2 ≤ 9 := by
    nlinarith only [sq_abs (drift m p),pow_le_pow_left₀ (abs_nonneg _) hd 2]
  have hf : ((m.n:ℝ)*freq m p)^2 ≤ 169 := by nlinarith [show 0 ≤ (m.n:ℝ)*freq m p by positivity]
  rw [speed]
  nlinarith only [hf,mul_le_mul_of_nonneg_right he (sq_nonneg (argument m p t)),
    sq_nonneg ((m.n:ℝ)*freq m p - drift m p * argument m p t)]

lemma density_caps (x : ℝ) :
    |x| *phi x ≤ 0.3 ∧ |x|^3*phi x ≤ 0.8 := by
  have he := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ x^2/2)
  have h₁ : 4*|x| ≤ 3*exp (x^2/2) := by
    linarith only [he,sq_nonneg (3*|x|-4),sq_abs x,sq_nonneg (x^2/2)]
  have h₃ : |x|^3 ≤ 2*exp (x^2/2) := by
    rw [show |x|^3 = |x| *x^2 by rw [← sq_abs x]; ring_nf]
    linarith only [he,sq_nonneg (x^2-2*|x|),sq_abs x]
  have hs := mul_le_mul_of_nonneg_left normalScale_window.1 (exp_pos (x^2/2)).le
  have := normalScale_pos
  rw [phi,exp_neg]
  constructor <;> field_simp <;> linarith only [hs,h₁,h₃,exp_pos (x^2/2)]

lemma normal_curvature (hp : p ∈ band) (t : ℝ) :
    (accel m p t - argument m p t*(speed m p t)^2)*phi (argument m p t) ≤ 160 := by
  let x := argument m p t
  have hh : accel m p t - x*speed m p t^2 ≤ 78 + 374*|x| + 18*|x|^3 := by
    have hu := mul_le_mul_of_nonneg_left (speed_bound m hp t) (abs_nonneg x)
    change |x| * _ ≤ |x| * (338+18*x^2) at hu
    have ha := accel_bound m hp t
    change accel m p t ≤ 78+36*|x| at ha
    nlinarith only [ha,hu,mul_le_mul_of_nonneg_right (neg_le_abs x) (sq_nonneg (speed m p t)),
      congrArg (fun y : ℝ => |x| * y) (sq_abs x)]
  have h0 := (phi_caps x).1
  obtain ⟨h1,h3⟩ := density_caps x
  exact (mul_le_mul_of_nonneg_right hh (phi_pos x).le).trans (by linarith only [h0,h1,h3])

theorem normal_p (t : ℝ) : Chord band (fun p => -normalAt m p t) 80 := by
  exact varied_phi (f := fun u => argument m u t)
    (g := fun u => speed m u t) (h := fun u => accel m u t)
    (convex_Icc _ _) (by norm_num) (fun _ hp => arg_diff m hp t)
    (fun _ hp => speed_diff m hp t) (fun _ hp => by linarith only [normal_curvature m hp t])

theorem normal_t (hp : p ∈ band) : Chord univ (fun t => -normalAt m p t) 0.5 := by
  refine varied_phi (f := argument m p) (g := fun _ => freq m p) (h := fun _ => 0)
    convex_univ (by norm_num) ?_ (fun u _ => hasDerivAt_const _ _) ?_
  · intro u _
    exact ((hasDerivAt_id' u).sub_const (m.n*p)).div_const _
  · intro u _
    obtain ⟨hl,hu,_⟩ := band_bounds m hp
    have hh := (density_caps (argument m p u)).1
    have hd := mul_le_mul hh (pow_le_pow_left₀ hl.le hu 2) (sq_nonneg _) (by norm_num)
    have he := mul_le_mul_of_nonneg_right (neg_le_abs (argument m p u))
      (mul_nonneg (sq_nonneg (freq m p)) (phi_pos (argument m p u)).le)
    linarith only [he,hd]

end Zolotarev.Seven.Direct
