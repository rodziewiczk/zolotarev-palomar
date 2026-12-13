module

public import Proof.BetaAmplitude
public import Proof.SevenLower

@[expose] public section

/-! Parameters of an interior binomial jump. Reflection is built into
the parameters, without a restriction on the sign of the skewness. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge

structure Jump where
  n : ℕ
  k : ℕ
  s : ℝ
  w : ℝ
  sp : 0 < s
  wp : 0 < w
  sum : s+w = 1
  mean : (n:ℝ)*s = k
  interior : k < n

namespace Jump
variable (j : Jump) {p x y : ℝ}

def v := j.s*j.w
def r := j.w-j.s
def m := j.n*j.v
def A := 1/2+j.r/6
def c := (1-j.v)/12
def B := normalScale*√j.m*bernoulliSumMass j.s j.n j.k
def flip : Jump where
  n := j.n
  k := j.n-j.k
  s := j.w
  w := j.s
  sp := j.wp
  wp := j.sp
  sum := (add_comm _ _).trans j.sum
  mean := by
    rw [Nat.cast_sub j.interior.le,← j.mean]
    linarith only [congrArg (fun z : ℝ => j.n*z) j.sum]
  interior := by
    have hn : 0 < j.n := lt_of_le_of_lt (Nat.zero_le _) j.interior
    have hk : 0 < j.k := Nat.cast_pos (α := ℝ) |>.mp (j.mean ▸ mul_pos (Nat.cast_pos.mpr hn) j.sp)
    exact Nat.sub_lt hn hk

lemma nn : 0 < j.n := lt_of_le_of_lt (Nat.zero_le _) j.interior
lemma nr : 0 < (j.n:ℝ) := Nat.cast_pos.mpr j.nn
lemma kn : 0 < j.k := Nat.cast_pos (α := ℝ) |>.mp (j.mean ▸ mul_pos j.nr j.sp)
lemma comp : 1-j.s = j.w := by linarith only [j.sum]
lemma slt : j.s < 1 := by linarith only [j.wp,j.sum]
lemma wlt : j.w < 1 := by linarith only [j.sp,j.sum]
lemma vp : 0 < j.v := mul_pos j.sp j.wp
lemma mp : 0 < j.m := mul_pos j.nr j.vp
lemma decomp : j.r^2+4*j.v = 1 := by
  unfold r v
  linarith only [congrArg (fun z : ℝ => z^2) j.sum]
lemma vc : j.v ≤ 1/4 := by linarith only [j.decomp,sq_nonneg j.r]
lemma cp : 0 < j.c := by unfold c;linarith only [j.vc]
lemma ce : j.c = (3+j.r^2)/48 := by unfold c;linarith only [j.decomp]
lemma c_bounds : j.c ∈ Icc (1/16:ℝ) (1/12) := by
  unfold c;constructor <;> linarith only [j.vc,j.vp]
lemma r_bounds : j.r ∈ Ioo (-1:ℝ) 1 := by
  unfold r;constructor <;> linarith only [j.wp,j.sp,j.sum]
lemma ms : j.s ≤ j.m := by
  have hh : 1 ≤ (j.n:ℝ)*j.w := by
    change 1 ≤ (j.flip.n:ℝ)*j.flip.s
    rw [j.flip.mean]
    exact_mod_cast j.flip.kn
  unfold m v
  linarith only [mul_le_mul_of_nonneg_right hh j.sp.le]
lemma mw : j.w ≤ j.m := by
  have hh : 1 ≤ (j.n:ℝ)*j.s := by rw [j.mean];exact_mod_cast j.kn
  unfold m v
  linarith only [mul_le_mul_of_nonneg_right hh j.wp.le]
lemma mf : 1/2 ≤ j.m := by linarith only [j.sum,j.ms,j.mw]
lemma mr : 1+j.r ≤ 2*j.m := by unfold r;linarith only [j.sum,j.mw]
lemma ml : 1-j.r ≤ 2*j.m := by unfold r;linarith only [j.sum,j.ms]

lemma mass_pos (hp : p ∈ Ioo (0:ℝ) 1) : 0 < bernoulliSumMass p j.n j.k := by
  have := Beta.Bias.choose_pos j.interior
  have := hp.1
  have := sub_pos.mpr hp.2
  unfold bernoulliSumMass
  positivity
lemma bp : 0 < j.B := mul_pos (mul_pos normalScale_pos (sqrt_pos.mpr j.mp)) (j.mass_pos ⟨j.sp,j.slt⟩)

def bias (h : 0 ≤ j.r) : Beta.Bias := ⟨j.s,j.w,j.sp,sub_nonneg.mp h,j.sum⟩

lemma flip_r : j.flip.r = -j.r := by simp [r,flip]
lemma flip_m : j.flip.m = j.m := by simp [m,v,flip,mul_comm]
lemma flip_v : j.flip.v = j.v := mul_comm _ _
lemma flip_c : j.flip.c = j.c := by rw [c,c,j.flip_v]
lemma flip_A : j.flip.A = 1-j.A := by rw [A,A,j.flip_r];ring

end Jump
end Zolotarev.Schulz
