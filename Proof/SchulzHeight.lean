module

public import Proof.SchulzJump

@[expose] public section

/-! The factorial remainder pays for a full linear correction by two
terms of the exponential series. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}

lemma flip_mass (n k : ℕ) (hk : k ≤ n) (p : ℝ) :
    bernoulliSumMass (1-p) n (n-k) = bernoulliSumMass p n k := by
  rw [bernoulliSumMass,bernoulliSumMass,Nat.choose_symm hk,Nat.sub_sub_self hk,sub_sub_cancel]
  ring

lemma flip_B : j.flip.B = j.B := by
  have hh : bernoulliSumMass j.flip.s j.flip.n j.flip.k = bernoulliSumMass j.s j.n j.k := by
    change bernoulliSumMass j.w j.n (j.n-j.k) = _
    rw [← j.comp,flip_mass _ _ j.interior.le]
  rw [B,j.flip_m,hh]
  rfl

lemma log_right (h : 0 ≤ j.r) :
    log j.B ≤ -(j.c/j.m) + (1-3*j.v)/(360*j.m^3) := by
  have he := ((j.bias h).log_amp j.interior j.mean).2
  change log j.B ≤ -((1/j.v-1)/12)/j.n+(1/j.s^3+1/j.w^3)/(360*(j.n:ℝ)^3) at he
  apply he.trans
  apply le_of_eq
  have := j.sp
  have := j.wp
  have := j.nr
  unfold c m v
  field_simp
  have hc : j.s^3+j.w^3 = 1-3*j.s*j.w := by
    linarith only [congrArg (fun z : ℝ => z^3) j.sum,
      congrArg (fun z : ℝ => z*j.s*j.w) j.sum]
  linarith only [hc]

lemma log_B : log j.B ≤ -(j.c/j.m) + (1-3*j.v)/(360*j.m^3) := by
  rcases le_total 0 j.r with h|h
  · exact j.log_right h
  have ht := j.flip.log_right (by rw [j.flip_r]; linarith)
  rwa [j.flip_B,j.flip_c,j.flip_m,j.flip_v] at ht

lemma cubic_cost : 1-3*j.v ≤ j.m*(1-j.v)^2 := by
  have hh : j.s^3+j.w^3 = 1-3*j.v := by
    unfold v
    linarith only [congrArg (fun z : ℝ => z^3) j.sum,
      congrArg (fun z : ℝ => z*j.s*j.w) j.sum]
  have he : j.s^2+j.w^2 ≤ (1-j.v)^2 := by
    have hg := sq_nonneg j.v
    unfold v at *
    linarith only [hg,congrArg (fun z : ℝ => z^2) j.sum]
  linarith only [hh,mul_le_mul_of_nonneg_left he j.mp.le,
    mul_le_mul_of_nonneg_left j.ms (sq_nonneg j.s),mul_le_mul_of_nonneg_left j.mw (sq_nonneg j.w)]

lemma height_loss : j.c/j.m - 2/5*(j.c/j.m)^2 ≤ -log j.B := by
  have hh : (1-3*j.v)/(360*j.m^3) ≤ 2/5*(j.c/j.m)^2 := by
    have := j.mp
    unfold c
    field_simp
    linarith only [j.cubic_cost]
  linarith only [hh,j.log_B]

end Jump
end Zolotarev.Schulz
