module

public import Proof.SchulzTangent

@[expose] public section

/-! The two errors, scaled by the same positive factor. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}
open ProbabilityTheory Filter
open scoped Topology

def U (p : ℝ) := j.unit*j.cdf p - j.H (j.Y p)
def V (p : ℝ) := j.H (j.Y p) - j.unit*(j.cdf p-j.mass p)

lemma H_normal (p : ℝ) : j.H (j.t p) = j.unit*j.normal p := rfl
lemma tnn (p : ℝ) : 0 ≤ j.t p := sqrt_nonneg _
lemma cost_nn (p : ℝ) : 0 ≤ j.cost p :=
  div_nonneg (mul_nonneg j.mp.le (sq_nonneg _)) (by norm_num)
lemma scaled_mass (hp : p ∈ Ico j.s 1) :
    j.unit*j.mass p = j.B*exp (-j.cost p) := by
  rw [j.mass_eq hp,← mul_assoc]
  rfl

lemma scaled_right (hp : p ∈ Ico j.s 1) :
    j.U p*exp (j.cost p) ≤ j.B*j.top p + j.m*(j.Y p-j.t p) := by
  have he := mul_le_mul_of_nonneg_left (j.E_upper hp) j.unit_pos.le
  rw [← mul_assoc,j.scaled_mass hp] at he
  have hg := j.H_tangent (j.tnn p) (j.Ynn hp)
  rw [j.H_normal,fall] at hg
  have hi : j.U p ≤ (j.B*j.top p+j.m*(j.Y p-j.t p))*exp (-j.cost p) := by
    unfold U cost at *
    linarith only [he,hg]
  rw [exp_neg,← div_eq_mul_inv] at hi
  exact (le_div_iff₀ (exp_pos _)).mp hi

lemma top_pos (hp : p ∈ Ico j.s 1) : 0 < j.top p := by
  have he : 0 < j.mass p := j.mass_pos (j.inside hp)
  exact pos_of_mul_pos_right
    ((mul_pos he j.floor_pos).trans_le ((j.E_lower hp).trans (j.E_upper hp))) he.le

lemma U_lt (hp : p ∈ Ico j.s 1) {u : ℝ}
    (hu : j.top p < u*(1+j.c/j.m)*exp (j.cost p)+(j.m+j.c)*(j.t p-j.Y p)) :
    j.U p < u := by
  have hh : 0 < 1+j.c/j.m := add_pos zero_lt_one (div_pos j.cp j.mp)
  apply lt_of_mul_lt_mul_right _ (exp_pos (j.cost p)).le
  apply lt_of_mul_lt_mul_right _ hh.le
  have he := mul_le_mul_of_nonneg_right (j.scaled_right hp) hh.le
  have hi := mul_le_mul_of_nonneg_right j.height_le (j.top_pos hp).le
  have hc : j.m*(1+j.c/j.m) = j.m+j.c := by
    rw [mul_add,mul_one,mul_div_cancel₀ _ j.mp.ne']
  linarith only [he,hi,hu,congrArg (fun z => z*(j.Y p-j.t p)) hc]

lemma scaled_left (hp : p ∈ Ico j.s 1) :
    j.V p ≤ j.B*exp (-j.cost p)*(1-j.floor) + (j.H (j.Y p)-j.H (j.t p)) := by
  have he := mul_le_mul_of_nonneg_left (j.E_lower hp) j.unit_pos.le
  rw [← mul_assoc,j.scaled_mass hp] at he
  rw [V,j.H_normal]
  rw [← j.scaled_mass hp] at he ⊢
  linarith only [he]

end Jump
end Zolotarev.Schulz
