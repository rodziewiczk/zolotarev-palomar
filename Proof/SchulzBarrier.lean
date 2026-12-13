module

public import Proof.SchulzCross

@[expose] public section

/-! No expansion at the singular point is necessary. A continuous upper
bound follows from the same cube-root inequality used for monotonicity. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}

def roof (p : ℝ) :=
  j.t p^3*(j.w-j.A-j.c*j.t p-j.corr (j.t p))+j.t p^2/j.root p

lemma roof_cont : ContinuousAt j.roof j.s := by
  have hh : j.s ∈ Ioo (0:ℝ) 1 := ⟨j.sp,j.slt⟩
  have ht := j.t_cont hh
  have hr := (j.root_deriv hh).continuousAt
  have hc : ContinuousAt (fun p => j.corr (j.t p)) j.s :=
    (j.corr_deriv _).continuousAt.comp ht
  exact ((ht.pow 3).mul ((continuousAt_const.sub
    (continuousAt_const.mul ht)).sub hc)).add ((ht.pow 2).div hr (j.root_pos hh).ne')

lemma barrier_le (hp : p ∈ Ioo j.s 1) : j.barrier p ≤ j.roof p := by
  have hr := j.root_pos (j.inside (Ioo_subset_Ico_self hp))
  have ht := j.tp hp
  have hh := j.hp hp
  have hi : j.t p^3*j.xi p ≤ j.t p^2/j.root p := by
    rw [xi]
    field_simp
    linarith only [j.radius_le hp]
  unfold barrier roof W G
  linarith only [hi,mul_nonneg (pow_pos ht 3).le (one_div_pos.mpr ht).le]

theorem G_upper (hp : p ∈ Ioo j.s 1) :
    j.G p ≤ j.A+j.c*j.t p+j.corr (j.t p) := by
  have hh := open_bound (f := j.barrier) (g := j.roof)
    (fun _ hx => (j.barrier_deriv hx).differentiableAt)
    (fun _ hx => j.barrier_sign hx) (fun _ hx => j.barrier_le hx) j.roof_cont
    (by simp [roof,j.t_zero]) hp
  have he := nonpos_of_mul_nonpos_right hh (pow_pos (j.tp hp) 3)
  unfold W at he
  linarith only [he]

end Jump
end Zolotarev.Schulz
