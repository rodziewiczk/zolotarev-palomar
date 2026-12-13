module

public import Proof.SchulzQuadratic

@[expose] public section

/-! A single Bernstein identity in degrees (3,8). The basis weights
are unnormalized. Each nonzero coefficient is a positive definite
quadratic form in one and the displacement 8mx. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge

set_option maxHeartbeats 3200000 in
lemma master_identity (r x m : ℝ) :
    4608*master r x m = (1-r)^3*row0 x (8*m*x)+
      r*(1-r)^2*row1 x (8*m*x)+r^2*(1-r)*row2 x (8*m*x)+
      r^3*row3 x (8*m*x) := by
  unfold master row0 row1 row2 row3 Q reserved base centre liftTerm turn arc cross d h
  ring

theorem master_pos {r x : ℝ} (hr : r ∈ Ico (0:ℝ) 1) (hx : x ∈ Ico (0:ℝ) 1)
    (m : ℝ) : 0 < master r x m := by
  apply pos_of_mul_pos_right (a := (4608:ℝ)) _ (by norm_num)
  rw [master_identity]
  have h₀ := row0_pos hx (8*m*x)
  have h₁ := row1_pos hx (8*m*x)
  have h₂ := row2_pos hx (8*m*x)
  have h₃ := row3_pos hx (8*m*x)
  have ha := hr.1
  have hb := sub_pos.mpr hr.2
  positivity

end Zolotarev.Schulz
