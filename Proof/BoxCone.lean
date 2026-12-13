module

public import Proof.ConeEstimate
public import Proof.BoxRoof

@[expose] public section

/-! A single square root suffices for the nonlinear correction on a panel. -/
namespace Zolotarev.Projection
open Real Seven.FP

def slopeRoof (a z : ℕ) (I J : Box) : Roof :=
  let q := up J.absU J.absU
  let init := I.roof.add (.ratio q 0 (a+a))
  let r := ((Box.atN a).add (I.scale (.atN z))).absU
  let last := root (up r r + up z q)
  init.maxi (.ratio last a z)

def coneRoof (H I J Z : Box) :=
  slopeRoof (max 400000000 H.pl) (Z.ph+1) I J

variable {u x y Y : ℝ} {a z : ℕ} {I J H Z : Box}
lemma init_est (hx : Enc x I) (hy : Enc y J) (ha : 0 < a) (z : ℕ) :
    Below (x+y^2/(2*val a)) (slopeRoof a z I J) := by
  have he := ratio_bound (up J.absU J.absU) 0 (show 0 < a+a by omega)
  rw [val0,sub_zero,val_add,← two_mul] at he
  have hp := val_pos ha
  exact (hx.roof.add (he.mono (div_le_div_of_nonneg_right
    (by simpa using hy.magnitude.2.square.2) (by positivity)))).left _

lemma last_est (hx : Enc x I) (hy : Enc y J) (hz : 0 < z) (a : ℕ) :
    Below ((√((val a+val z*x)^2+val z*y^2)-val a)/val z) (slopeRoof a z I J) := by
  have hu := ((encAt a).add (hx.scale (encAt z) (nn z))).magnitude.2.square
  rw [sq_abs,mul_comm x (val z)] at hu
  have hv := hy.magnitude.2.square
  rw [sq_abs] at hv
  have hh := (hu.add ((show Up (val z) z from ⟨nn _,le_rfl⟩).mul hv)).sqrt
  exact ((ratio_bound _ a hz).mono (div_le_div_of_nonneg_right
    (sub_le_sub hh.2 (le_refl (val a))) (nn z))).right _

theorem cone_bound (hu : Enc u H) (hp : 0.04 ≤ u) (hx : Enc x I)
    (hy : Enc y J) (he : Enc Y Z) (hz : 0 ≤ Y) :
    √((u+Y*x)^2+Y*y^2) ≤ u+Y*(coneRoof H I J Z).value := by
  let a := max 400000000 H.pl
  let z := Z.ph+1
  have ha : 0 < a := lt_of_lt_of_le (by decide : 0 < 400000000) (le_max_left _ _)
  have he' : 0 < z := Nat.succ_pos _
  have hlu : val a ≤ u := by
    unfold a
    rcases max_choice (400000000 : ℕ) H.pl with h|h
    · rw [h];norm_num [val,M];linarith
    · rw [h];exact hu.low (by linarith)
  have hzu : Y ≤ val z := (he.high hz).2.trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) mp.le)
  exact cone_lift (val_pos ha) hlu (val_pos he') ⟨hz,hzu⟩
    (init_est hx hy ha z) (last_est hx hy he' a)

end Zolotarev.Projection
