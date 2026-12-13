module

public import Proof.BoxCentral
public import Proof.BoxDirect

@[expose] public section

/-! A panel for either the signed correction or the whole vector. -/
namespace Zolotarev.Projection
open Real Seven.FP Set
variable {v y z X d Y : ℝ} {I J A B : Box} {P : Point}
variable {u p w : ℝ} {U W : Box} {mode : Bool}

def mainRoof (mode : Bool) (J W U : Box) : Roof :=
  let X := U.square
  let T := U.times W
  let Y := T.upto (2*M)
  let Z := Y.square
  let F := frame J.square J X Y
  let E := (X.divN 2).wave.e
  if mode then (F.correction J X Z).prod (X.times E)
  else (F.direct J X Z).prod E

def panelRoof (mode : Bool) (J W U : Box) : Roof :=
  let T := U.times W
  if 2*M < T.pl then ⟨0,0⟩
  else if T.ph ≤ 2*M then mainRoof mode J W U
  else (mainRoof mode J W U).maxi ⟨0,0⟩

def rowSum (f : ℕ → Roof) : ℕ → Roof
  | 0 => ⟨0,0⟩
  | k+1 => (rowSum f k).add (f k)

def panelRange (l r N i : ℕ) :=
  Box.pos (l*M+(r-l)*i*M/N) (l*M+(r-l)*(i+1)*M/N+1)

def rowRoof (mode : Bool) (J W : Box) (l r N : ℕ) :=
  rowSum (fun i => panelRoof mode J W (panelRange l r N i)) N

lemma shade (hu : Enc u U) :
    Enc (exp (-u^2/2)) (U.square.divN 2).wave.e := by
  have he := hu.square.divN (show 0 < 2 by decide)
  rw [Nat.cast_ofNat] at he
  rw [neg_div]
  exact (he.wave (by linarith only [sq_nonneg u])).rad

lemma multTwo : val (2*M) = 2 := by norm_num [val,M]
lemma inner_angle (hu : Enc u U) (hw : Enc w W) (hp : 0 ≤ u) (hq : 0 ≤ w)
    (hy : w*u ≤ 2) : Enc (w*u) ((U.times W).upto (2*M)) := by
  rw [mul_comm] at hy ⊢
  exact (hu.times hw hp hq).upto ⟨by positivity,by rwa [multTwo]⟩

end Zolotarev.Projection
