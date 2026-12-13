module

public import Proof.BoxTrim

@[expose] public section

/-! One-sided signed bounds. Each is the difference of two natural
numbers divided by the common fixed-point scale. -/
namespace Zolotarev.Projection
open Real Seven.FP

structure Roof where
  p : ℕ
  q : ℕ

noncomputable def Roof.value (R : Roof) := val R.p - val R.q
def Box.roof (I : Box) : Roof := ⟨I.h,I.b⟩
def Roof.add (R S : Roof) : Roof := ⟨R.p+S.p,R.q+S.q⟩
def Roof.maxi (R S : Roof) : Roof := ⟨max (R.p+S.q) (S.p+R.q),R.q+S.q⟩
def Roof.ratio (a b k : ℕ) : Roof := ⟨a*M/k+1,b*M/k⟩
def Roof.prod (R : Roof) (I : Box) : Roof :=
  ⟨up (R.p-R.q) I.ph,dn (R.q-R.p) I.pl⟩
def Below (x : ℝ) (R : Roof) := x ≤ R.value

variable {x y : ℝ} {a b k : ℕ} {I J : Box} {R S : Roof}

lemma Enc.roof (h : Enc x I) : Below x I.roof := h.hi
lemma Below.mono (h : Below x R) (hy : y ≤ x) : Below y R := hy.trans h
lemma Below.add (h : Below x R) (g : Below y S) : Below (x+y) (R.add S) := by
  simp only [Below,Roof.value,Roof.add,val_add] at *
  linarith only [h,g]

lemma Below.left (h : Below x R) (S : Roof) : Below x (R.maxi S) := by
  have he : val (R.p+S.q) ≤ val (max (R.p+S.q) (S.p+R.q)) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) mp.le
  rw [val_add] at he
  simp only [Below,Roof.value,Roof.maxi,val_add] at *
  linarith only [h,he]

lemma Below.right (g : Below y S) (R : Roof) : Below y (R.maxi S) := by
  rw [show R.maxi S = S.maxi R by simp [Roof.maxi,max_comm,Nat.add_comm]]
  exact g.left _

lemma Below.prod (h : Below x R) (g : Enc y I) (hy : 0 ≤ y) : Below (x*y) (R.prod I) := by
  have hl : Dn (max (-R.value) 0) (R.q-R.p) := by
    rw [Dn,valSub,Roof.value,neg_sub]
  have hu : Up (max R.value 0) (R.p-R.q) := by
    rw [Up,valSub,Roof.value]
    exact ⟨le_max_right _ _,le_rfl⟩
  apply le_trans (mul_le_mul_of_nonneg_right (show x ≤ R.value from h) hy)
  rw [← posMinus R.value, sub_mul]
  exact sub_le_sub (hu.mul (g.high hy)).2 (hl.mul (g.low hy))

lemma val_pos (hk : 0 < k) : 0 < val k := div_pos (by positivity) mp

lemma ratio_bound (a b : ℕ) (hk : 0 < k) :
    Below ((val a-val b)/val k) (Roof.ratio a b k) := by
  rw [Below,Roof.value,Roof.ratio,sub_div]
  apply sub_le_sub
  · have hh := cast_up (a*M) hk
    rw [Nat.cast_mul,Nat.cast_mul] at hh
    have hm := mp
    unfold val
    field_simp
    linarith only [hh]
  · have hh := cast_dn (b*M) k
    rw [Nat.cast_mul,Nat.cast_mul] at hh
    have hm := mp
    unfold val
    field_simp
    linarith only [hh]

end Zolotarev.Projection
