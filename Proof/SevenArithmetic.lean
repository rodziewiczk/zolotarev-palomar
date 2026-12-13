module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
Directed fixed-point operations on nonnegative real numbers.
All computations use natural numbers and the kernel reduction rules.
-/

namespace Zolotarev.Seven.FP

open Real

def M : ℕ := 10000000000
noncomputable def val (a : ℕ) : ℝ := (a:ℝ) / M

lemma mn : 0 < M := by decide
lemma mp : (0:ℝ) < M := by exact_mod_cast mn
lemma nn (a : ℕ) : 0 ≤ val a := div_nonneg (by positivity) mp.le

def Up (x : ℝ) (a : ℕ) : Prop := 0 ≤ x ∧ x ≤ val a
def Dn (x : ℝ) (a : ℕ) : Prop := val a ≤ x

def dn (a b : ℕ) := a*b/M
def up (a b : ℕ) := a*b/M + 1
def inv (a : ℕ) := M*M/a + 1
def root (a : ℕ) := (a*M).sqrt + 1

variable {a b k : ℕ} {x y : ℝ}

theorem Up.mono (h : Up x a) (hy : 0 ≤ y) (hle : y ≤ x) : Up y a :=
  ⟨hy,hle.trans h.2⟩
theorem Dn.mono (h : Dn x a) (hle : x ≤ y) : Dn y a :=
  le_trans h hle

lemma cast_dn (a b : ℕ) : ((a/b*b:ℕ):ℝ) ≤ a := by
  exact_mod_cast Nat.div_mul_le_self a b

lemma cast_up (a : ℕ) (hb : 0 < b) : (a:ℝ) ≤ (((a/b+1)*b:ℕ):ℝ) := by
  exact_mod_cast (show a ≤ (a/b+1)*b by
    rw [add_mul,one_mul]
    exact (Nat.lt_div_mul_add hb).le)

lemma val_add (a b : ℕ) : val (a+b) = val a+val b := by
  simp [val,add_div]

theorem Up.add (h : Up x a) (g : Up y b) : Up (x+y) (a+b) :=
  ⟨add_nonneg h.1 g.1,by rw [val_add]; exact add_le_add h.2 g.2⟩

theorem Dn.add (h : Dn x a) (g : Dn y b) : Dn (x+y) (a+b) := by
  rw [Dn,val_add]
  exact add_le_add h g

theorem Up.sub (h : Up x a) (g : Dn y b) (hle : y ≤ x) : Up (x-y) (a-b) := by
  have he : val a ≤ val (a-b)+val b := by
    rw [← val_add,val,val]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show a ≤ a-b+b by omega)) mp.le
  exact ⟨sub_nonneg.mpr hle, by linarith only [he,h.2,show val b ≤ y from g]⟩

theorem Dn.sub (h : Dn x a) (g : Up y b) (hle : y ≤ x) : Dn (x-y) (a-b) := by
  by_cases hab : b ≤ a
  · have he : val (a-b) = val a-val b := by rw [val,Nat.cast_sub hab,sub_div]; rfl
    rw [Dn,he]
    exact sub_le_sub h g.2
  · simp only [Dn,val,Nat.sub_eq_zero_of_le (not_le.mp hab).le,Nat.cast_zero,zero_div]
    exact sub_nonneg.mpr hle

theorem Up.mul (h : Up x a) (g : Up y b) : Up (x*y) (up a b) := by
  refine ⟨mul_nonneg h.1 g.1,(mul_le_mul h.2 g.2 g.1 (nn a)).trans ?_⟩
  have hh := cast_up (a*b) mn
  rw [Nat.cast_mul,Nat.cast_mul] at hh
  have hm := mp
  unfold val up
  rw [Nat.cast_add,Nat.cast_one] at hh ⊢
  field_simp
  linarith

theorem Dn.mul (h : Dn x a) (g : Dn y b) : Dn (x*y) (dn a b) := by
  apply le_trans _ (mul_le_mul h g (nn b) ((nn a).trans h))
  have hh := cast_dn (a*b) M
  rw [Nat.cast_mul,Nat.cast_mul] at hh
  have hm := mp
  unfold val dn
  field_simp
  linarith

theorem Up.divNat (h : Up x a) (hk : 0 < k) : Up (x/k) (a/k+1) := by
  refine ⟨div_nonneg h.1 (by positivity),
    (div_le_div_of_nonneg_right h.2 (by positivity : 0 ≤ (k:ℝ))).trans ?_⟩
  have hh := cast_up a hk
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hh
  have hm := mp
  unfold val
  rw [Nat.cast_add,Nat.cast_one]
  field_simp
  linarith

theorem Dn.divNat (h : Dn x a) (hk : 0 < k) : Dn (x/k) (a/k) := by
  apply le_trans _ (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (k:ℝ)))
  have hh := cast_dn a k
  rw [Nat.cast_mul] at hh
  have hm := mp
  unfold val
  field_simp
  linarith

theorem Dn.inv (h : Dn x a) (ha : 0 < a) : Up (1/x) (inv a) := by
  have hh := cast_up (M*M) ha
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hh
  have hm := mp
  have hp : 0 < val a := div_pos (by positivity) hm
  refine ⟨one_div_nonneg.mpr (hp.le.trans h),(one_div_le_one_div_of_le hp h).trans ?_⟩
  unfold val FP.inv
  rw [Nat.cast_add,Nat.cast_one]
  field_simp
  linarith

lemma sqrt_of_le (h : x ≤ val a) : Up (√x) (root a) := by
  refine ⟨sqrt_nonneg _,sqrt_le_iff.mpr ⟨nn _,h.trans ?_⟩⟩
  have hh := (Nat.lt_succ_sqrt' (a*M)).le
  have he : (a:ℝ)*M ≤ (((a*M).sqrt:ℝ)+1)^2 := by exact_mod_cast hh
  have hm := mp
  unfold val root
  rw [Nat.cast_add,Nat.cast_one]
  field_simp
  linarith

theorem Up.sqrt (h : Up x a) : Up (√x) (root a) := sqrt_of_le h.2

lemma one_up : Up 1 M := by
  have hh := mp
  exact ⟨zero_le_one,(div_self hh.ne').symm.le⟩

lemma one_dn : Dn 1 M := (div_self mp.ne').le

def pwr (a : ℕ) : ℕ → ℕ
  | 0 => M
  | n+1 => up (pwr a n) a

theorem Up.pow (h : Up x a) (n : ℕ) : Up (x^n) (pwr a n) := by
  induction n with
  | zero => rw [pow_zero]; exact one_up
  | succ n ih => rw [pow_succ]; exact ih.mul h

def sqrs (a : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => let z := sqrs a n; up z z

theorem Up.sqrs (h : Up x a) (n : ℕ) : Up (x^(2^n:ℕ)) (sqrs a n) := by
  induction n with
  | zero => rw [pow_zero,pow_one]; exact h
  | succ n ih => rw [pow_succ,pow_mul,sq]; exact ih.mul ih

def decay (a : ℕ) := sqrs (inv (M+a/2048)) 11

theorem Dn.decay (h : Dn x a) : Up (Real.exp (-x)) (decay a) := by
  have ht := (one_dn.add (h.divNat (show 0 < 2048 by decide))).inv
    (by have := mn; omega)
  have he := (ht.sqrs 11)
  norm_num only [Nat.cast_ofNat] at he
  refine he.mono (exp_pos _).le ?_
  have h₁ : 0 ≤ x := (nn _).trans h
  have h₂ : 1 + x/2048 ≤ exp (x/2048) := by linarith [Real.add_one_le_exp (x/2048)]
  have he' : Real.exp (-x) = (1/Real.exp (x/2048))^(2^11:ℕ) := by
    rw [one_div,inv_pow,← Real.exp_nat_mul,Real.exp_neg]
    congr 2
    norm_num
    ring
  rw [he']
  exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by positivity) h₂) _


def recip (a : ℕ) := M*M/a

theorem Up.recip (h : Up x a) (hp : 0 < x) : Dn (1/x) (recip a) := by
  apply le_trans _ (one_div_le_one_div_of_le hp h.2)
  have he := hp.trans_le h.2
  have hh := cast_dn (M*M) a
  rw [Nat.cast_mul,Nat.cast_mul] at hh
  have hm := mp
  unfold val at he
  have ha : 0 < (a:ℝ) := by simpa using (lt_div_iff₀ hm).mp he
  unfold val FP.recip
  field_simp
  linarith

theorem Dn.sqrtSub (h : Dn x a) : Up (√(1-x)) (root (M-a)) := by
  apply sqrt_of_le
  have he : val M ≤ val (M-a)+val a := by
    rw [← val_add,val,val]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show M ≤ M-a+a by omega)) mp.le
  linarith only [one_up.2,he,show val a ≤ x from h]

theorem Dn.square (h : Dn x a) : Dn (x^2) (dn a a) := by rw [sq]; exact h.mul h

theorem Up.square (h : Up x a) : Up (x^2) (up a a) := by rw [sq]; exact h.mul h

theorem Up.mulNat (h : Up x a) (n : ℕ) : Up (n*x) (n*a) := by
  refine ⟨mul_nonneg (by positivity) h.1,?_⟩
  have hh := mul_le_mul_of_nonneg_left h.2 (by positivity : 0 ≤ (n:ℝ))
  rw [val,Nat.cast_mul,mul_div_assoc]
  exact hh

theorem Dn.mulNat (h : Dn x a) (n : ℕ) : Dn (n*x) (n*a) := by
  rw [Dn,val,Nat.cast_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end Zolotarev.Seven.FP
