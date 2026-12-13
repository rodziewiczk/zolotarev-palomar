module

public import Proof.ArcMoments

@[expose] public section

/-! Scale by 140! · 3^140. The recurrence for 2 times the moment
divided by k! then needs only natural arithmetic. -/

noncomputable section
namespace Zolotarev.Arc

open MeasureTheory Set Real BerryEsseen Seven.Direct Seven.Comparison
open Seven.Direct.Grid

variable {s x : ℝ} {a k : ℕ}

set_option maxRecDepth 16384
set_option maxHeartbeats 600000

def common : ℕ := whole*3^140

def pos (full : Bool) (a k : ℕ) :=
  whole/(k+1).factorial * 3^(140-(a+(k+1))) *
    (if full then 0 else 2)^a * (if full then 6 else 4)^(k+1)

def neg (k : ℕ) := whole/(k+1).factorial * 3^140

def raw (full : Bool) : ℕ → ℕ → ℕ
  | 0,k => pos full 0 k - neg k
  | a+1,k => pos full (a+1) k + (a+1)*raw full a (k+1) - neg k

def momentN (full : Bool) (a k : ℕ) := raw full a k*k.factorial

variable (full : Bool)

lemma rem (h : k+1 ≤ 140) :
    whole/(k+1).factorial*(k+1).factorial = whole := by
  apply Nat.div_mul_cancel
  rw [whole_eq]
  exact Nat.factorial_dvd_factorial h

lemma bottom_aux (z w : ℕ) (hz : z*w=whole) :
    (↑(z*3^140:ℕ):ℝ)*(w:ℝ) = common := by
  rw [← Nat.cast_mul]
  exact congrArg Nat.cast (show z*3^140*w = whole*3^140 by rw [mul_right_comm,hz])

lemma bottom (h : k+1 ≤ 140) :
    (neg k:ℝ)*(k+1).factorial = common :=
  bottom_aux _ _ (rem h)

lemma normalize (c X Y : ℝ) (h : a+(k+1) ≤ 140) :
    c * 3^(140-(a+(k+1))) * (3*X)^a * (3*Y)^(k+1) =
    c * 3^140 * (X^a*Y^(k+1)) := by
  have he : (3:ℝ)^(140-(a+(k+1))) * (3^a*3^(k+1)) = (3:ℝ)^140 := by
    rw [← pow_add,← pow_add,Nat.sub_add_cancel h]
  rw [mul_pow,mul_pow,← he]
  ring

lemma integral_basis (c : ℕ) (h : a+(k+1) ≤ 140) :
    (↑(c * 3^(140-(a+(k+1))) * (if full then 0 else 2)^a * (if full then 6 else 4)^(k+1) : ℕ):ℝ) =
    (↑(c*3^140 : ℕ):ℝ)*mixed a (k+1) (endpoint full) := by
  have h₁ : (↑(if full then 0 else 2 : ℕ):ℝ) = 3*(2*(1-endpoint full)) := by
    cases full <;> norm_num [endpoint]
  have h₂ : (↑(if full then 6 else 4 : ℕ):ℝ) = 3*(2*endpoint full) := by
    cases full <;> norm_num [endpoint]
  simp only [mixed,Nat.cast_mul,Nat.cast_pow,h₁,h₂,Nat.cast_ofNat]
  exact normalize _ _ _ h

lemma top_aux (z w : ℕ) (hz : z*w=whole) (h : a+(k+1) ≤ 140) :
    (↑(z * 3^(140-(a+(k+1))) * (if full then 0 else 2)^a * (if full then 6 else 4)^(k+1) : ℕ):ℝ)*w = (common:ℝ)*mixed a (k+1) (endpoint full) := by
  have hw : z * 3^(140-(a+(k+1))) * (if full then 0 else 2)^a * (if full then 6 else 4)^(k+1) * w =
      whole * 3^(140-(a+(k+1))) * (if full then 0 else 2)^a * (if full then 6 else 4)^(k+1) := by
    rw [mul_right_comm _ _ w,mul_right_comm _ _ w,
        mul_right_comm _ _ w,hz]
  have sc := congrArg (fun z : ℕ => (z:ℝ)) hw
  change (↑(_ * w:ℕ):ℝ) = _ at sc
  rw [Nat.cast_mul] at sc
  refine sc.trans ?_
  exact integral_basis full whole h

lemma top (h : a+(k+1) ≤ 140) :
    (pos full a k:ℝ)*(k+1).factorial = (common:ℝ)*mixed a (k+1) (endpoint full) :=
  top_aux full _ _ (rem (by omega : k+1 ≤ 140)) h

lemma step {t : ℕ} (h : a+(k+1) ≤ 140)
    (ht : (t:ℝ)*(k+1).factorial = 2*common*a*moment full (a-1) (k+1)) :
    (↑(pos full a k + t - neg k : ℕ):ℝ)*k.factorial = 2*common*moment full a k := by
  have he : ((pos full a k:ℝ)+t-neg k)*(k+1).factorial =
      (k+1:ℝ)*(2*common*moment full a k) := by
    rw [sub_mul,add_mul,top full h,ht,bottom (by omega)]
    linear_combination -(common:ℝ)*parts full a k
  have hh : (0:ℝ) < (k+1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hn : neg k ≤ pos full a k + t := by
    have hu := moment_nn full a k
    have hv : 0 ≤ ((pos full a k:ℝ)+t-neg k)*(k+1).factorial := by rw [he]; positivity
    exact_mod_cast sub_nonneg.mp (nonneg_of_mul_nonneg_left hv hh)
  rw [Nat.cast_sub hn,Nat.cast_add]
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at he
  apply mul_left_cancel₀ (show (k+1:ℝ) ≠ 0 by positivity)
  linarith only [he]

lemma exact_moment (h : a+(k+1) ≤ 140) :
    (momentN full a k:ℝ) = 2*common*moment full a k := by
  induction a generalizing k with
  | zero =>
    rw [momentN,Nat.cast_mul,raw]
    simpa only [add_zero] using step full (t := 0) h (by simp)
  | succ a ih =>
    rw [momentN,Nat.cast_mul,raw]
    apply step full h
    have hh := ih (k := k+1) (by omega)
    rw [momentN,Nat.cast_mul] at hh
    rw [Nat.cast_mul,mul_assoc,hh,Nat.add_sub_cancel]
    ring

end Zolotarev.Arc
