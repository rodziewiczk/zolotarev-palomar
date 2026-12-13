module

public import Proof.IntegralTest

@[expose] public section

/-! Ranges of variance and scale for a row of parameter values. -/
namespace Zolotarev.Projection
open Real Set Seven.FP Central Bridge BerryEsseen
variable {n m k a b i j : ℕ} {u p v w x y L : ℝ} {mode : Bool} {I J W V : Box} {R S : Roof}

def Box.skew (I : Box) := Box.one.sub (I.mulN 2)
def Box.variance (I : Box) :=
  let v := (Box.one.sub I.skew.square).divN 4
  Box.pos (max 1300000000 v.pl) (min 2500000000 v.ph)

lemma valMax (a b : ℕ) : val (max a b) = max (val a) (val b) := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,max_eq_right]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) mp.le
  · rw [max_eq_left h,max_eq_left]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) mp.le

lemma Enc.skew (h : Enc p I) : Enc (1-2*p) I.skew := by
  have he := encOne.sub (h.mulN 2)
  rw [Nat.cast_ofNat] at he
  exact he

lemma Enc.variance (h : Enc p I) (he : v = p*(1-p)) (hv : v ∈ Icc (0.13:ℝ) (1/4)) :
    Enc v I.variance := by
  have hh := (encOne.sub h.skew.square).divN (show 0 < 4 by decide)
  rw [Nat.cast_ofNat,show (1-(1-2*p)^2)/4 = v by rw [he];ring] at hh
  have hp : 0 ≤ v := by linarith only [hv.1]
  apply encPos
  · rw [Dn,valMax]
    exact max_le (by norm_num [val,M];linarith only [hv.1]) (hh.low hp)
  · rw [Up,valMin]
    exact ⟨hp,le_min (by norm_num [val,M];linarith only [hv.2]) (hh.high hp).2⟩

lemma var_floor (I : Box) : 0.13 ≤ val I.variance.pl := by
  unfold Box.variance
  simp only [Box.pl,Box.pos,Nat.sub_zero,valMax]
  exact le_max_of_le_left (by norm_num [val,M])

def rootL (a : ℕ) := (a*M).sqrt
lemma rootL_le (h : Dn x a) : Dn (√x) (rootL a) := by
  apply le_trans _ (sqrt_le_sqrt h)
  apply le_sqrt_of_sq_le
  have hh : ((a*M).sqrt:ℝ)^2 ≤ (a:ℝ)*M := by exact_mod_cast Nat.sqrt_le' (a*M)
  have he := mp
  unfold val rootL
  field_simp
  linarith only [hh]

lemma rootL_pos (ha : 0 < a) : 0 < rootL a := by
  unfold rootL
  exact Nat.sqrt_pos.mpr (Nat.mul_pos ha mn)

def spreadBox (m k : ℕ) (V : Box) :=
  Box.pos (if k = 0 then 0 else recip (root (k*V.ph))) (inv (rootL (m*V.pl)))

lemma spread_enc (hm : 19 ≤ m) (hn : m ≤ n) (hk : k = 0 ∨ n ≤ k)
    (hv : Enc v V) (hp : 0.13 ≤ val V.pl) :
    Enc (width n v) (spreadBox m k V) := by
  have h₀ : 0.13 ≤ v := by
    have hh := hv.lo
    rw [Box.pl,valSub] at hp
    rcases le_total (val V.l-val V.b) 0 with h|h
    · rw [max_eq_right h] at hp
      linarith
    · rw [max_eq_left h] at hp
      linarith
  have hv' : 0 < v := by linarith
  have hw := width_pos (hm.trans hn) hv'
  have hn' : 0 < n := by omega
  have hl : 0 < V.pl := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,val0] at hp
    linarith
  apply encPos
  · split
    · rw [Dn,val0];exact hw.le
    · rename_i h
      have hh := (hv.high hv'.le).mulNat k
      have hh' := hh.mono (by positivity : 0 ≤ (n:ℝ)*v)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hk.resolve_left h)) hv'.le)
      exact hh'.sqrt.recip (by positivity)
  · have hh := ((hv.low hv'.le).mulNat m).mono
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hv'.le)
    exact (rootL_le hh).inv (rootL_pos (Nat.mul_pos (by omega) hl))

end Zolotarev.Projection
