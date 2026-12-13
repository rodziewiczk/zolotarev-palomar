module

public import Proof.SevenProfile

@[expose] public section

/-!
Enclosures of the scalar integrands on one panel. The factor s
is transferred from the Taylor remainder to the singular kernel.
-/

noncomputable section
namespace Zolotarev.Seven.Grid

open MeasureTheory Set Real Smoothing Frequency FP

variable {k l r x y : ℕ} {b s : ℝ}

lemma cubic_le (hy : Up s y) : Up (cubic s) (cubicHi y) :=
  ((show Up 1.048 10480000000 by norm_num [Up,val,M]).mul hy).add
    ((show Up 1.18 11800000000 by norm_num [Up,val,M]).mul (hy.pow 3))

lemma norm_le (hy : Up s y) : Up (√(1+cubic s^2)) (normHi y) :=
  (one_up.add (cubic_le hy).square).sqrt

lemma pole_le (hx : Dn s x) (hy : Up s y) (hs : s ∈ Ioo 0 τ) :
    Up (poleCap s) (poleHi x y) := by
  have hh := hs.2.le.trans split_mem.2
  have hw : 1.046*(1-s)*s^2 ≤ 0.31848 := by
    have hu := mul_le_mul_of_nonneg_right (show 1-s ≤ 1 by linarith [hs.1]) (sq_nonneg s)
    have ht := pow_le_pow_left₀ hs.1.le hs.2.le 2
    rw [τ] at ht
    linarith
  have hl := ((show Dn 1.046 10460000000 by norm_num [Dn,val,M]).mul
    (one_dn.sub hy hh)).mul hx.square
  have hd := (show Up 0.31848 3184800000 by norm_num [Up,val,M]).sub hl hw
  exact ((hy.mul (one_up.sub hx hh)).square.add hd.square).sqrt

lemma gaussian_le (hr : Up b r) (hx : Dn s x) :
    Up (gaussian b s) (decay (dn (dn (spLo r) x) (dn (spLo r) x)/2)) := by
  rw [gaussian,neg_div]
  simpa only [Nat.cast_ofNat] using (((scale_ge hr).mul hx).square.divNat
    (show 0<2 by decide)).decay

lemma series_up (k : ℕ) {f g : ℝ} {a d : ℕ} (hf : Up f a) (hg : Up g d) (n : ℕ) :
    Up (∑ j ∈ Finset.range n, f^j*g^(k-1-j)) (sumHi k a d n) := by
  induction n with
  | zero => simp [Up,val,sumHi]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact ih.add ((hf.pow n).mul (hg.pow _))

lemma low_le (hl : Dn b l) (hr : Up b r) (hx : Dn s x) (hy : Up s y) (hs : s ∈ Ioo 0 τ) :
    lo k b s ≤ val (first k l r x y) := by
  have hh := hs.2.le.trans split_mem.2
  have hu := cap_le hr (prof_ge hx hy (by linarith [hs.2,show τ=3/8 from rfl]))
  have hg := gaussian_le hr hx
  have hc := scale_le hl
  have hk := (pole_le hx hy hs).mono (mul_nonneg hs.1.le (norm_nonneg _)) (lowK hs)
  have he := ((hc.pow 3).mul hy.square).mul
    ((hr.divNat (show 0 < 6 by decide)).add ((hc.mul hy).divNat (show 0 < 8 by decide)))
  have ht := (hk.mul he).mul (series_up k hu hg k)
  have hn := ((one_up.sub hx hh).mul (norm_le hy)).mono (norm_nonneg _) (normalK hs)
  have hv := (ht.add (hn.mul (hg.pow k))).2
  norm_num only [Nat.cast_ofNat] at hv
  apply le_trans _ hv
  rw [lo,cost]
  exact le_of_eq (by ring)

lemma high_le (hr : Up b r) (hx : Dn s x) (hy : Up s y) (hs : s ∈ Ioo τ 1)
    (line : Bool) (hc : line = true ↔ 6*s ≤ 4) :
    hi k b s ≤ val (second k r x y line) := by
  have hv := one_up.sub hx hs.2.le
  have hk := (hv.mul (norm_le hv)).mono (norm_nonneg _) (highK hs)
  have hu : Dn (largeProfile (6*s)) (if line then profLo x y else arcLo x y) := by
    split
    next h => exact prof_ge hx hy (hc.mp h)
    next h => exact arc_ge hx hy (not_le.mp (mt hc.mpr h)) hs.2.le
  exact (hk.mul ((cap_le hr hu).pow k)).2

end Zolotarev.Seven.Grid
