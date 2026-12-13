module

public import Proof.ShortPoints

@[expose] public section

/-! The two lower integrands and their counterparts on the last third
use the same enclosures for the kernel and the binary modulus. -/

noncomputable section
namespace Zolotarev.Short.Grid

open MeasureTheory Match Frequency Band Set Real BerryEsseen
open Seven.FP Seven.Tariff Seven.Comparison

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H s x a b : ℝ} {i j v w k N d : ℕ}


def lowValue (three : Bool) (a : ℝ) (μ : Measure ℝ) (H s : ℝ) :=
  if three then lowThree μ H s else lowPrice a (Fourier.k μ H s) (F μ s) (T μ s)

def highValue (three budget : Bool) (a : ℝ) (μ : Measure ℝ) (H s : ℝ) :=
  if three then highThree μ H s
  else if budget then allowance a (Fourier.k μ H s) (F μ s) (T μ s) (L μ s)
  else highPrice a (Fourier.k μ H s) (F μ s) (L μ s)

omit [IsProbabilityMeasure μ] in
lemma factor_ok {n m : ℕ} (ht : Up (a*T μ s) m) (hx : Up ‖F μ s‖ n) :
    Up (4*‖F μ s‖^3 + 6*‖F μ s‖^2*a*T μ s + 4*‖F μ s‖*(a*T μ s)^2 + (a*T μ s)^3)
      (lowFactor false n m) := by
  have he := ((((hx.pow 3).mulNat 4).add ((hx.square.mul ht).mulNat 6)).add
    ((hx.mul ht.square).mulNat 4)).add (ht.pow 3)
  norm_num only [Nat.cast_ofNat] at he
  convert he using 1
  · ring
  · rfl

omit [IsProbabilityMeasure μ] in
lemma low_aux {n m : ℕ} (hr : 0 ≤ r μ) (H : ℝ) (three : Bool)
    (hw : Up (r μ ^ 2) w) (ha : Up a d) (hc : three = true → a = 0.06)
    (hj : Up s j) (hf : Up ‖F μ s‖ n) (hk : Up (s*‖prawitzKernelK2 s‖) m) :
    Up (lowValue three a μ H s)
      (Seven.FP.up (Seven.FP.up m (perUnit w j)) (lowFactor three n (Seven.FP.up d (cubicT w j)))) := by
  have h₀ : Up (‖Fourier.k μ H s‖*T μ s) (Seven.FP.up m (perUnit w j)) := by
    rw [Fourier.k,norm_K,show ‖prawitzKernelK2 s‖*T μ s =
      s*‖prawitzKernelK2 s‖*((2*π*r μ)^3*s^2/6) by unfold T y; ring]
    exact hk.mul (scale_bound hr hw hj)
  have ht := ha.mul (t_bound hr hw hj)
  cases three
  · exact h₀.mul (factor_ok ht hf)
  · have h := ((hf.square.mulNat 3).add (ht.mulNat 3)).add ht.square
    norm_num only [Nat.cast_ofNat] at h
    rw [hc rfl] at h
    unfold lowValue lowThree cubic
    simp only [ite_true]
    rw [mul_assoc (3:ℝ) (0.06:ℝ)]
    exact h₀.mul h

lemma low_cell (hm : Standard μ) (H : ℝ) (three face : Bool)
    (hv : Dn (r μ ^ 2) v) (hw : Up (r μ ^ 2) w)
    (ha : Up a d) (hc : three = true → a = 0.06)
    (hs : s ∈ Ioo (0:ℝ) (2/3)) (hi : Dn s i) (hj : Up s j)
    (hs' : if face then s < 1/2 else 1/2 < s) :
    Up (lowValue three a μ H s) (lowCell three face v w d i j) := by
  cases face
  · simp only [Bool.false_eq_true,ite_false] at hs'
    have h : 1-s ∈ half := ⟨by linarith [hs.2],by linarith⟩
    have hh : s ≤ 1 := by linarith [hs.2]
    have hf := power_bound hm hv h (one_dn.sub hj hh) (one_up.sub hi hh) (reflected_cos s).symm
    have hk := bu h (one_up.sub hi hh)
    rw [sub_sub_cancel] at hk
    exact low_aux hm.r_pos.le H _ hw ha hc hj hf (hj.mul hk)
  · have h : s ∈ half := ⟨hs.1,by simpa only [ite_true] using hs'⟩
    exact low_aux hm.r_pos.le H _ hw ha hc hj (power_bound hm hv h hi hj rfl) (ku h hi hj)

lemma high_cell (hm : Standard μ) (H : ℝ) (three budget : Bool)
    (hv : Dn (r μ ^ 2) v) (hw : Up (r μ ^ 2) w) (ha : Up a d)
    (hs : s ∈ half) (hi : Dn s i) (hj : Up s j) :
    Up (highValue three budget a μ H (1-s)) (highCell three budget v w d i j) := by
  have hf := power_bound hm hv hs hi hj (reflected_cos s)
  have ht := t_bound hm.r_pos.le hw (one_up.sub hi (by linarith [hs.2]))
  have hl := l_bound hm.r_pos.le hw hs hi hj
  have hk : Up ‖Fourier.k μ H (1-s)‖ (bU j) := by rw [Fourier.k,norm_K]; exact bu hs hj
  have hh := (hf.square.mulNat 2).add (ha.mul hl)
  norm_num only [Nat.cast_ofNat] at hh
  cases three
  · cases budget
    · exact (hk.mul hl).mul hh
    · exact (hk.mul ht.square).mul hh
  · have hd : Up (3/2) 15000000000 := by norm_num [Up,val,M]
    exact hk.mul (hd.mul hl)

end Zolotarev.Short.Grid
