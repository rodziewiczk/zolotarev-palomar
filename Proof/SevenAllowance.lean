module

public import Proof.SevenVerifiedRates
public import Proof.SevenAllowanceTable

@[expose] public section

/-!
The reflected integral depends on the matched law only through
the Bernoulli variance. This file connects it to the upper sums.
-/

noncomputable section
namespace Zolotarev.Seven.Direct

open MeasureTheory Set Real BerryEsseen Comparison Frequency FP Tariff Match
variable {s x D v y z : ℝ}

variable {i j N k m n : ℕ}

variable (d : ℕ)

def weight (v s : ℝ) :=
  ‖prawitzKernelK2 (1-s)‖ * (√(1 - v*aProfile s))^(sampleSize d)

def allowanceAt (v : ℝ) := ∫ s in half, weight d v s

lemma weight_eq (hv : 0 < v) : weight d v = aDensity d (1/√v) := by
  ext s
  rw [weight,aDensity,div_pow,sq_sqrt hv.le,one_pow,one_div,div_inv_eq_mul,mul_comm (aProfile s)]

lemma weight_int (hv : 0 < v) : IntegrableOn (weight d v) half :=
  by rw [weight_eq d hv]; exact a_int d _

lemma inside (hs : s ∈ half) (hv : v ≤ 1/4) : v*aProfile s ≤ 1 := by
  nlinarith only [profile_lt hs,mul_le_mul_of_nonneg_right hv (a_nonneg hs)]

lemma panel_ok (hv : v ≤ 1/4) (hm : Dn v m)
    (hn : 0 < N) (hg : N%25 = 0) (hk : k < N)
    (hs : s ∈ Ioo ((k:ℝ)/(↑(2*N:ℕ):ℝ)) (((k+1:ℕ):ℝ)/(↑(2*N:ℕ):ℝ))) :
    weight d v s ≤ val (panel d m N k) := by
  have hn' : 0 < (↑(2*N:ℕ):ℝ) := by positivity
  have hi : Dn s (k*M/(2*N)) := by
    apply le_trans _ hs.1.le
    have hh := cast_dn (k*M) (2*N)
    rw [Nat.cast_mul,Nat.cast_mul (m := k)] at hh
    unfold val
    have hm := mp
    field_simp
    linarith
  have hj : Up s ((k+1)*M/(2*N)+1) := by
    refine ⟨le_trans (by positivity) hs.1.le,hs.2.le.trans ?_⟩
    have hh := cast_up ((k+1)*M) (show 0<2*N by omega)
    rw [Nat.cast_mul,Nat.cast_mul (m := (k+1)*M/(2*N)+1),Nat.cast_add (m := (k+1)*M/(2*N)),Nat.cast_one] at hh
    unfold val
    have hm := mp
    rw [Nat.cast_add (m := (k+1)*M/(2*N)),Nat.cast_one]
    field_simp
    linarith
  have hu : s ∈ half := by
    refine ⟨lt_of_le_of_lt (by positivity) hs.1,hs.2.trans_le ?_⟩
    rw [div_le_iff₀ hn',Nat.cast_mul,Nat.cast_ofNat]
    linarith [show ((k+1:ℕ):ℝ) ≤ N by exact_mod_cast hk]
  have hl : decide (25*(k+1) ≤ 18*N) = true ↔ s ≤ 0.36 := by
    rw [decide_eq_true_iff]
    obtain ⟨ha,hb⟩ := hs
    rw [div_lt_iff₀ hn',Nat.cast_mul,Nat.cast_ofNat] at ha
    rw [lt_div_iff₀ hn',Nat.cast_mul,Nat.cast_ofNat] at hb
    constructor
    · intro hw
      have hh : (25:ℝ)*(↑(k+1:ℕ):ℝ) ≤ 18*N := by exact_mod_cast hw
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < N by positivity)
      linarith
    · intro hw
      by_contra ht
      have hh : 18*N ≤ 25*k := by omega
      have ha' : (18:ℝ)*N ≤ 25*k := by exact_mod_cast hh
      linarith only [ha,ha',mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) N)]
  have ha := (a_bounds hu hi hj hl).1
  exact ((bu hu hj).mul ((one_up.sub (hm.mul ha) (inside hu hv)).sqrt.pow (sampleSize d))).2

lemma allowance_bound (hv : v ∈ Ioc (0:ℝ) (1/4)) (hm : Dn v m)
    (hn : 0 < N) (hg : N%25 = 0) (hc : areaAt d m N ≤ n) :
    allowanceAt d v ≤ val n := by
  let f := panel d m N
  have hh : (N:ℝ) / (↑(2*N:ℕ):ℝ) = 1/2 := by
    push_cast
    field_simp
  have hi := weight_int d hv.1
  rw [half,← hh,← integrableOn_Ioc_iff_integrableOn_Ioo] at hi
  have ht := sum_tiles (w := f) (by omega : 0 < 2*N) hi
    (fun _ hk _ hs => panel_ok d hv.2 hm hn hg hk hs) (le_refl N)
  rw [hh,integral_Ioc_eq_integral_Ioo] at ht
  have ha : Up (val (addTiles f N)) (addTiles f N) := ⟨nn _,le_rfl⟩
  have hb := ha.divNat (by omega : 0 < 2*N)
  exact (ht.trans hb.2).trans (val_mono hc)

end Zolotarev.Seven.Direct
