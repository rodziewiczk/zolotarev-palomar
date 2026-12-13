module

public import Proof.ArcKernel

@[expose] public section

/-! Add the two contributions before evaluating the polynomial. This
keeps one evaluation per shift, with the original Taylor degree. -/

noncomputable section
namespace Zolotarev.Arc

open MeasureTheory Set Real BerryEsseen Seven.Direct Seven.Comparison
open Seven.Direct.Grid

variable {s x : ℝ} {a k : ℕ}

open Seven.Tariff

set_option maxRecDepth 8192
def ratio : ℕ := 3^140
def normN : ℕ := momScale*ratio

def cosN (full : Bool) (k : ℕ) :=
  (cmN k*ratio+momentN full 1 k)*10^12

def sinN (full : Bool) (k : ℕ) :=
  smN k*ratio + addTiles (fun i => coeff i*momentN full (2*i+2) (k+1)) 12

def cosM (full : Bool) (k : ℕ) := cm k + even full k
def sinM (full : Bool) (k : ℕ) := sm k + odd full (k+1)

lemma common_eq : (common:ℝ) = (whole:ℝ)*ratio := by
  exact Nat.cast_mul _ _

lemma norm_eq : (normN:ℝ) = 4*(common:ℝ)*10^12 := by
  rw [normN,Nat.cast_mul,mom_eq,common_eq]
  ring

variable (full : Bool)

lemma cos_exact (hk : k ≤ 110) :
    (cosN full k:ℝ) = (normN:ℝ)*cosM full k := by
  rw [cosN,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,
    cm_exact (by omega),exact_moment full (by omega),norm_eq,cosM,even,
    show (↑(10^12:ℕ):ℝ) = 10^12 by norm_num,common_eq]
  ring

lemma odd_exact (hk : k ≤ 110) :
    (addTiles (fun i => coeff i*momentN full (2*i+2) (k+1)) 12:ℝ) =
      (normN:ℝ)*odd full (k+1) := by
  rw [cast_tiles,odd,norm_eq,← mul_div_assoc,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [Nat.cast_mul,exact_moment full (by omega)]
  ring

lemma sin_exact (hk : k < 56) :
    (sinN full (2*k):ℝ) = (normN:ℝ)*sinM full (2*k) := by
  rw [sinN,Nat.cast_add,Nat.cast_mul,sm_exact hk,odd_exact full (by omega),sinM]
  rw [normN,Nat.cast_mul]
  ring

def combined (full : Bool) (x : ℝ) :=
  0.5000015 + ∑ k ∈ Finset.range 56,
    (cs k (beta*x)*cosM full (2*k) + sn k (beta*x)*sinM full (2*k))

lemma combined_eq (x : ℝ) :
    combined full x = polyW x + poly full x + 0.0000005 := by
  have he : (∑ k ∈ Finset.range 56, (cs k (beta*x)*cosM full (2*k) +
      sn k (beta*x)*sinM full (2*k))) =
      (∑ k ∈ Finset.range 56, (cs k (beta*x)*cm (2*k)+sn k (beta*x)*sm (2*k))) +
        poly full x := by
    rw [poly,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold cosM sinM
    ring
  rw [combined,he,polyW]
  ring

end Zolotarev.Arc
