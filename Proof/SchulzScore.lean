module

public import Proof.SchulzFirst
public import Proof.SchulzCritical

@[expose] public section

/-! Signed normalized scores at the actual atoms. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
variable {n k : ℕ} {p : ℝ}

def b (p : ℝ) := p^2+(1-p)^2
def σ (n : ℕ) (p : ℝ) := √((n:ℝ)*(p*(1-p)))
def partialMass (n k : ℕ) (p : ℝ) := ∑ i ∈ Finset.range k, bernoulliSumMass p n i
def Z (n k : ℕ) (p : ℝ) :=
  σ n p/b p*(partialMass n (k+1) p-gaussianCDF (bernoulliSumAtom p n k))

lemma b_ge (p : ℝ) : 1/2 ≤ b p := by unfold b;linarith only [sq_nonneg (2*p-1)]
lemma b_pos (p : ℝ) : 0 < b p := by linarith only [b_ge p]
lemma b_flip (p : ℝ) : b (1-p) = b p := by simp [b,add_comm]
lemma b_skew (p : ℝ) : 2*b p = 1+Jump.skew p^2 := by unfold b Jump.skew;ring
lemma b_ratio (p : ℝ) : p/b p ≤ 11/9 := by
  rw [div_le_iff₀ (b_pos p),b]
  linarith only [sq_nonneg (44*p-31)]

lemma σpos (hn : 0 < n) (hp : p ∈ Ioo (0:ℝ) 1) : 0 < σ n p :=
  sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) (mul_one_sub_pos_of_mem_Ioo hp))
lemma σsq (hn : 0 < n) (hp : p ∈ Ioo (0:ℝ) 1) : σ n p^2 = n*(p*(1-p)) :=
  sq_sqrt (mul_pos (Nat.cast_pos.mpr hn) (mul_one_sub_pos_of_mem_Ioo hp)).le
lemma σflip (n : ℕ) (p : ℝ) : σ n (1-p) = σ n p := by simp [σ,mul_comm]
lemma flip_mem (hp : p ∈ Ioo (0:ℝ) 1) : 1-p ∈ Ioo (0:ℝ) 1 :=
  ⟨sub_pos.mpr hp.2,by linarith only [hp.1]⟩
lemma atom_flip (hk : k ≤ n) (p : ℝ) :
    bernoulliSumAtom (1-p) n (n-k) = -bernoulliSumAtom p n k := by
  change (((n-k:ℕ):ℝ)-n*(1-p))/σ n (1-p) = -(((k:ℝ)-n*p)/σ n p)
  rw [σflip,Nat.cast_sub hk]
  ring

lemma Z_flip (hk : k ≤ n) (p : ℝ) :
    Z n (n-k) (1-p) = σ n p/b p*(gaussianCDF (bernoulliSumAtom p n k)-partialMass n k p) := by
  rw [Z,σflip,b_flip,atom_flip hk,gaussianCDF_neg]
  congr 1
  unfold partialMass
  linarith only [Jump.reflect_sum hk p]

lemma esseen_gt : 11/27 < esseenConstant := by
  apply lt_of_mul_lt_mul_left _ normalScale_pos.le
  rw [← κscale,κ]
  have hs : (79:ℝ)/25 ≤ √10 := le_sqrt_of_sq_le (by norm_num)
  linarith only [hs,normalScale_window.2]
lemma esseen_pos : 0 < esseenConstant := by linarith only [esseen_gt]

lemma edge_le {t u : ℝ} (hu : t*u ≤ 1/3)
    {q : ℝ} (hq : 0 < q) (hb : b q = b p) (he : σ n p = q*t) :
    σ n p/b p*u < esseenConstant := by
  have hh := mul_le_mul_of_nonneg_left hu (div_pos hq (b_pos q)).le
  rw [he,← hb,show q*t/b q*u = q/b q*(t*u) by ring]
  apply lt_of_le_of_lt _ esseen_gt
  linarith only [hh,b_ratio q]

end Zolotarev.Schulz
