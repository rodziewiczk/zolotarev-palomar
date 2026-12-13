module

public import Proof.SchulzSaving

@[expose] public section

/-! Reflection and the initial condition for the lower comparison. -/
noncomputable section
namespace Zolotarev.Schulz
open Real Set BerryEsseen Bridge
namespace Jump
variable (j : Jump) {p x y : ℝ}

def cdf (p : ℝ) := ∑ i ∈ Finset.range (j.k+1), bernoulliSumMass p j.n i
def mass (p : ℝ) := bernoulliSumMass p j.n j.k
def floor := min j.A (1/2)

lemma reflect_sum {n k : ℕ} (hk : k ≤ n) (p : ℝ) :
    (∑ i ∈ Finset.range k, bernoulliSumMass p n i) +
      (∑ i ∈ Finset.range (n-k+1), bernoulliSumMass (1-p) n i) = 1 := by
  have he := Finset.sum_range_add (bernoulliSumMass p n) k (n-k+1)
  rw [show k+(n-k+1) = n+1 by omega,sum_bernoulliSumMass] at he
  rw [← Finset.sum_range_reflect (bernoulliSumMass (1-p) n)]
  apply Eq.trans _ he.symm
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hh := Finset.mem_range.mp hi
  rw [show n-k+1-1-i = n-(k+i) by omega,flip_mass _ _ (by omega)]

lemma cdf_flip (p : ℝ) : j.cdf p + j.flip.cdf (1-p) = 1+j.mass p := by
  change (∑ i ∈ Finset.range (j.k+1), bernoulliSumMass p j.n i) +
    (∑ i ∈ Finset.range (j.n-j.k+1), bernoulliSumMass (1-p) j.n i) =
    1+bernoulliSumMass p j.n j.k
  rw [Finset.sum_range_succ]
  linarith only [reflect_sum j.interior.le p]

lemma mass_flip (p : ℝ) : j.flip.mass (1-p) = j.mass p := flip_mass _ _ j.interior.le p

lemma cdf_center_pos (h : 0 ≤ j.r) :
    j.cdf j.s - 1/2 ∈ Icc (j.mass j.s*(1/2)) (j.mass j.s*j.A) := by
  have hh := (j.bias h).central_cdf j.interior j.mean
  refine ⟨le_trans ?_ hh.1,hh.2⟩
  apply mul_le_mul_of_nonneg_left _ (j.mass_pos ⟨j.sp,j.slt⟩).le
  rw [Beta.Bias.loss_eq]
  change 1/2 ≤ 1/2+j.r/6-(2*j.r/15*(1+2*j.r^2/(9*j.v)))/j.n
  have hn := j.nr
  have hv := j.vp
  have hg : j.r^2 ≤ 1 := by linarith only [j.decomp,j.vp]
  have hm := j.mf
  unfold m at hm
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hg h,mul_le_mul_of_nonneg_left hm h,
    mul_le_mul_of_nonneg_left j.vc h,h]

theorem initial : j.mass j.s*j.floor ≤ j.cdf j.s-1/2 := by
  rcases le_total 0 j.r with h|h
  · rw [floor,min_eq_right (by rw [A];linarith)]
    exact (j.cdf_center_pos h).1
  rw [floor,min_eq_left (by rw [A];linarith)]
  have he := (j.flip.cdf_center_pos (by rw [j.flip_r];linarith)).2
  rw [show j.flip.s = 1-j.s from j.comp.symm,j.mass_flip,j.flip_A] at he
  linarith only [he,j.cdf_flip j.s]

lemma floor_pos : 0 < j.floor := by
  rw [floor,A]
  exact lt_min (by linarith only [j.r_bounds.1]) (by norm_num)

end Jump
end Zolotarev.Schulz
