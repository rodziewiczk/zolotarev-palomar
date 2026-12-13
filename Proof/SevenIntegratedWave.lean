module

public import Proof.SevenMoments

@[expose] public section

/-!
A regular polynomial upper integrand with computable integral. The
singular factor cancels separately in every odd term of the series.
-/

noncomputable section
namespace Zolotarev.Seven.Direct

open MeasureTheory Set Real BerryEsseen Comparison Phase Match Filter
open scoped Topology
variable {s x y r t : ℝ}

def sm (j : ℕ) := reciprocal/(2*((j:ℝ)+1))-momentD (j+1)

def oddBase (j : ℕ) (s : ℝ) :=
  reciprocal*(2*s)^j-adjust (j+1) s

def atom (k : ℕ) (x s : ℝ) :=
  cs k (beta*x)*base (2*k) s + sn k (beta*x)*oddBase (2*k) s

def major (x s : ℝ) :=
  (∑ k ∈ Finset.range 56, atom k x s) + 0.000002

def polyW (x : ℝ) := 0.500001 +
  ∑ k ∈ Finset.range 56, (cs k (beta*x)*cm (2*k)+sn k (beta*x)*sm (2*k))

lemma major_eq (hs : s ∈ half) (x : ℝ) : major x s = model x s + 0.000002 := by
  rw [major,model,C,Sine,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have hn := hs.1
  rw [atom,cs,sn,base,oddBase,adjust,cs,sn,
    mul_pow (beta*x),mul_pow (beta*x) (2*s) (2*k+1),pow_succ (2*s) (2*k)]
  field_simp

lemma major_bound (hs : s ∈ half) (hx : |x| ≤ 10) : flat x s ≤ major x s := by
  rw [major_eq hs]
  exact flat_upper hs hx

lemma oddBase_int (j : ℕ) : IntegrableOn (oddBase j) half :=
  (continuous_int (by fun_prop : Continuous (fun s : ℝ => reciprocal*(2*s)^j))).sub
    (adjust_int _)

lemma oddBase_eq (j : ℕ) : (∫ s in half, oddBase j s) = sm j := by
  unfold oddBase
  rw [integral_sub (continuous_int (by fun_prop)) (adjust_int _),integral_const_mul,
    monomial,adjust_eq,sm,mul_one_div]

lemma atom_int (k : ℕ) (x : ℝ) : IntegrableOn (atom k x) half :=
  ((base_int _).const_mul _).add ((oddBase_int _).const_mul _)

lemma atom_eq (k : ℕ) (x : ℝ) :
    (∫ s in half, atom k x s) = cs k (beta*x)*cm (2*k)+sn k (beta*x)*sm (2*k) := by
  unfold atom
  rw [integral_add ((base_int _).const_mul _) ((oddBase_int _).const_mul _),
    integral_const_mul,integral_const_mul,base_eq,oddBase_eq]

lemma sum_int (x : ℝ) :
    IntegrableOn (fun s => ∑ k ∈ Finset.range 56, atom k x s) half :=
  integrable_finsetSum _ (fun k _ => atom_int k x)

lemma major_int (x : ℝ) : IntegrableOn (major x) half :=
  (sum_int x).add (continuous_int continuous_const)

lemma major_integral (x : ℝ) : 1/2 + (∫ s in half, major x s) = polyW x := by
  unfold major
  rw [integral_add (sum_int x) (continuous_int continuous_const),
    integral_finsetSum _ (fun k _ => atom_int k x),setIntegral_const,polyW]
  simp_rw [atom_eq]
  have hv : volume.real half = 1/2 := by simp [half]
  rw [hv,smul_eq_mul]
  ring

end Zolotarev.Seven.Direct
