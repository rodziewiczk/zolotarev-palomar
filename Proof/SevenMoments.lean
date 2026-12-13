module

public import Proof.SevenWave

@[expose] public section

/-!
The half-band kernel is integrated once for every monomial. The two
families of moments suffice for all eight binomial shifts.
-/

noncomputable section
namespace Zolotarev.Seven.Direct

open MeasureTheory Set Real BerryEsseen Comparison Phase Match Filter
open scoped Topology
variable {s x y r t : ℝ}

def cm (j : ℕ) := ((j:ℝ)+3)/(4*((j:ℝ)+1)*(j+2))

def base (j : ℕ) (s : ℝ) := (1-s)*(2*s)^j

lemma continuous_int {f : ℝ → ℝ} (h : Continuous f) : IntegrableOn f half :=
  h.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

lemma base_int (j : ℕ) : IntegrableOn (base j) half :=
  continuous_int (by unfold base; fun_prop)

lemma monomial (j : ℕ) :
    (∫ s in half, (2*s)^j) = 1/(2*((j:ℝ)+1)) := by
  simp_rw [mul_pow]
  rw [half,integral_const_mul,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le
    (by norm_num : (0:ℝ) ≤ 1/2),integral_pow,zero_pow (by omega : j+1 ≠ 0),sub_zero,
    div_pow,one_pow,pow_succ]
  field_simp

lemma base_eq (j : ℕ) : (∫ s in half, base j s) = cm j := by
  have he : base j = fun s => (2*s)^j-1/2*(2*s)^(j+1) := by
    ext s
    rw [base,pow_succ]; ring
  rw [he,integral_sub (continuous_int (by fun_prop)) (continuous_int (by fun_prop)),
    integral_const_mul,monomial,monomial,cm]
  push_cast
  field_simp
  ring

def adjust (j : ℕ) (s : ℝ) := (1-s)*reg (2*s)*(2*s)^j

def momentD (j : ℕ) :=
  (523598775596*cm (j+1) +
   86128546333*cm (j+3) +
   20239397141*cm (j+5) +
   4993871077*cm (j+7) +
   1244634645*cm (j+9) +
   310925994*cm (j+11) +
   77717134*cm (j+13) +
   19428390*cm (j+15) +
   4857041*cm (j+17) +
   1214256*cm (j+19) +
   303563*cm (j+21) +
   75890*cm (j+23)) / 10^12

lemma adjust_int (j : ℕ) : IntegrableOn (adjust j) half := by
  apply continuous_int
  unfold adjust reg
  fun_prop

set_option maxHeartbeats 1000000 in
lemma adjust_eq (j : ℕ) : (∫ s in half, adjust j s) = momentD j := by
  have he : adjust j = fun s =>
    (523598775596*base (j+1) s +
     86128546333*base (j+3) s +
     20239397141*base (j+5) s +
     4993871077*base (j+7) s +
     1244634645*base (j+9) s +
     310925994*base (j+11) s +
     77717134*base (j+13) s +
     19428390*base (j+15) s +
     4857041*base (j+17) s +
     1214256*base (j+19) s +
     303563*base (j+21) s +
     75890*base (j+23) s) / 10^12 := by
    ext s
    simp only [adjust,reg,base,pow_add]
    ring
  rw [he,integral_div]
  have hi (n : ℕ) (c : ℝ) : Integrable (fun s => c*base n s) (volume.restrict half) :=
    (base_int n).const_mul _
  have addI {f g : ℝ → ℝ} (hf : Integrable f (volume.restrict half))
      (hg : Integrable g (volume.restrict half)) :
      Integrable (fun x => f x + g x) (volume.restrict half) := hf.add hg
  have h0 := (hi (j+1) 523598775596)
  have h1 := addI h0 (hi (j+3) 86128546333)
  have h2 := addI h1 (hi (j+5) 20239397141)
  have h3 := addI h2 (hi (j+7) 4993871077)
  have h4 := addI h3 (hi (j+9) 1244634645)
  have h5 := addI h4 (hi (j+11) 310925994)
  have h6 := addI h5 (hi (j+13) 77717134)
  have h7 := addI h6 (hi (j+15) 19428390)
  have h8 := addI h7 (hi (j+17) 4857041)
  have h9 := addI h8 (hi (j+19) 1214256)
  have h10 := addI h9 (hi (j+21) 303563)
  rw [integral_add h10 (hi (j+23) 75890),
      integral_add h9 (hi (j+21) 303563),
      integral_add h8 (hi (j+19) 1214256),
      integral_add h7 (hi (j+17) 4857041),
      integral_add h6 (hi (j+15) 19428390),
      integral_add h5 (hi (j+13) 77717134),
      integral_add h4 (hi (j+11) 310925994),
      integral_add h3 (hi (j+9) 1244634645),
      integral_add h2 (hi (j+7) 4993871077),
      integral_add h1 (hi (j+5) 20239397141),
      integral_add h0 (hi (j+3) 86128546333)]
  simp only [integral_const_mul,base_eq,momentD]

end Zolotarev.Seven.Direct
