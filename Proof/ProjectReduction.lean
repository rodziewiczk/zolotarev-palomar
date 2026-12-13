module

public import Proof.ProjectIntegral

@[expose] public section

/-! A bound for a single integral independent of the threshold controls
the whole signed surplus, with a parabolic gain on [-2/3,0]. -/
noncomputable section
namespace Zolotarev.Projection
open MeasureTheory ProbabilityTheory Filter Set Real BerryEsseen Bridge Central
open scoped Topology
open Seven.Comparison
open Seven.Direct (phaseAt gen angle phase_norm)
open Zolotarev.Uniform (integrand reflected lowerHalf surplus)
variable {n : ℕ} {p v z w u s : ℝ}
open Zolotarev.Uniform (target)

def width (n : ℕ) (v : ℝ) := 1/√((n:ℝ)*v)

def cost (n : ℕ) (v M : ℝ) :=
  n*(normalScale*(M-target n*(1-2*v))+5/16)

def Major (n : ℕ) (p v M : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧
    (∀ u : ℝ, 0 < u → envelope n p v (width n v) u ≤ g u) ∧
    (∫ u in Ioi (0:ℝ), g u) ≤ M

lemma width_pos (hn : 19 ≤ n) (hv : 0 < v) : 0 < width n v := by
  have hn' : 0 < n := by omega
  unfold width
  positivity

lemma width_le (hn : 19 ≤ n) (hv : 0.13 ≤ v) : width n v ≤ 1 := by
  have hn' : (19:ℝ) ≤ n := by exact_mod_cast hn
  have hh : 1 ≤ √((n:ℝ)*v) := Real.le_sqrt_of_sq_le (by nlinarith)
  exact (div_le_one (by linarith : 0 < √((n:ℝ)*v))).mpr hh

lemma major_score {M : ℝ} (hn : 19 ≤ n) (hv : 0.13 ≤ v) (h : Major n p v M) (z : ℝ) :
    normalScale * (1/width n v *
      (lowerHalf n p (n*p+z)+reflected n v-gaussianCDF (z*width n v))) ≤
        normalScale*M + (5/8+width n v^2*bonus z)/2 := by
  have hv' : 0 < v := by linarith
  have hw := width_pos hn hv'
  obtain ⟨g,hi,he,hu⟩ := h
  obtain ⟨hs,hd⟩ := signed_data hn hv' hw p z
  have hp := plane_int (width n v) (z*width n v)
  have hc : IntegrableOn (fun u => g u+plane (width n v) (z*width n v) u) (Ioi 0) := hi.add hp
  have hl := setIntegral_mono_on hs hc measurableSet_Ioi (by
    intro u ht
    exact (signed_le n p v (width n v) z u).trans (add_le_add_left (he u ht) _))
  rw [hd,integral_add hi hp] at hl
  have ha := mul_le_mul_of_nonneg_left hl normalScale_pos.le
  rw [mul_add,plane_eq] at ha
  have hh := profile_le ⟨hw.le,width_le hn hv⟩ z
  linarith only [ha,hh,mul_le_mul_of_nonneg_left hu normalScale_pos.le]

theorem major_surplus {M : ℝ} (hn : 19 ≤ n) (he : v = p*(1-p)) (hv : 0.13 ≤ v)
    (h : Major n p v M) (z : ℝ) :
    normalScale*√v*surplus n (target n) p z ≤ cost n v M + bonus z/(2*v) := by
  have hv' : 0 < v := by linarith
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hc := major_score hn hv h z
  have hw : width n v^2 = 1/(n*v) := by unfold width;rw [div_pow,one_pow,sq_sqrt (by positivity)]
  have he' : 1/width n v = √n*√v := by
    rw [width,one_div,one_div,inv_inv,sqrt_mul hn'.le]
  rw [hw,he',show z*width n v = z/√(n*v) by rw [width];ring] at hc
  have hh := mul_le_mul_of_nonneg_left hc hn'.le
  unfold surplus cost Cut.binaryThird
  simp only [mul_assoc (2:ℝ) p,← he]
  field_simp at hh ⊢
  linarith only [hh]

end Zolotarev.Projection
