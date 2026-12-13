module

public import Proof.SevenSignal

@[expose] public section

/-! Quadratic interpolation error for the actual integrand. -/

noncomputable section
namespace Zolotarev.Seven.Direct

open MeasureTheory Set Real BerryEsseen Comparison Phase Match Filter Bridge
open scoped Topology
variable {s x y r t : ℝ}

lemma gen_diff (s : ℝ) (p : ℂ) : HasDerivAt (gen s) (shift s) p := by
  simpa only [one_mul] using! ((hasDerivAt_id' p).mul_const (shift s)).const_add 1

lemma phase_diff (s : ℝ) (t : ℂ) :
    HasDerivAt (phaseAt s) (phaseAt s t * -angle s) t := by
  simpa only [mul_one] using! ((hasDerivAt_id' t).const_mul (-angle s)).cexp

variable (m : Model)

lemma gen_chord (hs : 0 < s) (hK : ‖prawitzKernelK2 s‖*‖angle s‖^2 ≤ 20*s) (A : ℂ) (ha : ‖A‖ ≤ ‖prawitzKernelK2 s‖) :
    Chord band (fun p => (A*gen s p^m.n).re) ((10*(m.n:ℝ)*↑(m.n-1:ℕ))*s) := by
  refine chord_deriv (convex_Icc _ _) (mul_nonneg (by positivity) hs.le)
    (g := fun p => (A*((m.n:ℂ)*gen s p^(m.n-1)*shift s)).re)
    (h := fun p => (A*((m.n:ℂ)*((↑(m.n-1:ℕ):ℂ)*gen s p^(m.n-1-1)*shift s)*shift s)).re) ?_ ?_ ?_
  · intro p _
    have hh := (((gen_diff s (p:ℂ)).pow m.n).const_mul A).real_of_complex
    exact hh
  · intro p _
    have hh := (((((gen_diff s (p:ℂ)).pow (m.n-1)).const_mul (m.n:ℂ)).mul_const (shift s)).const_mul A).real_of_complex
    exact hh
  · intro p hp
    have hh := mul_le_mul ha (pow_le_pow_left₀ (norm_nonneg _) (shift_le s) 2) (sq_nonneg _) (norm_nonneg _)
    have ht := mul_le_mul (hh.trans hK) (pow_le_one₀ (norm_nonneg _)
      (gen_norm hp s) (n:=m.n-1-1)) (by positivity) (by linarith [hs])
    have he := Complex.abs_re_le_norm (A*((m.n:ℂ)*((↑(m.n-1:ℕ):ℂ)*gen s (p:ℂ)^(m.n-1-1)*shift s)*shift s))
    simp only [norm_mul,norm_pow,Complex.norm_natCast] at he
    have hc := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (m.n:ℝ)*↑(m.n-1:ℕ))
    linarith only [(abs_le.mp he).1,hc]

lemma phase_chord (hs : 0 < s) (hK : ‖prawitzKernelK2 s‖*‖angle s‖^2 ≤ 20*s) (A : ℂ) (ha : ‖A‖ ≤ ‖prawitzKernelK2 s‖) :
    Chord univ (fun t => (A*phaseAt s t).re) (10*s) := by
  refine chord_deriv convex_univ (mul_nonneg (by norm_num) hs.le)
    (g := fun t => (A*(phaseAt s t * -angle s)).re)
    (h := fun t => (A*(phaseAt s t * -angle s * -angle s)).re) ?_ ?_ ?_
  · exact fun t _ => ((phase_diff s (t:ℂ)).const_mul A).real_of_complex
  · exact fun t _ => (((phase_diff s (t:ℂ)).mul_const (-angle s)).const_mul A).real_of_complex
  · intro t _
    have he := Complex.abs_re_le_norm (A*(phaseAt s (t:ℂ) * -angle s * -angle s))
    simp only [norm_mul,norm_neg,phase_norm] at he
    have ht := (mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans hK
    linarith only [(abs_le.mp he).1,ht]

lemma signal_p (hs : s ∈ half) (t : ℝ) : Chord band (fun p => signal m p t s) ((10*(m.n:ℝ)*↑(m.n-1:ℕ))*s) := by
  exact gen_chord m hs.1 (kernel_angle hs) (prawitzKernelK2 s*phaseAt s t) (by rw [norm_mul,phase_norm,mul_one])

lemma signal_t (hs : s ∈ half) {p : ℝ} (hp : p ∈ band) :
    Chord univ (fun t => signal m p t s) (10*s) := by
  have he : (fun t => signal m p t s) =
      fun t : ℝ => (prawitzKernelK2 s*gen s (p:ℂ)^m.n*phaseAt s t).re := by
    ext t
    rw [signal,mul_right_comm]
  rw [he]
  apply phase_chord hs.1 (kernel_angle hs)
  rw [norm_mul,norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (gen_norm hp s))

end Zolotarev.Seven.Direct
