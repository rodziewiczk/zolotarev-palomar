module

public import Proof.ArcSignal

@[expose] public section

/-! Interpolate the actual Fourier kernel under the integral.
The reflected part has a removable singularity at the upper end. -/

noncomputable section
namespace Zolotarev.Arc

open MeasureTheory Set Real BerryEsseen Seven.Direct Seven.Comparison
open Seven.Direct.Grid

variable {s x : ℝ} {a k : ℕ}


open Seven.Tariff Frequency
variable {full : Bool}

lemma angle_bound (hs : s ∈ arc full) : ‖prawitzKernelK2 s‖*‖angle s‖^2 ≤ 20*s := by
  have ht : 1-s ∈ half := ⟨by linarith [hs.2,(limits full).2],by linarith [hs.1]⟩
  have h₀ : 0 < s := by linarith [hs.1]
  have hu : √(1+cotGap (1-s)^2) ≤ 2 := by
    obtain ⟨h,h'⟩ := gap_bound ht
    rw [sqrt_le_iff]
    exact ⟨by norm_num,by nlinarith⟩
  have hw : s*‖prawitzKernelK2 s‖ ≤ 0.5 := by
    rw [norm_prawitzKernelK2_eq_of_ne_one (by linarith [ht.1] : s ≠ 1),
      abs_of_pos ht.1,← mul_assoc]
    have hn := ht.1
    exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans (by nlinarith [sq_nonneg (s-1/2)])
  rw [angle,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,sq_abs]
  have hh : (2*π)^2 ≤ 40 := by nlinarith [pi_pos,pi_lt_d2]
  have hl := mul_le_mul hw hh (sq_nonneg _) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right hl h₀.le]

variable (m : Model)

lemma arc_p (hs : s ∈ arc full) (t : ℝ) : Chord band (fun p => signal m p t s) ((10*(m.n:ℝ)*↑(m.n-1:ℕ))*s) := by
  exact gen_chord m (by linarith [hs.1]) (angle_bound hs) (prawitzKernelK2 s*phaseAt s t) (by rw [norm_mul,phase_norm,mul_one])

lemma arc_t (hs : s ∈ arc full) {p : ℝ} (hp : p ∈ band) :
    Chord univ (fun t => signal m p t s) (10*s) := by
  have he : (fun t => signal m p t s) =
      fun t : ℝ => (prawitzKernelK2 s*gen s (p:ℂ)^m.n*phaseAt s t).re := by
    ext t
    rw [signal,mul_right_comm]
  rw [he]
  apply phase_chord (by linarith [hs.1]) (angle_bound hs)
  rw [norm_mul,norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (gen_norm hp s))


variable (full : Bool)
lemma arc_chord {D : Set ℝ} {F : ℝ → ℝ → ℝ} {c : ℝ}
    (hi : ∀ u, IntegrableOn (F u) (arc full))
    (hc : ∀ s ∈ (arc full), Chord D (fun u => F u s) (c*s)) :
    Chord D (fun u => ∫ s in (arc full), F u s) (c*((endpoint full)^2/2-1/8)) := by
  intro l hl z hz a b ha hb hs
  have h₁ := (hi l).const_mul a
  have h₂ := (hi z).const_mul b
  have h₃ := integrable_arc full (by fun_prop : Continuous (fun s : ℝ => s))
  have h₄ := h₃.const_mul (c*(z-l)^2/4)
  have he := setIntegral_mono_on (hi (a*l+b*z)) ((h₁.add h₂).add h₄)
    measurableSet_Ioo (by
      intro s hu
      change F _ _ ≤ a*F l s+b*F z s+c*(z-l)^2/4*s
      linarith only [hc s hu l hl z hz a b ha hb hs])
  change _ ≤ ∫ s in (arc full), a*F l s+b*F z s+c*(z-l)^2/4*s at he
  have hw : (∫ s in arc full, s) = (endpoint full)^2/2-1/8 := by
    rw [arc,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (limits full).1.le,
      integral_id]
    ring
  have h₁₂ : IntegrableOn (fun s => a*F l s+b*F z s) (arc full) := h₁.add h₂
  rw [integral_add h₁₂ h₄,integral_add h₁ h₂,integral_const_mul,integral_const_mul,
    integral_const_mul,hw] at he
  linarith only [he]


lemma level_p (t : ℝ) : Chord band (fun p => level m full p t)
    (5*(m.n:ℝ)*↑(m.n-1:ℕ)*(endpoint full)^2) := by
  have hh := arc_chord full (F := fun u => signal m u t) (fun u => arc_signal_int m full u t)
    (fun _ hs => arc_p m hs t)
  exact ((kernel_p m t).add hh).relax (by linarith)

lemma level_t {p : ℝ} (hp : p ∈ band) : Chord univ (level m full p)
    (5*(endpoint full)^2) := by
  have hh := arc_chord full (F := signal m p) (arc_signal_int m full p)
    (fun _ hs => arc_t m hs hp)
  exact ((kernel_t m hp).add hh).relax (by linarith)

end Zolotarev.Arc
