module

public import Proof.SevenBinomialSignal

@[expose] public section

/-!
Between two grid lines the Fourier part is interpolated directly under
the integral. Its mean quadratic costs are 52.5 and 1.25 respectively.
-/

noncomputable section
namespace Zolotarev.Seven.Direct

open MeasureTheory Set Real BerryEsseen Comparison Phase Match Filter Bridge
open scoped Topology
variable {s x y r t : ℝ}

lemma integral_chord {D : Set ℝ} {F : ℝ → ℝ → ℝ} {c : ℝ}
    (hi : ∀ u, IntegrableOn (F u) half)
    (hc : ∀ s ∈ half, Chord D (fun u => F u s) (c*s)) :
    Chord D (fun u => 1/2 + ∫ s in half, F u s) (c/8) := by
  intro l hl z hz a b ha hb hs
  have h₁ := (hi l).const_mul a
  have h₂ := (hi z).const_mul b
  have h₃ := continuous_int (by fun_prop : Continuous (fun s : ℝ => s))
  have h₄ := h₃.const_mul (c*(z-l)^2/4)
  have he := setIntegral_mono_on (hi (a*l+b*z)) ((h₁.add h₂).add h₄)
    measurableSet_Ioo (by
      intro s hu
      change F _ _ ≤ a*F l s+b*F z s+c*(z-l)^2/4*s
      linarith only [hc s hu l hl z hz a b ha hb hs])
  change _ ≤ ∫ s in half, a*F l s+b*F z s+c*(z-l)^2/4*s at he
  have hw : (∫ s in half, s) = 1/8 := by
    have hh := monomial 1
    simp only [pow_one,Nat.cast_one] at hh
    rw [integral_const_mul (2:ℝ) (fun s : ℝ => s)] at hh
    linarith
  have h₁₂ : IntegrableOn (fun s => a*F l s+b*F z s) half := h₁.add h₂
  rw [integral_add h₁₂ h₄,integral_add h₁ h₂,integral_const_mul,integral_const_mul,
    integral_const_mul,hw] at he
  linarith only [he,hs]

variable (m : Model)

lemma kernel_p (t : ℝ) : Chord band (fun p => kernelAt m p t) (10*(m.n:ℝ)*↑(m.n-1:ℕ)/8) :=
  integral_chord (F := fun u => signal m u t) (fun u => signal_int m u t)
    (fun _ hs => signal_p m hs t)

lemma kernel_t {p : ℝ} (hp : p ∈ band) : Chord univ (kernelAt m p) (10/8) :=
  integral_chord (F := signal m p) (signal_int m p) (fun _ hs => signal_t m hs hp)

def quadratic (p : ℝ) :=
  (m.offset:ℝ)/Grid.output - 1 - ((m.quad:ℝ)/Grid.output)*p*(1-p)

def net (p t : ℝ) := kernelAt m p t - normalAt m p t - quadratic m p

theorem net_p (t : ℝ) : Chord band (fun p => net m p t) (curvature m) := by
  have hh : Chord band (fun p => -quadratic m p) ((m.quad:ℝ)/Grid.output) := by
    apply convex_chord (by positivity)
    refine ⟨convex_Icc _ _,?_⟩
    intro l _ z _ a b _ _ hs
    simp only [smul_eq_mul,quadratic]
    linarith only [hs,congrArg (fun w : ℝ => w*((m.offset:ℝ)/Grid.output)) hs]
  have hw := ((kernel_p m t).add (normal_p m t)).add hh
  unfold net
  simp only [sub_eq_add_neg]
  have hq : (m.quad:ℝ)/Grid.output ≤ ↑(if m.n ≤ 4 then 2 else 1 : ℕ) :=
    (div_le_iff₀ Grid.out_pos).mpr (by exact_mod_cast m.cap)
  have hc : 5*(↑m.n:ℝ)*↑(m.n-1:ℕ)+320+4*↑(if m.n ≤ 4 then 2 else 1 : ℕ) ≤ 4*curvature m := by
    have h : 5*(m.n*(m.n-1))+320+4*(if m.n ≤ 4 then 2 else 1 : ℕ) ≤ 4*curvature m := by
      unfold curvature
      split_ifs with h
      · have : m.n*(m.n-1) ≤ 4*3 := Nat.mul_le_mul h (by omega)
        omega
      · omega
    rw [← mul_assoc] at h
    exact_mod_cast h
  exact hw.relax (by linarith)

theorem net_t {p : ℝ} (hp : p ∈ band) : Chord univ (net m p) 2 := by
  have hw := ((kernel_t m hp).add (normal_t m hp)).relax (show (10:ℝ)/8+0.5 ≤ 2 by norm_num)
  intro l hl z hz a b ha hb hs
  unfold net
  linarith only [hw l hl z hz a b ha hb hs,congrArg (fun w : ℝ => w*quadratic m p) hs]

end Zolotarev.Seven.Direct
