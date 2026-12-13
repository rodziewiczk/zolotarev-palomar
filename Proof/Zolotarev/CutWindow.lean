module

public import Proof.Zolotarev.RandomCDF

@[expose] public section

/-!
Scalar bounds that make the stopped comparison uniform in the coupling.
Only the marginal variances enter the cap for the stopped second moment.
-/

noncomputable section
namespace Zolotarev.Cut

open Real Set MeasureTheory ProbabilityTheory

variable {F : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {n : ℕ} {U : Columns n Ω} {s₀ s₁ η t p H r : ℝ} {a : ℕ → ℝ}

variable {V R E m : ℝ}

lemma Hyp.stopped_le (h : Hyp μ U s₀ s₁) (ho : ∀ᵐ ω ∂μ, Ordered U η ω)
    (h₀ : n*s₀ ≤ V) (h₁ : n*s₁ ≤ V) (t : ℝ) :
    varianceAt U μ η t ≤ V := by
  let b := ∫ ω, (L U η t ω:ℝ) ∂μ
  have hb : 0 ≤ b := integral_nonneg fun _ => by positivity
  have hc : b ≤ n := by
    have hu := integral_mono (h.int_L η t) (integrable_const (n:ℝ))
      (show (fun ω => (L U η t ω:ℝ)) ≤ fun _ => (n:ℝ) from fun ω =>
        Nat.cast_le.mpr (L_le U η t ω))
    simpa [b] using hu
  rw [varianceAt,h.second_stopped ho t 0]
  change _ + (s₁-s₀)*(b-_) ≤ V
  rcases le_total s₀ s₁ with hl|hl
  · linarith only [h₁,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hc)]
  · linarith only [h₀,mul_nonneg (sub_nonneg.mpr hl) hb]

lemma round_np (hp : p ∈ Ioo (0:ℝ) 1) (hn : 0 < (n:ℝ)) :
    ∃ k : ℕ, k < n ∧ ∃ γ ∈ Icc (0:ℝ) 1, (k:ℝ)+γ=n*p := by
  have hk := Nat.floor_le (mul_pos hn hp.1).le
  have hl := Nat.lt_floor_add_one (n*p)
  have he := hk.trans_lt (mul_lt_of_lt_one_right hn hp.2)
  exact ⟨⌊n*p⌋₊,by exact_mod_cast he,n*p-⌊n*p⌋₊,⟨by linarith,by linarith⟩,by ring⟩

lemma cap_nonneg (hV : 0 ≤ V) (hR : 0 ≤ R) (hE : 1/2 ≤ R+E) (m : ℝ) :
    0 ≤ c₀ V R E m := by
  have hx := sub_nonneg.mpr hE
  unfold c₀
  positivity

lemma cut_window (hn : 3 ≤ n) (hp : p ∈ Icc (1/3:ℝ) (2/3))
    (hη : η ∈ Icc (1/10:ℝ) (1/2)) (hR : R ∈ Icc (2/5:ℝ) (n/3))
    (hr : r ∈ Icc (-R) (max 0 (R-1))) :
    n*p+r+1/2-η ∈ Icc (0:ℝ) n ∧ |r+1/2-η| ≤ R := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hl := mul_le_mul_of_nonneg_left hp.1 (Nat.cast_nonneg (α := ℝ) n)
  have hu := mul_le_mul_of_nonneg_left hp.2 (Nat.cast_nonneg (α := ℝ) n)
  rw [abs_le]
  have hh : r+1/2-η ≤ R := by
    rcases le_max_iff.mp hr.2 with h|h <;> linarith [hη.1,hR.1]
  exact ⟨⟨by linarith [hr.1,hη.2,hR.2],by linarith [hR.2]⟩,
    by linarith [hr.1,hη.2],hh⟩

end Zolotarev.Cut
