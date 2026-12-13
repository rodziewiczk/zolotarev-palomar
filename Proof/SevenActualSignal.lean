module

public import Proof.SevenMeshCover

@[expose] public section

/-!
Centering the Bernoulli generating function recovers the binary
characteristic function of the actual comparison law at its own scale.
-/

noncomputable section
namespace Zolotarev.Seven.Direct

open MeasureTheory ProbabilityTheory Set Real BerryEsseen Comparison Phase Match Filter Bridge
open scoped Topology
variable {s x y t : ℝ}

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H U : ℝ}

def location (μ : Measure ℝ) (H : ℝ) := 7*p μ+H*r μ

lemma matched_char (hm : Standard μ) (s : ℝ) :
    charFun (binary μ) (2*π/period μ*s) = phaseAt s (p μ) * gen s (p μ) := by
  let z := 2*π/period μ*s
  have he : charFun (binary μ) z = p μ • wave z (a μ) + q μ • wave z (-b μ) := by
    rw [charFun_apply_real]
    exact hm.binary_integral _
  have hr := hm.r_pos
  have hw : wave z (a μ) = phaseAt s (p μ)*Complex.exp (angle s) := by
    have hh : z*a μ = 2*π*s*(1-p μ) := by
      unfold z period a
      rw [show q μ=1-p μ by linarith [hm.p_add_q]]
      field_simp
    rw [wave,← Complex.ofReal_mul,hh,phaseAt,← Complex.exp_add]
    unfold angle
    congr 1
    push_cast
    ring
  have hv : wave z (-b μ) = phaseAt s (p μ) := by
    have hh : z*(-b μ) = -(2*π*s*p μ) := by
      unfold z period b
      field_simp
    rw [wave,← Complex.ofReal_mul,hh,phaseAt]
    unfold angle
    congr 1
    push_cast
    ring
  rw [he,hw,hv,Complex.real_smul,Complex.real_smul,gen_eq,
    show q μ=1-p μ by linarith [hm.p_add_q]]
  push_cast
  ring

def position (m : Model) (μ : Measure ℝ) (H : ℝ) := m.n*p μ+H*r μ

variable (m : Model) (k : ℕ)

lemma matched_signal (hn : m.n = sampleSize k) (hm : Standard μ) (H : ℝ) (s : ℝ) :
    amp k (binary μ) H (period μ) s = signal m (p μ) (position m μ H) s := by
  have hr := hm.r_pos
  have hd : 2*π/period μ = 2*π*r μ := by unfold period; field_simp
  have he : Complex.exp (-Complex.I * (↑(2*π/period μ):ℂ) * (s:ℂ) * (H:ℂ)) *
      phaseAt s (p μ)^m.n = phaseAt s (position m μ H) := by
    rw [hd,phaseAt,← Complex.exp_nat_mul,← Complex.exp_add,phaseAt]
    unfold angle position
    congr 1
    push_cast
    ring
  rw [amp,Fourier.amplitude,← hn,matched_char hm,mul_pow,Fourier.K,signal,← he,prawitzKernelK2]
  simp only [mul_assoc]

lemma normal_actual (hm : Standard μ) (H : ℝ) :
    normalAt m (p μ) (position m μ H) = gaussianCDF (H/√(m.n)) := by
  have he : variance m (p μ) = m.n*r μ^2 := by
    rw [variance,hm.r_sq,show q μ=1-p μ by linarith [hm.p_add_q]]
    ring
  have hr := hm.r_pos
  have hn : (0:ℝ) < m.n := lt_of_lt_of_le (by norm_num) (size_bounds m).1
  rw [normalAt,argument,he,Real.sqrt_mul (by positivity),Real.sqrt_sq hr.le,position]
  congr 1
  field_simp
  ring

lemma actual_at (hn : m.n = sampleSize k) (hm : Standard μ) (H : ℝ) {c : ℝ}
    (hc : A k (period μ) + quadratic m (p μ) ≤ c*B μ/√(m.n)) :
    m.n*(√(m.n)*(reference k μ H-gaussianCDF (H/√(m.n))) - c*B μ) ≤
    m.n*√(m.n)*net m (p μ) (position m μ H) := by
  have he : kernelAt m (p μ) (position m μ H) = 1/2+binaryLow k μ H (period μ) := by
    rw [kernelAt,binaryLow]
    simp_rw [matched_signal m k hn hm]
  have hp : (0:ℝ) < m.n := lt_of_lt_of_le (by norm_num) (size_bounds m).1
  rw [le_div_iff₀ (by positivity)] at hc
  rw [reference,refAt,net,he,normal_actual m hm]
  linarith only [mul_le_mul_of_nonneg_left hc hp.le]

theorem actual_net (hm : Standard μ) (hp : Wide μ) (H : ℝ) :
    surplus μ H (reference 4 μ H) ≤ 7*√7*net atSeven (p μ) (location μ H) := by
  have hq : quadratic atSeven (p μ) = penalty (p μ) := by
    norm_num [quadratic,atSeven,Grid.output,penalty]
    ring
  have ha := allowance_net hm hp
  rw [← hq] at ha
  have hh := actual_at atSeven 4 rfl hm H (c := lowConstant)
    (by simpa only [show atSeven.n = 7 from rfl,Nat.cast_ofNat] using ha)
  simpa only [show atSeven.n = 7 from rfl,Nat.cast_ofNat,position,location,surplus] using hh

end Zolotarev.Seven.Direct
