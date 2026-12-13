module

public import Proof.ArcGrid
public import Proof.SevenBinomialSignal

@[expose] public section

/-! Interpretation of the integer values as upper bounds for the
continuous translated integral up to either endpoint. -/

noncomputable section
namespace Zolotarev.Arc

open MeasureTheory Set Real BerryEsseen Seven.Direct Seven.Comparison
open Seven.Direct.Grid

variable {s x : ℝ} {a k : ℕ}

lemma full_int (x : ℝ) : IntegrableOn (flat x) (Ioo 0 1) := by
  have h := (integrableOn_prawitzKernelK_mul_exp_sub_one (-x)).mono_set
    (show Ioo (0:ℝ) 1 ⊆ Ioo (0:ℝ) 1 from Subset.rfl)
  have hi := (Complex.reCLM.integrable_comp h).const_mul (2:ℝ)
  have he := hi.add ((show Continuous (fun s : ℝ => 1-s) by fun_prop).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  refine IntegrableOn.congr_fun he ?_ measurableSet_Ioo
  intro s _
  have hx : ↑(-(π*x*(2*s))) * Complex.I = 2*π*Complex.I*(s:ℂ)*↑(-x) := by
    push_cast
    ring
  change 2*(prawitzKernelK s * (Complex.exp (2*π*Complex.I*(s:ℂ)*↑(-x))-1)).re+(1-s) = _
  rw [flat,hx,show (1-s)=(prawitzKernelK2 s).re by rw [prawitzKernelK2_re]]
  rw [prawitzKernelK2,mul_assoc]
  simp only [mul_sub,mul_one,Complex.sub_re,Complex.mul_re,Complex.mul_im,show (2:ℂ).re = 2 by norm_num,
    show (2:ℂ).im = 0 by norm_num]
  ring


variable (full : Bool)

lemma arc_int (x : ℝ) : IntegrableOn (flat x) (arc full) :=
  (full_int x).mono_set (Ioo_subset_Ioo (by norm_num) (limits full).2)

lemma reflected_upper (hx : |x| ≤ 5) :
    (∫ s in arc full, flat x s) ≤ poly full x + 0.0000005 := by
  have ha : IntegrableOn (approx x) (arc full) := by
    exact integrable_arc full (by unfold approx C Sine cs sn reg; fun_prop)
  have hc : IntegrableOn (fun _ : ℝ => (0.000001:ℝ)) (arc full) :=
    integrable_arc full (by fun_prop)
  have he := setIntegral_mono_on (arc_int full x) (ha.add hc)
    (show MeasurableSet (arc full) from measurableSet_Ioo)
    (fun s hs => flat_bound hs hx)
  simp only [Pi.add_apply,integral_add ha hc,integral_poly] at he
  have hh : (∫ _ in arc full, (0.000001:ℝ)) ≤ 0.0000005 := by
    rw [arc,setIntegral_const,Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr (limits full).1.le),
      smul_eq_mul]
    linarith [(limits full).2]
  linarith only [he,hh]

def W (full : Bool) (x : ℝ) :=
  1/2+(∫ s in half, flat x s)+(∫ s in arc full, flat x s)

theorem upper {i j : ℕ} (h : |time i-j| ≤ 5) :
    W full (time i-j) ≤ height full i j := by
  refine le_trans ?_ (node_value full i j)
  rw [W,combined_eq,← major_integral]
  have hl := setIntegral_mono_on (flat_int (time i-j)) (major_int (time i-j))
    (show MeasurableSet half from measurableSet_Ioo)
    (fun s hs => major_bound hs (by linarith : |time i-j| ≤ 10))
  linarith only [hl,reflected_upper full h]

end Zolotarev.Arc
