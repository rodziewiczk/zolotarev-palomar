module

public import Proof.UniformMoment
public import Proof.UniformRows

@[expose] public section

noncomputable section
namespace Zolotarev.Uniform
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Seven.Comparison Seven.Tariff

variable {d n k : ℕ} {D a s t u : ℝ}

open Seven.FP (Dn val)

set_option maxHeartbeats 850000

lemma core (ha : 1.94 ≤ a) : Good a 0.11 0.234 := by
  have h : Dn a 19400000000 := by norm_num [Dn,val,Seven.FP.M];linarith
  rw [show (0.11:ℝ) = val 1100000000 by norm_num [val,Seven.FP.M],
    show (0.234:ℝ) = val 2340000000 by norm_num [val,Seven.FP.M]]
  refine Grid.cover Grid.strip8 h ?_
  intro h
  refine Grid.cover Grid.strip9 h ?_
  intro h
  refine Grid.cover Grid.strip10 h ?_
  intro h
  refine Grid.cover Grid.strip11 h ?_
  intro h
  refine Grid.cover Grid.strip12 h ?_
  intro h
  refine Grid.cover Grid.strip13 h ?_
  intro h
  refine Grid.cover Grid.strip14 h ?_
  intro h
  refine Grid.cover Grid.strip15 h ?_
  intro h
  refine Grid.cover Grid.strip16 h ?_
  intro h
  refine Grid.cover Grid.strip17 h ?_
  intro h
  refine Grid.cover Grid.strip18 h ?_
  intro h
  refine Grid.cover Grid.strip19 h ?_
  intro h
  refine Grid.cover Grid.strip20 h ?_
  intro h
  refine Grid.cover Grid.strip21 h ?_
  intro h
  refine Grid.cover Grid.strip22 h ?_
  intro h
  refine Grid.cover Grid.strip23 h ?_
  intro h
  refine Grid.cover Grid.strip24 h ?_
  intro h
  refine Grid.cover Grid.strip25 h ?_
  intro h
  refine Grid.cover Grid.strip26 h ?_
  intro h
  refine Grid.cover Grid.strip27 h ?_
  intro h
  refine Grid.cover Grid.strip28 h ?_
  intro h
  refine Grid.cover Grid.strip29 h ?_
  intro h
  refine Grid.cover Grid.strip30 h ?_
  intro h
  refine Grid.cover Grid.strip31 h ?_
  intro h
  refine Grid.cover Grid.strip32 h ?_
  intro h
  refine Grid.cover Grid.strip33 h ?_
  intro h
  refine Grid.cover Grid.strip34 h ?_
  intro h
  refine Grid.cover Grid.strip35 h ?_
  intro h
  refine Grid.cover Grid.strip36 h ?_
  intro h
  refine Grid.cover Grid.strip37 h ?_
  intro h
  refine Grid.cover Grid.strip38 h ?_
  intro h
  refine Grid.cover Grid.strip39 h ?_
  intro h
  refine Grid.cover Grid.strip40 h ?_
  intro h
  refine Grid.cover Grid.strip41 h ?_
  intro h
  refine Grid.cover Grid.strip42 h ?_
  intro h
  refine Grid.cover Grid.strip43 h ?_
  intro h
  refine Grid.cover Grid.strip44 h ?_
  intro h
  refine Grid.cover Grid.strip45 h ?_
  intro h
  refine Grid.cover Grid.strip46 h ?_
  intro h
  have he : 16 ≤ a := by norm_num [Dn,val,Seven.FP.M] at h; exact h
  rw [show val 1100000000 = (0.11:ℝ) by norm_num [val,Seven.FP.M],
    show val 2340000000 = (0.234:ℝ) by norm_num [val,Seven.FP.M]]
  exact analytic he

lemma outer (ha : 1.45 ≤ a) : Good a 0.135 0.26 := by
  have h : Dn a 14500000000 := by norm_num [Dn,val,Seven.FP.M];linarith
  rw [show (0.135:ℝ) = val 1350000000 by norm_num [val,Seven.FP.M],
    show (0.26:ℝ) = val 2600000000 by norm_num [val,Seven.FP.M]]
  refine Grid.cover Grid.strip0 h ?_
  intro h
  refine Grid.cover Grid.strip1 h ?_
  intro h
  refine Grid.cover Grid.strip2 h ?_
  intro h
  refine Grid.cover Grid.strip3 h ?_
  intro h
  refine Grid.cover Grid.strip4 h ?_
  intro h
  refine Grid.cover Grid.strip5 h ?_
  intro h
  refine Grid.cover Grid.strip6 h ?_
  intro h
  refine Grid.cover Grid.strip7 h ?_
  intro h
  have he : 1.94 ≤ a := by norm_num [Dn,val,Seven.FP.M] at h;linarith
  rw [show val 1350000000 = (0.135:ℝ) by norm_num [val,Seven.FP.M],
    show val 2600000000 = (0.26:ℝ) by norm_num [val,Seven.FP.M]]
  intro F H hF hH hf hh
  obtain ⟨hv,hg⟩ := core he F H hF hH hf hh
  exact ⟨by linarith only [hv],by linarith only [hg]⟩

theorem wide_price (hn : 19 ≤ sampleSize d) (hd : D ∈ Icc (2:ℝ) 3) :
    V d D false ≤ 0.135 ∧ G d D ≤ 0.26 := by
  apply prices hn hd
  apply outer
  rw [le_div_iff₀ (by linarith [hd.1] : 0 < D)]
  have he : 4.35 ≤ √(sampleSize d) := Real.le_sqrt_of_sq_le (by
    linarith only [show (19:ℝ) ≤ sampleSize d by exact_mod_cast hn])
  linarith [hd.2]

theorem core_price (hn : 19 ≤ sampleSize d) (hd : D ∈ Icc (2:ℝ) 2.24) :
    V d D false ≤ 0.11 ∧ G d D ≤ 0.234 := by
  apply prices hn (show D ∈ Icc (2:ℝ) 3 from ⟨hd.1,by linarith [hd.2]⟩)
  apply core
  rw [le_div_iff₀ (by linarith [hd.1] : 0 < D)]
  have he : 4.35 ≤ √(sampleSize d) := Real.le_sqrt_of_sq_le (by
    linarith only [show (19:ℝ) ≤ sampleSize d by exact_mod_cast hn])
  linarith [hd.2]

end Zolotarev.Uniform
