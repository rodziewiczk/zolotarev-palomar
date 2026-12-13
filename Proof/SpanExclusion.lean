module

public import Proof.SpanVerified
public import Proof.SpanRows
public import Proof.SpanAnalytic

@[expose] public section

noncomputable section
namespace Zolotarev.Span
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Bridge Seven.Smoothing Large
open scoped Real

variable {P : ProbabilityMeasure ℝ} {n : ℕ} {u b s : ℝ}

open Seven.FP

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem full : Global := by
  intro a g ha hp hg ht
  have h : Dn a 3700000000 := by norm_num [Dn,val,Seven.FP.M]; linarith only [ha]
  refine Grid.cover hg hp ht Grid.strip0 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip1 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip2 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip3 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip4 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip5 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip6 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip7 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip8 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip9 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip10 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip11 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip12 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip13 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip14 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip15 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip16 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip17 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip18 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip19 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip20 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip21 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip22 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip23 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip24 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip25 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip26 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip27 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip28 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip29 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip30 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip31 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip32 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip33 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip34 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip35 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip36 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip37 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip38 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip39 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip40 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip41 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip42 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip43 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip44 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip45 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip46 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip47 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip48 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip49 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip50 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip51 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip52 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip53 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip54 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip55 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip56 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip57 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip58 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip59 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip60 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip61 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip62 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip63 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip64 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip65 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip66 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip67 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip68 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip69 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip70 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip71 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip72 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip73 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip74 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip75 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip76 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip77 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip78 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip79 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip80 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip81 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip82 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip83 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip84 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip85 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip86 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip87 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip88 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip89 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip90 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip91 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip92 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip93 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip94 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip95 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip96 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip97 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip98 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip99 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip100 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip101 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip102 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip103 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip104 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip105 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip106 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip107 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip108 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip109 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip110 h ?_
  intro h
  refine Grid.cover hg hp ht Grid.strip111 h ?_
  intro h
  have he : 16 ≤ a := by norm_num [Dn,val,Seven.FP.M] at h; exact h
  exact ⟨_,hg,analytic he⟩

theorem third_moment (hn : 19 ≤ n)
    (hc : 0.4075 ≤ CQ n) (hP : StandardizedLaw P)
    {x : ℝ} (ha : Beats P n x) : ρ P < 2 :=
  exclude full hn hc hP ha

end Zolotarev.Span
