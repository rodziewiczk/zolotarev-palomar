module

public import Proof.SevenPrefix
public import Proof.PriceBlock0
public import Proof.PriceBlock1
public import Proof.PriceBlock2
public import Proof.PriceBlock3
public import Proof.PriceBlock4
public import Proof.PriceBlock5
public import Proof.PriceBlock6
public import Proof.PriceBlock7

@[expose] public section

/-!
The numerical verification of all scalar rates, joined to
the continuous Fourier estimates on actual laws.
-/

noncomputable section
namespace Zolotarev.Seven

open MeasureTheory Match Bridge BerryEsseen Comparison Tariff

set_option maxHeartbeats 800000 in
theorem prices : Prices := by
  have h := begin_row ticket0 (by decide)
  have h := h.step ticket1 (by decide)
  have h := h.step ticket2 (by decide)
  have h := h.step ticket3 (by decide)
  have h := h.step ticket4 (by decide)
  have h := h.step ticket5 (by decide)
  have h := h.step ticket6 (by decide)
  have h := h.step ticket7 (by decide)
  have h := h.step ticket8 (by decide)
  have h := h.step ticket9 (by decide)
  have h := h.step ticket10 (by decide)
  have h := h.step ticket11 (by decide)
  have h := h.step ticket12 (by decide)
  have h := h.step ticket13 (by decide)
  have h := h.step ticket14 (by decide)
  have h := h.step ticket15 (by decide)
  have h := h.step ticket16 (by decide)
  have h := h.step ticket17 (by decide)
  have h := h.step ticket18 (by decide)
  have h := h.step ticket19 (by decide)
  have h := h.step ticket20 (by decide)
  have h := h.step ticket21 (by decide)
  have h := h.step ticket22 (by decide)
  have h := h.step ticket23 (by decide)
  have h := h.step ticket24 (by decide)
  have h := h.step ticket25 (by decide)
  have h := h.step ticket26 (by decide)
  have h := h.step ticket27 (by decide)
  have h := h.step ticket28 (by decide)
  have h := h.step ticket29 (by decide)
  have h := h.step ticket30 (by decide)
  have h := h.step ticket31 (by decide)
  have h := h.step ticket32 (by decide)
  have h := h.step ticket33 (by decide)
  have h := h.step ticket34 (by decide)
  have h := h.step ticket35 (by decide)
  have h := h.step ticket36 (by decide)
  have h := h.step ticket37 (by decide)
  have h := h.step ticket38 (by decide)
  have h := h.step ticket39 (by decide)
  have h := h.step ticket40 (by decide)
  have h := h.step ticket41 (by decide)
  have h := h.step ticket42 (by decide)
  have h := h.step ticket43 (by decide)
  have h := h.step ticket44 (by decide)
  have h := h.step ticket45 (by decide)
  have h := h.step ticket46 (by decide)
  have h := h.step ticket47 (by decide)
  have h := h.step ticket48 (by decide)
  have h := h.step ticket49 (by decide)
  have h := h.step ticket50 (by decide)
  have h := h.step ticket51 (by decide)
  have h := h.step ticket52 (by decide)
  have h := h.step ticket53 (by decide)
  have h := h.step ticket54 (by decide)
  have h := h.step ticket55 (by decide)
  have h := h.step ticket56 (by decide)
  have h := h.step ticket57 (by decide)
  have h := h.step ticket58 (by decide)
  have h := h.step ticket59 (by decide)
  have h := h.step ticket60 (by decide)
  have h := h.step ticket61 (by decide)
  have h := h.step ticket62 (by decide)
  have h := h.step ticket63 (by decide)
  have h := h.step ticket64 (by decide)
  have h := h.step ticket65 (by decide)
  have h := h.step ticket66 (by decide)
  have h := h.step ticket67 (by decide)
  have h := h.step ticket68 (by decide)
  have h := h.step ticket69 (by decide)
  have h := h.step ticket70 (by decide)
  exact Tariff.close h

theorem rates {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : ρ P ≤ 2.13) (H : ℝ) : RatesAt P H (reference 4 P H) :=
  all_rates (standard_iff.mp hP) prices hρ H

theorem seven_of_reference (hp : ReferenceProjection) : optimalConstant 7 = CQ 7 :=
  seven_of_scalar_prices prices hp

end Zolotarev.Seven
