module

public import Proof.SevenPriceGrid

@[expose] public section

/-! Scale intervals for the Fourier comparison at five summands. -/

namespace Zolotarev.Five
open Seven.Tariff

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ticket2 : checkedAt 2 20354000000 20400000000 250 2294904980 964112349 811052866 = true := by decide +kernel
theorem ticket7 : checkedAt 2 21494000000 21556000000 200 2473302861 1075971446 929445118 = true := by decide +kernel
theorem ticket13 : checkedAt 2 22496000000 22530000000 100 2678054776 1184145385 0 = true := by decide +kernel
theorem ticket15 : checkedAt 2 22847000000 23183000000 175 2720954055 1220182082 0 = true := by decide +kernel
theorem ticket21 : checkedAt 2 24693000000 24950000000 200 2834291191 1233265564 0 = true := by decide +kernel
theorem ticket28 : checkedAt 2 26450000000 26702000000 250 2906004073 1202796763 0 = true := by decide +kernel
theorem ticket30 : checkedAt 2 26960000000 27204000000 225 2925019296 1191730640 0 = true := by decide +kernel
theorem ticket37 : checkedAt 2 29044000000 29472000000 175 3002065614 1137234436 0 = true := by decide +kernel

end Zolotarev.Five
