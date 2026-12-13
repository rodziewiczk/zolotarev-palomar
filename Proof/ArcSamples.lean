module

public import Proof.SevenAllowanceTable

@[expose] public section

namespace Zolotarev.Arc
open Seven.Direct Seven.Tariff

def thirdArea (d m N : ℕ) := addTiles (panel d m (3*N)) (2*N) / (2*(3*N)) + 1

set_option maxHeartbeats 0
set_option maxRecDepth 32000

theorem sample0 : thirdArea 0 2500000000 600 ≤ 259319183 := by decide +kernel
theorem sample1 : thirdArea 0 2440000000 600 ≤ 265332239 := by decide +kernel
theorem sample2 : thirdArea 0 2340000000 600 ≤ 275556717 := by decide +kernel
theorem sample3 : thirdArea 0 2180000000 300 ≤ 293151255 := by decide +kernel
theorem sample4 : thirdArea 1 2500000000 350 ≤ 212713302 := by decide +kernel
theorem sample5 : thirdArea 1 2400000000 1750 ≤ 221135519 := by decide +kernel
theorem sample6 : thirdArea 1 2360000000 1750 ≤ 224993782 := by decide +kernel
theorem sample7 : thirdArea 1 2320000000 1750 ≤ 228920685 := by decide +kernel
theorem sample8 : thirdArea 1 2280000000 1750 ≤ 232916227 := by decide +kernel
theorem sample9 : thirdArea 1 2210000000 650 ≤ 240473658 := by decide +kernel
theorem sample10 : thirdArea 1 2100000000 225 ≤ 253358576 := by decide +kernel

end Zolotarev.Arc
