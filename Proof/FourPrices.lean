module

public import Proof.FourPrice0
public import Proof.FourPrice1
public import Proof.FourPrice2
public import Proof.FourPrice3
public import Proof.ShortPrices

@[expose] public section

namespace Zolotarev.Four
open Zolotarev.Short

def rules : List Rule := [
  ⟨94,31300000000,382080000000⟩,
  ⟨93,28650000000,378880000000⟩,
  ⟨91,27140000000,373580000000⟩,
  ⟨88,25840000000,368580000000⟩,
  ⟨86,24820000000,361680000000⟩,
  ⟨83,24070000000,352080000000⟩,
  ⟨81,23480000000,342080000000⟩,
  ⟨79,23100000000,332080000000⟩,
  ⟨79,22860000000,327080000000⟩,
  ⟨78,22760000000,324080000000⟩,
  ⟨76,21840000000,305880000000⟩]

set_option maxHeartbeats 1500000 in

theorem prices : Prices 1 rules := by
  have h := Short.first_row (rs := rules) ticket0 (by decide)
  have h := Short.append_row h ticket1 (by decide)
  have h := Short.append_row h ticket2 (by decide)
  have h := Short.append_row h ticket3 (by decide)
  have h := Short.append_row h ticket4 (by decide)
  have h := Short.append_row h ticket5 (by decide)
  have h := Short.append_row h ticket6 (by decide)
  have h := Short.append_row h ticket7 (by decide)
  have h := Short.append_row h ticket8 (by decide)
  have h := Short.append_row h ticket9 (by decide)
  have h := Short.append_row h ticket10 (by decide)
  have h := Short.append_row h ticket11 (by decide)
  have h := Short.append_row h ticket12 (by decide)
  have h := Short.append_row h ticket13 (by decide)
  have h := Short.append_row h ticket14 (by decide)
  have h := Short.append_row h ticket15 (by decide)
  have h := Short.append_row h ticket16 (by decide)
  have h := Short.append_row h ticket17 (by decide)
  have h := Short.append_row h ticket18 (by decide)
  have h := Short.append_row h ticket19 (by decide)
  have h := Short.append_row h ticket20 (by decide)
  have h := Short.append_row h ticket21 (by decide)
  have h := Short.append_row h ticket22 (by decide)
  have h := Short.append_row h ticket23 (by decide)
  have h := Short.append_row h ticket24 (by decide)
  have h := Short.append_row h ticket25 (by decide)
  have h := Short.append_row h ticket26 (by decide)
  have h := Short.append_row h ticket27 (by decide)
  have h := Short.append_row h ticket28 (by decide)
  have h := Short.append_row h ticket29 (by decide)
  have h := Short.append_row h ticket30 (by decide)
  have h := Short.append_row h ticket31 (by decide)
  have h := Short.append_row h ticket32 (by decide)
  have h := Short.append_row h ticket33 (by decide)
  have h := Short.append_row h ticket34 (by decide)
  have h := Short.append_row h ticket35 (by decide)
  have h := Short.append_row h ticket36 (by decide)
  have h := Short.append_row h ticket37 (by decide)
  have h := Short.append_row h ticket38 (by decide)
  have h := Short.append_row h ticket39 (by decide)
  have h := Short.append_row h ticket40 (by decide)
  have h := Short.append_row h ticket41 (by decide)
  have h := Short.append_row h ticket42 (by decide)
  have h := Short.append_row h ticket43 (by decide)
  have h := Short.append_row h ticket44 (by decide)
  have h := Short.append_row h ticket45 (by decide)
  have h := Short.append_row h ticket46 (by decide)
  have h := Short.append_row h ticket47 (by decide)
  have h := Short.append_row h ticket48 (by decide)
  have h := Short.append_row h ticket49 (by decide)
  have h := Short.append_row h ticket50 (by decide)
  have h := Short.append_row h ticket51 (by decide)
  have h := Short.append_row h ticket52 (by decide)
  have h := Short.append_row h ticket53 (by decide)
  have h := Short.append_row h ticket54 (by decide)
  exact Short.finish h

end Zolotarev.Four
