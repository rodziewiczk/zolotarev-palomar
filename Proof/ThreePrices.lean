module

public import Proof.ThreePrice0
public import Proof.ThreePrice1
public import Proof.ThreePrice2
public import Proof.ThreePrice3
public import Proof.ShortPrices

@[expose] public section

namespace Zolotarev.Three
open Zolotarev.Short

def rules : List Rule := [
  ⟨94,31300000000,376150000000⟩,
  ⟨81,23320000000,345150000000⟩,
  ⟨77,22120000000,319150000000⟩,
  ⟨75,21850000000,309150000000⟩]

set_option maxHeartbeats 1500000 in

theorem prices : Prices 0 rules := by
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
  exact Short.finish h

end Zolotarev.Three
