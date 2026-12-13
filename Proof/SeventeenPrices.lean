module

public import Proof.SeventeenPrice0
public import Proof.SmallPrices

@[expose] public section

namespace Zolotarev.Seventeen
open Zolotarev.Small

theorem prices : Prices 14 := by
  have h := first_row ticket0 (by decide)
  have h := append_row h ticket1 (by decide)
  have h := append_row h ticket2 (by decide)
  have h := append_row h ticket3 (by decide)
  have h := append_row h ticket4 (by decide)
  have h := append_row h ticket5 (by decide)
  have h := append_row h ticket6 (by decide)
  have h := append_row h ticket7 (by decide)
  have h := append_row h ticket8 (by decide)
  have h := append_row h ticket9 (by decide)
  have h := append_row h ticket10 (by decide)
  exact finish h

end Zolotarev.Seventeen
