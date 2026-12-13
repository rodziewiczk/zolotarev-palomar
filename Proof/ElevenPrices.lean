module

public import Proof.ElevenPrice0
public import Proof.SmallPrices

@[expose] public section

namespace Zolotarev.Eleven
open Zolotarev.Small

theorem prices : Prices 8 := by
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
  have h := append_row h ticket11 (by decide)
  have h := append_row h ticket12 (by decide)
  have h := append_row h ticket13 (by decide)
  have h := append_row h ticket14 (by decide)
  have h := append_row h ticket15 (by decide)
  have h := append_row h ticket16 (by decide)
  have h := append_row h ticket17 (by decide)
  have h := append_row h ticket18 (by decide)
  have h := append_row h ticket19 (by decide)
  have h := append_row h ticket20 (by decide)
  exact finish h

end Zolotarev.Eleven
