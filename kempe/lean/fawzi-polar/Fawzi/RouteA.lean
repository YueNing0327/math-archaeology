import Fawzi.ABody
import Fawzi.AChartOrig
import Fawzi.AChartInt
import Fawzi.AContact
import Fawzi.AMinimum
import Fawzi.AGridTail
import Fawzi.APadding
import Fawzi.KKTEquation

/-! Two explicit families. All variables in the two pencils are retained. -/

namespace Fawzi.A
variable {a m : ℕ}

theorem degreeOrig (ha : 0 < a) : DegreeBound (setOrig a) (target a) := by
  obtain ⟨φ, h0, ht, hs, ho⟩ := grid_minimum a false (1/4)
  obtain ⟨z, hz⟩ := contactChart_orig ha h0 ht hs ho
  apply degree_of_contact ha (bodyOrig ha).1 (by norm_num) (by norm_num) hz
  exact (grid_zero_cost ha (c := 1/4) (integral := false) (by norm_num) (by norm_num)
    ht (hs.mono fun _ h => h.1)).1

theorem degreeInt (ha : 0 < a) : DegreeBound (setInt a) (target a) := by
  obtain ⟨φ, h0, ht, hs, ho⟩ := grid_minimum a true 0
  obtain ⟨z, hz⟩ := contactChart_int ha h0 ht hs ho
  apply degree_of_contact ha (bodyInt ha).1 (by norm_num) (by norm_num) hz
  exact (grid_zero_cost ha (c := 0) (integral := true) (by norm_num) (by norm_num)
    ht (hs.mono fun _ h => h.1)).1

theorem verifiedOrig (ha : 0 < a) :
    Verified (12*a+2) (setOrig a) (pencilOrig 0) (directionsOrig a) (target a) := by
  refine ⟨realizationOrig ha, bodyOrig ha, ?_, degreeOrig ha⟩
  have hb := bodyOrig ha
  rw [setOrig_eq] at hb ⊢
  exact hasEquation_of_posDef (pencilOrig_posDef a) (realizationOrig ha).2.2.1 hb

theorem verifiedInt (ha : 0 < a) :
    Verified (12*a-2) (setInt a) (pencilInt 0) (directionsInt a) (target a) := by
  refine ⟨realizationInt a, bodyInt ha, ?_, degreeInt ha⟩
  have hb := bodyInt ha
  rw [setInt_eq] at hb ⊢
  exact hasEquation_of_posDef (pencilInt_posDef ha) (realizationInt a).2.2.1 hb

theorem all_orders_original (hm : 14 ≤ m) :
    Verified m (setOrig (origScale m))
      (padConst (m - (12 * origScale m + 2)) (pencilOrig 0))
      (padDirections (m - (12 * origScale m + 2)) (directionsOrig (origScale m)))
      (uniformTarget 625 m) :=
  pad_original hm (verifiedOrig (origScale_bounds hm).1)

theorem all_orders_integer (hm : 10 ≤ m) :
    Verified m (setInt (intScale m))
      (padConst (m - (12 * intScale m - 2)) (pencilInt 0))
      (padDirections (m - (12 * intScale m - 2)) (directionsInt (intScale m)))
      (uniformTarget 441 m) :=
  pad_integer hm (verifiedInt (intScale_bounds hm).1)

end Fawzi.A
