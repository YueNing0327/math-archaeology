import JointEntropy.MinAxisPlaneDefs
import JointEntropy.MinAxisFuel
import JointEntropy.MinAxisGood

/-! Each bad track uses the actual normalized bad width. Only the
small-width branch draws cross-axis credit. In the other branch the
moment plus the triangular aid already covers the angular cap. -/
open Set MeasureTheory
open scoped Classical
namespace JointEntropy.Grid.MinAxis
open Quart Site JointEntropy.Cross

variable {m : ℕ} {p x z : ℝ}

private theorem top_nonneg (x : ℝ) (I : Rows m) : 0 ≤ goodTop x I :=
  le_csSup ((finite_range _).insert _).bddAbove (mem_insert _ _)

private theorem positive_budget (hx : 0 < x) {I : Rows m} {i : Fin m}
    (hi : i ∈ poor I) : 0 < budget x I := by
  have hp : 0 < (poor I).ncard := (ncard_pos (poor I).toFinite).mpr ⟨i,hi⟩
  unfold budget nlen frac
  exact div_pos (div_pos (Nat.cast_pos.mpr hp)
    (Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt))) hx

theorem credit_int (hx : 0 < x) (I : Rows m) (i : Fin m) :
    IntegrableOn (credit x I i) (Ioi (0:ℝ)) := by
  unfold credit
  by_cases h : bad (I i) ∧ budget x I ≤ 0.71
  · simp only [ite_eq_left h]
    exact fuel_int (stretch_track hx (bad_nonempty h.1))
      ⟨positive_budget hx (I := I) (i := i) h.1, h.2⟩ (top_nonneg x I)
  · simp only [ite_eq_right h]
    exact integrable_zero _ _ _

theorem line_cap (hx : 0 < x) (hz : 0 < z) (hp : p ∈ Ioc (1:ℝ) P)
    (I : Rows m) (i : Fin m) (hi : i ∈ poor I) :
    angle p (stretch x (I i)) + escrow z ≤ z + aid (budget x I) z +
      (∫ y in Ioi (0:ℝ), if z < min 1 y then credit x I i y else 0) := by
  have hi' : bad (I i) := hi
  have ht := stretch_track hx (bad_nonempty hi')
  by_cases hb : budget x I ≤ 0.71
  · simp only [credit, ite_eq_left (And.intro hi' hb)]
    exact fuel_track ht hp ⟨positive_budget hx hi,hb⟩ (top_nonneg x I) hz
  · simp only [credit, hb, and_false, ite_false, ite_self, integral_zero, add_zero, aid]
    have hcap := (angle_cap ht hp).1
    unfold escrow
    split
    · linarith only [hcap, le_max_left (0:ℝ) (budget x I-z)]
    · linarith only [hcap, hb, le_max_right (0:ℝ) (budget x I-z)]

/-- No reached hole or remote occupied cell survives beyond the last
scaled grid endpoint. Equality at the endpoint is included. -/
theorem clip_credit (hx : x ∈ Ioc (0:ℝ) 1) (I : Rows m) (i : Fin m)
    {y : ℝ} (_hy : 0 < y) (ho : 1/x ≤ y) : credit x I i y = 0 := by
  have hy : 1 ≤ y := ((one_le_div hx.1).mpr hx.2).trans ho
  have ho' : y ∉ stretch x (I i) := by
    intro h
    have hm : y*x ∈ strip (I i) := by simpa [stretch, dilation] using h
    exact (strip_sub _ hm).2.not_ge ((div_le_iff₀ hx.1).mp ho)
  simp [credit, fuel, ho', hy.not_gt]

end JointEntropy.Grid.MinAxis
