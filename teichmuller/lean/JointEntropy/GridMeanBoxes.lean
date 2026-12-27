import JointEntropy.GridResample
import JointEntropy.GridStrip
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

/-! The same affine change of variables is used for every physical cell. -/
open MeasureTheory Set Function
namespace JointEntropy.Grid

variable {d m : ℕ}

theorem box_measurable (x : Cell d m) : MeasurableSet (box x) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

theorem box_sub_unit (x : Cell d m) : box x ⊆ unit d :=
  fun _ h k hk => segment_sub _ (h k hk)

theorem box_disjoint {x y : Cell d m} (h : x ≠ y) : Disjoint (box x) (box y) := by
  apply Set.disjoint_left.mpr
  intro z hx hy
  exact h (funext fun k => by_contra fun hne =>
    Set.disjoint_left.mp (segment_disjoint hne) (hx k (mem_univ k)) (hy k (mem_univ k)))

theorem point_preimage [NeZero m] (x : Cell d m) : point x ⁻¹' box x = unit d := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  ext u
  simp only [mem_preimage, box, unit, mem_univ_pi, segment, point, mem_Ioo,
    div_lt_div_iff_of_pos_right hm, lt_add_iff_pos_right, add_lt_add_iff_left]

/-- Each parameterized cell average is the physical integral times m^d,
including the empty product when d = 0. -/
theorem avg_eq_box [NeZero m] (x : Cell d m) (f : Pt d → ℝ) :
    avg x f = (m:ℝ)^d * ∫ u in box x, f u := by
  let z : Pt d := fun i => (x i).val
  let g (u : Pt d) := (box x).indicator f ((m:ℝ)⁻¹ • u)
  have he : (unit d).indicator (f ∘ point x) = fun u => g (z + u) := by
    ext u
    rw [← point_preimage x, indicator_comp_right]
    have hpt : point x u = (m:ℝ)⁻¹ • (z + u) := by
      ext i
      simp only [point, Pi.smul_apply, smul_eq_mul, Pi.add_apply, z, div_eq_inv_mul]
    rw [hpt]
  change (∫ u in unit d, (f ∘ point x) u) = _
  rw [← integral_indicator (unit_measurable d), he, integral_add_left_eq_self]
  unfold g
  rw [Measure.integral_comp_inv_smul_of_nonneg _ _ (Nat.cast_nonneg m),
    integral_indicator (box_measurable x), smul_eq_mul]
  simp only [Pt, Module.finrank_pi, Fintype.card_fin]

end JointEntropy.Grid
