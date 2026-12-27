import JointEntropy.CutDefs
import JointEntropy.GridBox

/-! The vector used in the cycle settlement is constant on each actual
open grid cell, even though its entries depend on the entire region.
Sections through an occupied cell have positive length. -/
namespace JointEntropy.Grid
open MeasureTheory Set Function

variable {d m : ℕ}

theorem lengths_on_box (A : Set (Cell d m)) (k : Fin (d+1))
    {u : Cell d m} {x : Pt d} (hx : x ∈ box u) :
    lengths k (region A) x =
      k.insertNth 1 (fun i => correctedLengthAt 0.173 (strip (line A i u))) := by
  have he (i : Fin d) : fiber (region A) i x = strip (line A i u) :=
    region_line A i hx
  simp only [lengths, he]

private theorem corrected_strip_mem [NeZero m] {A : Set (Cell d m)}
    {u : Cell d m} (hu : u ∈ A) (i : Fin d) :
    correctedLengthAt 0.173 (strip (line A i u)) ∈ Ioc (0:ℝ) 1 := by
  let L := line A i u
  have hne : L.Nonempty := ⟨u i, by simpa [L, line, update_eq_self] using hu⟩
  have hpos : 0 < frac L := div_pos (Nat.cast_pos.mpr ((Set.ncard_pos L.toFinite).mpr hne))
    (Nat.cast_pos.mpr (NeZero.pos m))
  have hδ := (height_at_bounds (by norm_num : (0.173:ℝ) ∈ Icc (1/6) 0.173) (strip L)).1
  have hc := Real.log_pos (by norm_num : (1:ℝ) < 2)
  change correctedLengthAt 0.173 (strip L) ∈ Ioc (0:ℝ) 1
  rw [correctedLengthAt, strip_volume]
  refine ⟨mul_pos hpos (Real.exp_pos _), ?_⟩
  refine (mul_le_of_le_one_right hpos.le (Real.exp_le_one_iff.mpr ?_)).trans (frac_mem L).2
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hpos.le

theorem lengths_mem [NeZero m] (A : Set (Cell d m)) (k : Fin (d+1)) {x : Pt d}
    (hx : x ∈ region A) :
    lengths k (region A) x k = 1 ∧ ∀ i, lengths k (region A) x i ∈ Ioc (0:ℝ) 1 := by
  obtain ⟨u, hu, hx'⟩ := mem_region.mp hx
  rw [lengths_on_box A k hx']
  refine ⟨Fin.insertNth_apply_same .., k.forall_iff_succAbove.mpr ⟨?_, ?_⟩⟩
  · rw [Fin.insertNth_apply_same]
    exact right_mem_Ioc.mpr zero_lt_one
  · intro i
    rw [Fin.insertNth_apply_succAbove]
    exact corrected_strip_mem hu i

/-- No measurability of f is needed: only finitely many values are used. -/
theorem lengths_integrable (A : Set (Cell d m)) (k : Fin (d+1)) (f : Pt (d+1) → ℝ) :
    IntegrableOn (fun x => f (lengths k (region A) x)) (region A) := by
  rw [region, integrableOn_finite_biUnion A.toFinite]
  intro u _
  have hf : volume (box u) ≠ ⊤ :=
    measure_ne_top_of_subset (box_sub_unit u) (by rw [unit_volume]; simp)
  let L : Pt (d+1) := k.insertNth 1 (fun i => correctedLengthAt 0.173 (strip (line A i u)))
  refine (integrableOn_const (C := f L) hf).congr_fun ?_ (box_measurable u)
  intro x hx
  exact congrArg f (lengths_on_box A k hx).symm

end JointEntropy.Grid
