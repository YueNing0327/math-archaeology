import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
The finite labelled compression inequality, shorter.md §2, also applicable
to the total compensated price F + G of ten-compression.md. Compression
does not change the labels or the column set function. No ordering of
points on the physical axis is used to break ties among row lengths.
-/
noncomputable section
namespace JointEntropy
open MeasureTheory Set
open scoped Classical

variable {ι : Type*} {I : ι → Set ℝ}

/-- The same row index is retained when a row is replaced by a prefix. -/
def packedRows (I : ι → Set ℝ) (j : ι) : Set ℝ := Ioo 0 (volume.real (I j))

theorem packedRows_length (I : ι → Set ℝ) (j : ι) :
    volume.real (packedRows I j) = volume.real (I j) := by
  rw [packedRows, Real.volume_real_Ioo, sub_zero, max_eq_left measureReal_nonneg]

/-- An arbitrary signed column price vanishing off the rows is integrable.
In the induction, the branch inside I j pays F {j} plus a normalized
price on the remaining indices. -/
private theorem active_integrable_aux [DecidableEq ι] (U : Finset ι)
    (F : Finset ι → ℝ) (h0 : F ∅ = 0)
    (hm : ∀ j, MeasurableSet (I j)) (hf : ∀ j, volume (I j) ≠ ⊤) :
    Integrable (fun x => F (U.filter fun j => x ∈ I j)) volume := by
  induction U using Finset.induction_on generalizing F with
  | empty => simp [h0]
  | @insert j U _ ih =>
    let G (S : Finset ι) := F (insert j S) - F {j}
    have hin : IntegrableOn (fun x => G (U.filter fun k => x ∈ I k) + F {j}) (I j) volume :=
      (ih G (by simp [G])).integrableOn.add (integrableOn_const (hf j))
    have hout := (ih F h0).integrableOn (s := (I j)ᶜ)
    refine (Integrable.piecewise (hm j).nullMeasurableSet hin hout).congr ?_
    filter_upwards with x
    by_cases hx : x ∈ I j <;> simp [Set.piecewise, Finset.filter_insert, hx, G]

/-- The marginal of a shortest row against all preceding rows is the
largest possible marginal by supermodularity. This gives a linear upper
bound which is exact on every strict superlevel set of the row weights,
even when the minimum weight has ties. -/
theorem supermodular_majorant [DecidableEq ι]
    (U : Finset ι) (w : ι → ℝ) (F : Finset ι → ℝ) (h0 : F ∅ = 0)
    (hs : ∀ A B, F A + F B ≤ F (A ∪ B) + F (A ∩ B)) :
    ∃ c : ι → ℝ, (∀ S ⊆ U, F S ≤ ∑ j ∈ S, c j) ∧
      (∀ x : ℝ, F (U.filter (fun j => x < w j)) =
        ∑ j ∈ U.filter (fun j => x < w j), c j) := by
  induction U using Finset.induction_on_min_value w with
  | empty => exact ⟨fun _ => 0, by simp [h0]⟩
  | insert i U hi hmin ih =>
    obtain ⟨c, hdom, heq⟩ := ih
    let d (j : ι) := if j = i then F (insert i U) - F U else c j
    have hd : d i = F (insert i U) - F U := ite_eq_left rfl
    have hsum (S : Finset ι) (hS : S ⊆ U) : ∑ j ∈ S, d j = ∑ j ∈ S, c j := by
      refine Finset.sum_congr rfl fun j hj => ite_eq_right ?_
      exact fun h => hi (h ▸ hS hj)
    refine ⟨d, ?_, ?_⟩
    · intro S hS
      by_cases h : i ∈ S
      · have he := Finset.subset_insert_iff.mp hS
        have hstep := hs (insert i (S.erase i)) U
        rw [Finset.insert_union, Finset.union_eq_right.mpr he,
          Finset.insert_inter_of_notMem hi, Finset.inter_eq_left.mpr he,
          Finset.insert_erase h] at hstep
        rw [← Finset.insert_erase h, Finset.sum_insert (Finset.notMem_erase _ _),
          Finset.insert_erase h, hd, hsum _ he]
        linarith only [hstep, hdom _ he]
      · have he := (Finset.subset_insert_iff_of_notMem h).mp hS
        rw [hsum _ he]
        exact hdom _ he
    · intro x
      rw [Finset.filter_insert]
      by_cases h : x < w i
      · have hall : U.filter (fun j => x < w j) = U :=
          Finset.filter_eq_self.mpr fun j hj => h.trans_le (hmin j hj)
        have hU := heq x
        rw [hall] at hU
        rw [ite_eq_left h, hall, Finset.sum_insert hi, hd, hsum U (Finset.Subset.refl _)]
        linarith only [hU]
      · rw [ite_eq_right h, hsum _ (Finset.filter_subset _ _)]
        exact heq x

variable [Fintype ι]

/-- The set of labels occupied in a single column. -/
def activeRows (I : ι → Set ℝ) (x : ℝ) : Finset ι :=
  Finset.univ.filter fun j => x ∈ I j

@[simp] theorem mem_activeRows {x : ℝ} {j : ι} :
    j ∈ activeRows I x ↔ x ∈ I j := by simp [activeRows]

theorem activeRows_integrable (F : Finset ι → ℝ) (h0 : F ∅ = 0)
    (hm : ∀ j, MeasurableSet (I j)) (hf : ∀ j, volume (I j) ≠ ⊤) :
    Integrable (fun x => F (activeRows I x)) volume :=
  active_integrable_aux Finset.univ F h0 hm hf

/-- A linear price only depends on the length of each labelled row. -/
theorem linear_price_integral (c : ι → ℝ) (hm : ∀ j, MeasurableSet (I j))
    (hf : ∀ j, volume (I j) ≠ ⊤) :
    (∫ x, ∑ j ∈ activeRows I x, c j) = ∑ j, volume.real (I j) * c j := by
  let f (j : ι) : ℝ → ℝ := (I j).indicator (fun _ => c j)
  have hfi (j : ι) (_ : j ∈ (Finset.univ : Finset ι)) : Integrable (f j) volume :=
    (integrable_indicator_iff (hm j)).mpr (integrableOn_const (hf j))
  have he (x : ℝ) : (∑ j ∈ activeRows I x, c j) = ∑ j, f j x := by
    simp [activeRows, Finset.sum_filter, f, Set.indicator_apply]
  simp_rw [he]
  rw [integral_finsetSum Finset.univ hfi]
  exact Finset.sum_congr rfl fun j _ => by
    unfold f
    rw [integral_indicator_const _ (hm j), smul_eq_mul]

private theorem packed_saturation (F : Finset ι → ℝ) (h0 : F ∅ = 0) {c : ι → ℝ}
    (h : ∀ x : ℝ, F (Finset.univ.filter (fun j => x < volume.real (I j))) =
      ∑ j ∈ Finset.univ.filter (fun j => x < volume.real (I j)), c j)
    (x : ℝ) :
    F (activeRows (packedRows I) x) = ∑ j ∈ activeRows (packedRows I) x, c j := by
  by_cases hx : 0 < x
  · simpa only [activeRows, packedRows, mem_Ioo, hx, true_and] using h x
  · simp [activeRows, packedRows, hx, h0]

/-- Supermodular compression for a finite label type. There is no condition
on the sign of the price or its marginals, and no common support is needed. -/
theorem compress_sort_finite [DecidableEq ι] (F : Finset ι → ℝ) (h0 : F ∅ = 0)
    (hs : ∀ A B, F A + F B ≤ F (A ∪ B) + F (A ∩ B))
    (hm : ∀ j, MeasurableSet (I j)) (hf : ∀ j, volume (I j) ≠ ⊤) :
    Integrable (fun x => F (activeRows I x)) volume ∧
    Integrable (fun x => F (activeRows (packedRows I) x)) volume ∧
    (∫ x, F (activeRows I x)) ≤ ∫ x, F (activeRows (packedRows I) x) := by
  have hm' : ∀ j, MeasurableSet (packedRows I j) := fun _ => measurableSet_Ioo
  have hf' : ∀ j, volume (packedRows I j) ≠ ⊤ := fun _ => measure_Ioo_lt_top.ne
  have hi := activeRows_integrable F h0 hm hf
  refine ⟨hi, activeRows_integrable F h0 hm' hf', ?_⟩
  obtain ⟨c, hdom, heq⟩ := supermodular_majorant Finset.univ
    (fun j => volume.real (I j)) F h0 hs
  have hc := activeRows_integrable (fun S => ∑ j ∈ S, c j) (by simp) hm hf
  refine (integral_mono hi hc (fun _ => hdom _ (Finset.subset_univ _))).trans_eq ?_
  simp_rw [packed_saturation F h0 heq]
  rw [linear_price_integral c hm hf, linear_price_integral c hm' hf']
  simp_rw [packedRows_length]

/-- Bounded-window version for labelled finite grids, shorter.md (4).
The same F on both sides keeps all original price labels frozen. -/
theorem compress_sort [DecidableEq ι] {R : ℝ} (F : Finset ι → ℝ) (h0 : F ∅ = 0)
    (hs : ∀ A B, F A + F B ≤ F (A ∪ B) + F (A ∩ B))
    (hm : ∀ j, MeasurableSet (I j)) (hb : ∀ j, I j ⊆ Ioo 0 R) :
    Integrable (fun x => F (activeRows I x)) volume ∧
    Integrable (fun x => F (activeRows (packedRows I) x)) volume ∧
    (∫ x, F (activeRows I x)) ≤ ∫ x, F (activeRows (packedRows I) x) :=
  compress_sort_finite F h0 hs hm
    (fun j => measure_ne_top_of_subset (hb j) measure_Ioo_lt_top.ne)

end JointEntropy
