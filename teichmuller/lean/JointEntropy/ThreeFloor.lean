import JointEntropy.ThreeDelta
import JointEntropy.ThreeFence
import JointEntropy.ThreeDefs

/-! Remove the telescoping part of an arbitrary axis charge. A line in
the projected base contributes its actual floor price; empty lines are
removed before integration. -/
noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid.Three
variable {m : ℕ}

/-- A point is in the projected base precisely when its fiber is nonempty. -/
theorem base_iff_slice (A : Board m) (i : Fin 2) (x : Cell 1 m) :
    x ∈ base (project A) i ↔ (slices A i x).Nonempty := by
  constructor
  · rintro ⟨z, hz, hz₀⟩
    have he : i.removeNth z = x := by
      funext j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact hz₀
    refine ⟨z i, ?_⟩
    change i.insertNth (z i) x ∈ A
    rw [← he, Fin.insertNth_removeNth]
    simpa using hz
  · rintro ⟨j, hj⟩
    refine ⟨i.insertNth j x, hj, ?_⟩
    simp only [opposite, Fin.insertNth_apply_succAbove]

theorem slice_project (A : Board m) (i : Fin 2) (x : Cell 1 m) :
    slices A i x ⊆ project A i := by
  intro j hj
  exact ⟨i.insertNth j x, hj, Fin.insertNth_apply_same _ _ _⟩

private theorem floor_integrable {w : Pt 2 → ℝ} (hw : Continuous w)
    (i : Fin 2) (x : Cell 1 m) (B : Set (Fin m)) :
    let W (y : Pt 1) (t : ℝ) := w (i.insertNth t (point x y))
    IntegrableOn (fun y => W y 0) (unit 1) ∧
    IntegrableOn (fun y => fence B (W y)) (unit 1) ∧
    IntegrableOn (fun y => rise B (W y)) (unit 1) := by
  intro W
  have hpt : Continuous (point x) := by unfold point; fun_prop
  have hc (t : ℝ) : Continuous (fun y => W y t) :=
    hw.comp (continuous_const.finInsertNth i hpt)
  refine ⟨unit_integrable (hc _), unit_integrable ?_, unit_integrable ?_⟩
  · unfold fence
    exact continuous_finsetSum _ (fun _ _ => (hc _).mul continuous_const)
  · unfold rise
    apply continuous_finsetSum
    intro j _
    by_cases hj : j ∈ B
    · simp only [indicator_of_mem hj]
      exact (hc _).sub (hc _)
    · simp only [indicator_of_notMem hj]
      exact continuous_const

private theorem empty_floor (w : Pt 2 → ℝ) (i : Fin 2) (x : Cell 1 m) :
    avg x (fun y => fence (∅ : Set (Fin m)) (fun t => w (i.insertNth t y))) -
      avg x (fun y => rise (∅ : Set (Fin m)) (fun t => w (i.insertNth t y))) = 0 := by
  simp [avg, fence, rise, jump]

theorem floor_net [NeZero m] {w : Pt 2 → ℝ} (hw : Continuous w) (i : Fin 2)
    (hm : ∀ y : Pt 1, MonotoneOn (fun t => w (i.insertNth t y)) (Ici 0))
    (hn : ∀ y : Pt 1, 0 ≤ w (i.insertNth 0 y)) (A : Board m) :
    floorSum w i (project A) ≤ fenceNet w i A := by
  have hF := gridCost_fence (d := 1) w hw i A
  rw [pow_one] at hF
  rw [floorSum, weightSum, Finset.mul_sum, fenceNet, hF, delta_rise hw A i,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ base (project A) i
  · rw [indicator_of_mem hx]
    obtain ⟨h0, hf, hr⟩ := floor_integrable hw i x (slices A i x)
    unfold avg
    rw [← integral_const_mul, ← integral_sub hf hr]
    refine integral_mono (h0.const_mul _) (hf.sub hr) fun y => ?_
    exact fence_rise ((base_iff_slice A i x).mp hx) (slice_project A i x)
      (hm (point x y)) (hn (point x y))
  · have he : slices A i x = ∅ :=
      not_nonempty_iff_eq_empty.mp (mt (base_iff_slice A i x).mpr hx)
    rw [indicator_of_notMem hx, mul_zero, he, empty_floor]

end JointEntropy.Grid.Three

