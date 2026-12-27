import JointEntropy.HexGridTest

/-! Actual section lengths on the original grid with displacement 0.157.
The corrected length is constant on every cell, and positive on occupied
cells. The case of an empty section never requires cancellation. -/
noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid.Six
variable {d m : ℕ}

def cellLength (A : Set (Cell d m)) (x : Cell d m) (j : Fin d) :=
  correctedLengthAt 0.157 (strip (line A j x))

theorem lengths_on_box (A : Set (Cell d m)) (k : Fin (d+1))
    {u : Cell d m} {x : Pt d} (hx : x ∈ box u) :
    lengths k (region A) x =
      k.insertNth 1 (fun i => correctedLengthAt 0.157 (strip (line A i u))) := by
  have he (i : Fin d) : fiber (region A) i x = strip (line A i u) :=
    region_line A i hx
  simp only [lengths, he]

private theorem corrected_strip_mem [NeZero m] {A : Set (Cell d m)}
    {u : Cell d m} (hu : u ∈ A) (i : Fin d) :
    correctedLengthAt 0.157 (strip (line A i u)) ∈ Ioc (0:ℝ) 1 := by
  let L := line A i u
  have hne : L.Nonempty := ⟨u i, by simpa [L, line, update_eq_self] using hu⟩
  have hpos : 0 < frac L := div_pos (Nat.cast_pos.mpr ((Set.ncard_pos L.toFinite).mpr hne))
    (Nat.cast_pos.mpr (NeZero.pos m))
  have hδ := (Hex.height_bounds (strip L)).1
  have hc := Real.log_pos (by norm_num : (1:ℝ) < 2)
  change correctedLengthAt 0.157 (strip L) ∈ Ioc (0:ℝ) 1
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
  let L : Pt (d+1) := k.insertNth 1 (fun i => correctedLengthAt 0.157 (strip (line A i u)))
  refine (integrableOn_const (C := f L) hf).congr_fun ?_ (box_measurable u)
  intro x hx
  exact congrArg f (lengths_on_box A k hx).symm

theorem lengths_integral [NeZero m] (A : Set (Cell d m)) (k : Fin (d+1)) (f : Pt (d+1) → ℝ) :
    (m:ℝ)^d * (∫ x in region A, f (lengths k (region A) x)) =
    weightSum (fun x => f (k.insertNth 1 (cellLength A x))) A := by
  rw [← region_avg_integrable A (lengths_integrable A k f), weightSum_eq, weightSum_eq]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [avg_eq_box]
  have he : (∫ y in box x, f (lengths k (region A) y)) =
      ∫ _ in box x, f (k.insertNth 1 (cellLength A x)) :=
    setIntegral_congr_fun (box_measurable x) fun _ hy => congrArg f (lengths_on_box A k hy)
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  rw [he, setIntegral_const, box_volume, smul_eq_mul, ← mul_assoc, one_div,
    mul_inv_cancel₀ (pow_pos hm d).ne', one_mul]

/-- Any weight constant along each track has the same normalization. -/
private theorem cell_fold (A : Set (Cell (d+1) m)) (i : Fin (d+1))
    (f : Cell (d+1) m → ℝ) (g : Cell d m → ℝ)
    (h : ∀ x j, f (i.insertNth j x) = g x) :
    (∑ x, volume.real (tracks A i x) * g x) = 1/(m:ℝ) * weightSum f A := by
  let e : Cell d m × Fin m ≃ Cell (d+1) m :=
    (Equiv.prodComm _ _).trans (Fin.insertNthEquiv (fun _ => Fin m) i)
  rw [weightSum, ← e.sum_comp (A.indicator f), Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hs : (∑ j, A.indicator f (i.insertNth j x)) =
      ((slices A i x).ncard:ℝ) * g x := by
    have he (j : Fin m) :
        A.indicator f (i.insertNth j x) = (slices A i x).indicator (fun _ => g x) j := by
      simp only [indicator_apply, h, slices, mem_ofPred_eq]
    simp_rw [he]
    simpa [ncard_eq_toFinset_card'] using
      Finset.sum_indicator_subset (fun _ => g x) (Finset.subset_univ (slices A i x).toFinset)
  change volume.real (tracks A i x) * g x =
    1/(m:ℝ) * ∑ j, A.indicator f (i.insertNth j x)
  rw [tracks, strip_volume, frac, hs]
  ring

/-- The row's corrected length is independent of the inserted cell.
No cancellation by a possibly vanishing corrected length is needed. -/
theorem cell_recess [NeZero m] (A : Set (Cell (d+1) m)) (i : Fin (d+1)) :
    recess (tracks A i) =
      1/(m:ℝ) * weightSum (fun x => 1/cellLength A x i) A := by
  have hl (x : Cell d m) (j : Fin m) :
      line A i (i.insertNth j x) = slices A i x := by
    ext t
    simp [line, slices]
  have h (x : Cell d m) (j : Fin m) :
      1/cellLength A (i.insertNth j x) i = 1/correctedLengthAt 0.157 (tracks A i x) := by
    rw [cellLength, hl, tracks]
  rw [← cell_fold A i (fun x => 1/cellLength A x i)
    (fun x => 1/correctedLengthAt 0.157 (tracks A i x)) h, recess, weightSum, indicator_univ]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_one_div]

end JointEntropy.Grid.Six
