import JointEntropy.QuartPlaneDefs
import JointEntropy.GridPrefix
import JointEntropy.KernelFront

/-! Rank-chain (13). In each open height cell the strict superlevel
set is constant, equal to the corresponding column after packing each
row to the left. No positivity of the total base fraction is assumed. -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace JointEntropy.Grid.Quart

variable {m : ℕ}

private theorem count_ones (S : Set (Fin m)) :
    (∑ i, S.indicator (fun _ => (1:ℝ)) i) = S.ncard := by
  simpa [ncard_eq_toFinset_card'] using
    Finset.sum_indicator_subset (fun _ => (1 : ℝ)) (Finset.subset_univ S.toFinset)

/-- Every row keeps its original number of cells. -/
theorem stack_mass (I : Rows m) :
    (∑ x, frac (packed I x)) = ∑ y, frac (I y) := by
  have he (x y : Fin m) : (packed I x).indicator (fun _ => (1:ℝ)) y =
      (front (I y)).indicator (fun _ => (1:ℝ)) x := by
    simp only [indicator_apply, packed, front, mem_ofPred_eq]
  rw [show (∑ x, frac (packed I x)) =
      (∑ x, ∑ y, (packed I x).indicator (fun _ => (1:ℝ)) y)/m by
    simp_rw [count_ones, Finset.sum_div, frac]]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp_rw [count_ones, front_card, Finset.sum_div, frac]

theorem stack_le (I : Rows m) (x : Fin m) : frac (packed I x) ≤ frac (deck I) := by
  have hsub : packed I x ⊆ deck I := by
    intro y hy
    have h : 0 < (I y).ncard := Nat.zero_lt_of_lt hy
    change 0 < ((I y).ncard:ℝ) / m
    exact div_pos (Nat.cast_pos.mpr h) (Nat.cast_pos.mpr (Nat.zero_lt_of_lt x.isLt))
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (ncard_le_ncard hsub)) (Nat.cast_nonneg _)

private theorem up_segment (I : Rows m) {x : Fin m} {t : ℝ} (ht : t ∈ segment x) :
    up I t = packed I x := by
  ext y
  change t < ((I y).ncard:ℝ) / m ↔ x.val < (I y).ncard
  constructor
  · intro h
    by_contra! h'
    exact (ht.1.trans h).not_ge
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr h') (Nat.cast_nonneg m))
  · intro h
    have h' : (x.val:ℝ)+1 ≤ (I y).ncard := by exact_mod_cast h
    exact ht.2.trans_le (div_le_div_of_nonneg_right h' (Nat.cast_nonneg m))

/-- The physical tail t ≥ 1 is identically zero, not an omitted part
of the integration domain. Boundary ties inside (0,1) form a null set. -/
theorem due_eq [NeZero m] {p : ℝ} (_hp : 1 < p) (I : Rows m) :
    due p I = (∑ x, frac (deck I)*kernel p (frac (packed I x)/frac (deck I)))/m := by
  let g (X : Set (Fin m)) := frac (deck I)*kernel p (frac X/frac (deck I))
  let f (t : ℝ) := g (up I t)
  have htail (t : ℝ) (ht : t ∉ Iio (1:ℝ)) : f t = 0 := by
    have he : up I t = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
      ht ((show t < frac (I y) from hy).trans_le (frac_mem _).2)
    simp [f, he, g, frac, kernel]
  have hu : strip (univ : Set (Fin m)) =ᵐ[volume] Ioo (0:ℝ) 1 := by
    have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    have h := strip_lower (A := (univ : Set (Fin m))) (fun _ _ _ _ => mem_univ _)
    simpa [frac, div_self hm] using h
  have hconst (x : Fin m) : EqOn f (fun _ => g (packed I x)) (segment x) :=
    fun _ ht => congrArg g (up_segment I ht)
  have hi (x : Fin m) : IntegrableOn f (segment x) :=
    (integrableOn_const (C := g (packed I x)) measure_Ioo_lt_top.ne).congr_fun
      (hconst x).symm (segment_measurable x)
  have he : strip (univ : Set (Fin m)) = ⋃ i : Fin m, segment i := by simp [strip]
  change (∫ t in Ioi (0:ℝ), f t) = (∑ x, g (packed I x))/m
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero htail, Measure.restrict_restrict
    measurableSet_Iio, Iio_inter_Ioi, ← setIntegral_congr_set hu, he,
    integral_iUnion_fintype segment_measurable (fun _ _ h => segment_disjoint h) hi, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [setIntegral_congr_fun (segment_measurable x) (hconst x),
    setIntegral_const, segment_length, smul_eq_mul]
  ring

end JointEntropy.Grid.Quart
