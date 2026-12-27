import JointEntropy.GridDefs
import JointEntropy.GridStrip
import JointEntropy.GridResample
import JointEntropy.GridMeanBoxes

/-! Unions of the actual open grid cells. Their normalized sums are
identities of integrals, not samples of the integrands. -/
noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid

variable {d m : ℕ} {f : Pt d → ℝ}

def region (A : Set (Cell d m)) : Set (Pt d) := ⋃ x ∈ A, box x

theorem mem_region {A : Set (Cell d m)} {u : Pt d} :
    u ∈ region A ↔ ∃ x ∈ A, u ∈ box x := by simp [region]

theorem region_measurable (A : Set (Cell d m)) : MeasurableSet (region A) :=
  MeasurableSet.biUnion (Set.to_countable _) fun x _ => box_measurable x

theorem region_sub (A : Set (Cell d m)) : region A ⊆ unit d := by
  intro u hu
  obtain ⟨x, _, hx⟩ := mem_region.mp hu
  exact box_sub_unit x hx

theorem box_avg [NeZero m] (x : Cell d m) (_hf : Continuous f) :
    avg x f = (m:ℝ)^d * ∫ y in box x, f y :=
  avg_eq_box x f

theorem region_box_integral (A : Set (Cell d m)) {f : Pt d → ℝ}
    (hf : IntegrableOn f (region A)) :
    (∫ u in region A, f u) = ∑ x ∈ A.toFinset, ∫ u in box x, f u := by
  have heq : region A = ⋃ x ∈ A.toFinset, box x := by simp [region]
  rw [heq]
  refine integral_biUnion_finset _ (fun x _ => box_measurable x)
    (fun _ _ _ _ h => box_disjoint h) fun x hx => hf.mono_set ?_
  exact fun _ hu => mem_region.mpr ⟨x, Set.mem_toFinset.mp hx, hu⟩

theorem region_avg_integrable [NeZero m] (A : Set (Cell d m))
    (hf : IntegrableOn f (region A)) :
    weightSum (fun x => avg x f) A = (m:ℝ)^d * ∫ u in region A, f u := by
  have hs : weightSum (fun x => avg x f) A = ∑ x ∈ A.toFinset, avg x f := by
    simpa only [weightSum, Set.coe_toFinset] using
      Finset.sum_indicator_subset (fun x : Cell d m => avg x f)
        (Finset.subset_univ A.toFinset)
  rw [hs, region_box_integral A hf, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => avg_eq_box x f

theorem region_avg [NeZero m] (A : Set (Cell d m)) (hf : Continuous f) :
    weightSum (fun x => avg x f) A = (m:ℝ)^d * ∫ u in region A, f u :=
  region_avg_integrable A ((unit_integrable hf).mono_set (region_sub A))

theorem box_volume [NeZero m] (x : Cell d m) : volume.real (box x) = 1/(m:ℝ)^d := by
  have h := avg_eq_box x (fun _ => 1)
  rw [avg, setIntegral_const, setIntegral_const, measureReal_def, unit_volume,
    ENNReal.toReal_one, one_smul, smul_eq_mul, mul_one] at h
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  rw [eq_div_iff (pow_ne_zero d hm.ne'), mul_comm, ← h]

/-- The whole coordinate line through a cell is exactly the strip of
the corresponding discrete line. Membership of the base cell in A is
not needed. -/
theorem region_line (A : Set (Cell d m)) (k : Fin d) {x : Cell d m} {u : Pt d}
    (hu : u ∈ box x) : {t | update u k t ∈ region A} = strip (line A k x) := by
  ext t
  rw [mem_ofPred_eq, mem_region, mem_strip]
  constructor
  · rintro ⟨y,hy,hw⟩
    have he : update x k (y k) = y := by
      funext j
      by_cases h : j = k
      · subst j; rw [update_self]
      · rw [update_of_ne h]
        have hj := hw j (mem_univ _)
        rw [update_of_ne h] at hj
        by_contra hne
        exact Set.disjoint_left.mp (segment_disjoint hne) (hu j (mem_univ _)) hj
    refine ⟨y k, ?_, ?_⟩
    · change update x k (y k) ∈ A
      rwa [he]
    · simpa only [update_self] using hw k (mem_univ _)
  · rintro ⟨i,hi,ht⟩
    refine ⟨update x k i, hi, ?_⟩
    intro j _
    by_cases h : j = k
    · subst j
      simpa only [update_self] using ht
    · simpa only [update_of_ne h] using hu j (mem_univ _)

theorem region_volume [NeZero m] (A : Set (Cell d m)) :
    volume.real (region A) = (A.ncard:ℝ)/(m:ℝ)^d := by
  have hi := (unit_integrable (d := d) (continuous_const (y := (1:ℝ)))).mono_set (region_sub A)
  have h := region_box_integral A hi
  simp only [setIntegral_const, smul_eq_mul, mul_one, box_volume,
    Finset.sum_const, nsmul_eq_mul] at h
  rw [h, Set.ncard_eq_toFinset_card A, Set.Finite.toFinset_eq_toFinset]
  ring

/-- Grid hyperplanes are omitted by all open cells but have zero mass. -/
theorem region_univ [NeZero m] :
    region (univ : Set (Cell d m)) =ᵐ[volume] unit d := by
  have ht : volume (unit d) ≠ ⊤ := by rw [unit_volume]; simp
  refine ae_eq_of_subset_of_measure_ge (region_sub _) ?_
    (region_measurable _).nullMeasurableSet ht
  apply le_of_eq
  apply (measureReal_eq_measureReal_iff ht (measure_ne_top_of_subset (region_sub _) ht)).mp
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  rw [region_volume, measureReal_def, unit_volume, ENNReal.toReal_one, Set.ncard_univ]
  simp only [Cell, Nat.card_fun, Nat.card_fin, Nat.cast_pow, div_self (pow_ne_zero d hm.ne')]

end JointEntropy.Grid

