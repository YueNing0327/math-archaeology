/-
SPDX-License-Identifier: Apache-2.0
Sharp erasure and false-reading guarantee, including the converse for arbitrary classifiers.
-/
import Cuts

namespace DeskChart
open scoped Classical

variable {ι J : Type*} {K : Type} [Field K]

/-- Rows are individual observations. Repeated endpoints are allowed. -/
noncomputable def positives (D : Plan ι J) (M : ι → Mat K) : Finset J :=
  D.rows.filter fun j => readout (M (D.left j)) (M (D.right j)) ≠ 0

/-- Erasures are marked; remaining false negatives and false positives share a budget. -/
def Observed (rows truth lost reported : Finset J) (b e : ℕ) : Prop :=
  lost ⊆ rows ∧ reported ⊆ rows ∧ Disjoint lost reported ∧ lost.card ≤ b ∧
  ((truth \ lost) \ reported).card + (reported \ truth).card ≤ e

theorem confusion (rows X : Finset J) (sub : X ⊆ rows) (b e : ℕ) :
    (∃ lost report, Observed rows ∅ lost report b e ∧ Observed rows X lost report b e)
    ↔ X.card ≤ b + 2*e := by
  constructor
  · rintro ⟨lost,report,⟨_,_,_,_,u⟩,⟨_,_,_,v,w⟩⟩
    simp at u
    have l : X.card ≤ (X \ lost).card + lost.card := Finset.card_le_card_sdiff_add_card
    have r : (X \ lost).card ≤ ((X \ lost) \ report).card + report.card :=
      Finset.card_le_card_sdiff_add_card
    omega
  · intro size
    obtain ⟨lost,ls,lc⟩ := Finset.exists_subset_card_eq (min_le_right b X.card)
    obtain ⟨report,rs,rc⟩ := Finset.exists_subset_card_eq (min_le_right e (X \ lost).card)
    have rx : report ⊆ X := rs.trans Finset.sdiff_subset
    have apart : Disjoint lost report := Finset.disjoint_left.mpr fun _ hl hr =>
      (Finset.mem_sdiff.mp (rs hr)).2 hl
    have lost_n := lc.trans_le (min_le_left _ _)
    refine ⟨lost,report,⟨ls.trans sub,rx.trans sub,apart,lost_n,?_⟩,
      ⟨ls.trans sub,rx.trans sub,apart,lost_n,?_⟩⟩
    · simpa using rc.trans_le (min_le_left _ _)
    · rw [Finset.sdiff_eq_empty_iff_subset.mpr rx,Finset.card_empty,Finset.card_sdiff_of_subset rs,
          rc,Finset.card_sdiff_of_subset ls,lc]
      omega

theorem positives_card (D : Plan ι J) (unit : ∀ j ∈ D.rows, D.weight j = 1)
    (M : ι → Mat K) : (positives D M).card = bad D M := by
  unfold positives bad
  have q : ∀ j ∈ D.rows, (if readout (M (D.left j)) (M (D.right j)) ≠ 0 then D.weight j else 0) =
      if readout (M (D.left j)) (M (D.right j)) ≠ 0 then 1 else 0 :=
    fun j hj => by rw [unit j hj]
  rw [Finset.sum_congr rfl q,← Finset.sum_filter]
  simp

theorem good_zero (D : Plan ι J) {M : ι → Mat K} (ann : ∀ i j, M i * M j = 0) :
    positives D M = ∅ := by
  simp [positives,readout,pow_two,add_mul,mul_add,ann]

variable [CharP K 2]

omit [CharP K 2] in
theorem honest_axis_aux {A : Mat K} (h : A^2 = 0) : A * A = 0 :=
  (pow_two A).symm.trans h

theorem honest_axis (S : Set ι) :
    ∃ M : ι → Mat K, OnSupport S M ∧ ∀ i j, M i * M j = 0 := by
  let A := chart ((1,0) : K × K)
  have h : A ^ 2 = 0 := lands _
  have nz : A ≠ 0 := by
    intro h0
    have := congrArg (fun X : Mat K => X 0 1) h0
    simp [A,chart] at this
  let M : ι → Mat K := fun i => if i ∈ S then A else 0
  refine ⟨M,⟨?_,?_⟩,?_⟩
  · intro i; by_cases hi : i ∈ S <;> simp [M,hi,h]
  · intro i; by_cases hi : i ∈ S <;> simp [M,hi,nz]
  · intro i j; by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp [M,hi,hj,honest_axis_aux h]

variable [IsAlgClosed K]

theorem noisy_labels (D : Plan ι J) (S : Set ι) (unit : ∀ j ∈ D.rows, D.weight j = 1)
    (b e : ℕ) (gap : ∀ f : ι → Bool, Splits S f → b + 2*e < cut D S f)
    (M : ι → Mat K) (good : OnSupport S M) (lost reported : Finset J)
    (obs : Observed D.rows (positives D M) lost reported b e) :
    reported.card ≤ e ↔ ∀ i j, M i * M j = 0 := by
  constructor
  · intro h
    apply (exact_threshold (K:=K) D S (b+2*e)).mpr gap M good
    rw [← positives_card D unit M]
    apply (confusion D.rows (positives D M) (Finset.filter_subset _ _) b e).mp
    exact ⟨lost,reported,⟨obs.1,obs.2.1,obs.2.2.1,obs.2.2.2.1,by simpa using h⟩,obs⟩
  · intro ann
    have e' := obs.2.2.2.2
    simpa [good_zero D ann] using e'

/-- The decoder may use the entire observed word, including erasure locations. -/
theorem noisy_exact (D : Plan ι J) (S : Set ι) (unit : ∀ j ∈ D.rows, D.weight j = 1)
    (b e : ℕ) :
    (∃ test : Finset J → Finset J → Prop, ∀ M : ι → Mat K, OnSupport S M →
      ∀ lost reported, Observed D.rows (positives D M) lost reported b e →
        (test lost reported ↔ ∀ i j, M i * M j = 0)) ↔
      ∀ f : ι → Bool, Splits S f → b + 2*e < cut D S f := by
  constructor
  · rintro ⟨test,ok⟩
    apply (exact_threshold (K:=K) D S (b+2*e)).mp
    intro M good l
    rw [← positives_card D unit M] at l
    obtain ⟨lost,reported,h0,h⟩ :=
      (confusion D.rows (positives D M) (Finset.filter_subset _ _) b e).mpr l
    obtain ⟨base,orig,ann⟩ := honest_axis (K:=K) S
    rw [← good_zero D ann] at h0
    exact (ok M good lost reported h).mp ((ok base orig lost reported h0).mpr ann)
  · exact fun gap => ⟨fun _ r => r.card ≤ e,noisy_labels D S unit b e gap⟩

/-- Vanishing of products is equivalent to the apparent goal on all weighted sums. -/
theorem combination_iff (M : ι → Mat K) (h : ∀ i, M i^2 = 0) :
    (∀ s : Finset ι, ∀ c : ι → K, (∑ i ∈ s, c i • M i)^2 = 0) ↔
      ∀ i j, M i * M j = 0 := by
  refine ⟨?_, all_combinations M⟩
  intro all i j
  by_cases z : M i = 0
  · simp [z]
  apply (anchor_iff M h i z).mp _ i j
  intro x
  apply (one_entry_iff (h i) (h x)).mpr
  by_cases eq : i = x
  · simp [eq,CharTwo.add_self_eq_zero]
  simpa [eq] using all {i,x} (fun _ => 1)

end DeskChart
