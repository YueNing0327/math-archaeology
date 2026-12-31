/-
SPDX-License-Identifier: Apache-2.0
Square rigidity: equality is exactly an equally replicated complete system of
orthogonal partitions. The partition quotient, not the symbol names, is canonical.
-/
import PairPartitions

noncomputable section
namespace PairDefect
open Finset
open scoped Classical

variable {U A I : Type*} [Fintype U] [Fintype A] [Fintype I]

lemma square_block {m r : ℝ} (hr : 1 < r) (eq : m = r^2) : m / r = r := by
  rw [eq,sq,mul_div_cancel_right₀ _ (zero_lt_one.trans hr).ne']

lemma square_rate {m r s : ℝ} (hr : 1 < r) (eq : m = r^2) :
    s * (m/r-1) / (m-1) = s / (r+1) := by
  have n : 0 < m-1 := by rw [eq]; nlinarith only [hr,sq_nonneg (r-1)]
  have p : 0 < r+1 := by linarith
  rw [square_block hr eq]
  field_simp
  rw [eq]
  ring

variable (T : I → U → A)

/-- The quotient is taken by the actual partition of rows, not literal column equality. -/
def Repeated : Prop :=
  (∀ i, occupied (T i) = count A) ∧ Separated T ∧
  ∀ i, mass (partition T) i = count I / (count A + 1)

theorem repeated_of_rigid (hr : 2 ≤ Fintype.card A)
    (hm : Fintype.card U = (Fintype.card A)^2)
    (bal : Uniform T (count A)) (reg : Regular T (count A))
    (uns : Unsplittable T (count A)) : Repeated T := by
  have h : 1 < count A := Nat.one_lt_cast.mpr hr
  have m := square_rows hm
  have hi : 1 < count U := by rw [m]; nlinarith only [h,sq_nonneg (count A-1)]
  have r := square_block h m
  have sep := separated_of_large T bal uns (le_of_eq r.symm)
  refine ⟨?_,sep,?_⟩
  · intro i
    rw [← reciprocal_sum]
    simp only [bal i,r,sum_const,card_univ,nsmul_eq_mul]
    exact (div_eq_mul_inv (count U) (count A)).symm.trans r
  · intro i
    rw [class_size T hi (h.trans_eq r.symm) bal reg sep i,square_rate h m]

theorem repeated_total (rep : Repeated T) :
    pairTotal T = count I * ((count I / (count A+1) - 1) * (count U - count A)) := by
  have row (i : I) : (∑ j, if i=j then 0 else count U - pairCount T i j) =
      (count I / (count A+1) - 1) * (count U - count A) := by
    rw [← rep.2.2 i,← same_block_sum]
    apply sum_congr rfl
    intro j _
    by_cases e : i = j
    · simp [e]
    by_cases h : partition T i = partition T j
    · have eq := same_deficit T h
      unfold deficit at eq
      rw [rep.1] at eq
      simpa [e,h,pairCount] using eq
    · have eq := injective_deficit (rep.2.1 i j h)
      simpa [e,Ne.symm h,pairCount,deficit] using eq
  unfold pairTotal off
  simp only [row,sum_const,card_univ,nsmul_eq_mul]
  rfl

theorem repeated_mean (hs : 1 < count I) (hm : Fintype.card U = (Fintype.card A)^2)
    (rep : Repeated T) :
    meanDefect T = count A * (count A-1) * (count I-count A-1) /
      ((count A+1)*(count I-1)) := by
  have s := zero_lt_one.trans hs
  have q := sub_pos.mpr hs
  have r : 0 ≤ count A := by unfold count; positivity
  rw [meanDefect,repeated_total T rep,square_rows hm]
  field_simp
  ring

/-- In the active square range, there are no other extremizers. -/
theorem square_structure_iff (hr : 2 ≤ Fintype.card A)
    (hm : Fintype.card U = (Fintype.card A)^2)
    (active : Fintype.card A + 1 ≤ Fintype.card I) :
    meanDefect T = count A * (count A-1) * (count I-count A-1) /
        ((count A+1)*(count I-1)) ↔ Repeated T := by
  constructor
  · intro eq
    obtain ⟨bal,reg,uns⟩ := (square_equality_iff T hr hm active).mp eq
    exact repeated_of_rigid T hr hm bal reg uns
  · exact repeated_mean T (Nat.one_lt_cast.mpr (by omega)) hm

theorem repeated_divides (hs : 1 < count I) (rep : Repeated T) :
    Fintype.card A + 1 ∣ Fintype.card I := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I
    from Nat.cast_pos.mp (zero_lt_one.trans hs))
  refine ⟨#(block (partition T) i),?_⟩
  have p : 0 < count A + 1 := by unfold count; positivity
  have h := (div_eq_iff p.ne').mp (rep.2.2 i).symm
  rw [mul_comm] at h
  apply (Nat.cast_inj (R:=ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact h

theorem direction_count (hs : 1 < count I) (rep : Repeated T) :
    #(univ.image (partition T)) = Fintype.card A + 1 := by
  have p := zero_lt_one.trans hs
  have h : occupied (partition T) = count A + 1 := by
    rw [← reciprocal_sum]
    simp only [rep.2.2,sum_const,card_univ,nsmul_eq_mul]
    change count I * (count I / (count A + 1))⁻¹ = count A + 1
    rw [inv_div,mul_div_cancel₀ _ p.ne']
  apply (Nat.cast_inj (R:=ℝ)).mp
  rw [Nat.cast_add,Nat.cast_one]
  unfold occupied at h
  rw [Subsingleton.elim (fun a b : U → Finset U => Classical.propDecidable (a = b))
      (inferInstance : DecidableEq (U → Finset U))] at h
  exact h

/-- Select exactly r+1 actual column indices; no abstract existence of a
    separate unlabelled design is assumed. -/
theorem representatives (hs : 1 < count I) (rep : Repeated T) :
    ∃ R : Finset I, #R = Fintype.card A + 1 ∧
      (∀ i ∈ R, ∀ j ∈ R, i ≠ j → Function.Injective (joint (T i) (T j))) ∧
      (∀ i, ∃ j ∈ R, partition T i = partition T j) := by
  let D := univ.image (partition T)
  have exists_rep (x : D) : ∃ j, partition T j = x.val := by
    obtain ⟨j,_,e⟩ := mem_image.mp x.property
    exact ⟨j,e⟩
  choose pick ep using exists_rep
  have inj : Function.Injective pick := by
    intro x y e
    apply Subtype.ext
    rw [← ep x,← ep y,e]
  refine ⟨univ.image pick,?_,?_,?_⟩
  · rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
    exact direction_count T hs rep
  · intro i hi j hj ne
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,rfl⟩ := mem_image.mp hj
    apply rep.2.1
    intro same
    rw [ep,ep] at same
    exact ne (congrArg pick (Subtype.ext same))
  · intro i
    let x : D := ⟨partition T i,mem_image_of_mem _ (mem_univ i)⟩
    exact ⟨pick x,mem_image_of_mem _ (mem_univ x),(ep x).symm⟩

end PairDefect
