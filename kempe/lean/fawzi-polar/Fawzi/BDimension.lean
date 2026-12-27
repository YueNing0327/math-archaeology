import Fawzi.BCompression

/-! # B: the number of pencil directions and the dimensions of the moment spaces -/

namespace Fawzi.B

open Finset

theorem upperLine_card_zero (m : ℕ) (hm : 0 < m) : (upperLine m 0).card = 1 := by
  refine card_eq_one.mpr ⟨(⟨0,hm⟩,⟨0,hm⟩), ?_⟩
  ext p
  rw [mem_upperLine_iff, mem_singleton]
  constructor
  · intro hp
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  · rintro rfl
    exact ⟨rfl,le_rfl⟩

/-- There is one direction per exterior position, after exchanging
the initial matrix unit for the central projector. -/
theorem pencilIndex_card_exterior (m h : ℕ) (hh : 0 < h) (hm : 0 < m) :
    Fintype.card (PencilIndex m h) =
      Fintype.card {p : Fin m × Fin m // p.1 ≤ p.2 ∧ ¬(h ≤ p.1.val ∧ p.2.val + h < m)} := by
  let D := univ.filter fun p : Fin (2*m) × Fin h => p.2.val < (upperLine m p.1.val).card
  let E := univ.filter fun p : Fin m × Fin m => p.1 ≤ p.2 ∧ ¬(h ≤ p.1.val ∧ p.2.val + h < m)
  have hD : Fintype.card (PencilIndex m h) = D.card := by
    have hzero : (D.filter (fun p => ¬0 < p.1.val)).card = 1 := by
      refine card_eq_one.mpr ⟨(⟨0,by omega⟩,⟨0,hh⟩), ?_⟩
      ext p
      simp only [mem_filter, D, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨ha,hs⟩
        have hs' : p.1.val = 0 := by omega
        rw [hs', upperLine_card_zero m hm] at ha
        apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
      · rintro rfl
        simp [upperLine_card_zero m hm]
    simp only [PencilIndex, Fintype.card_option, LineIndex, Fintype.card_subtype]
    rw [← hzero]
    simpa only [D, filter_filter] using
      (card_filter_add_card_filter_not (s := D) (fun p => 0 < p.1.val))
  rw [hD, Fintype.card_subtype]
  change D.card = E.card
  have hDmap : Set.MapsTo (fun p : Fin (2*m) × Fin h => p.1.val) ↑D ↑(range (2*m)) :=
    fun p _ => mem_range.mpr p.1.isLt
  have hEmap : Set.MapsTo (fun p : Fin m × Fin m => p.1.val+p.2.val) ↑E ↑(range (2*m)) :=
    fun p _ => mem_range.mpr (by dsimp; omega)
  rw [card_eq_sum_card_fiberwise hDmap, card_eq_sum_card_fiberwise hEmap]
  apply sum_congr rfl
  intro s hs
  have hE : E.filter (fun p => p.1.val+p.2.val=s) = outsideLine m h s := by
    ext p
    simp only [E, outsideLine, mem_filter, mem_univ, mem_upperLine_iff, true_and]
    exact ⟨fun hp => ⟨⟨hp.2,hp.1.1⟩,hp.1.2⟩, fun hp => ⟨⟨hp.1.2,hp.2⟩,hp.1.1⟩⟩
  rw [hE, outsideLine_card]
  refine Eq.trans ?_ (card_range (min h (upperLine m s).card))
  refine card_bij (fun p _ => p.2.val) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hd,he⟩ := mem_filter.mp hp
    have hc := (mem_filter.mp hd).2
    rw [he] at hc
    exact mem_range.mpr (lt_min p.2.isLt hc)
  · intro p hp q hq he
    exact Prod.ext (Fin.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)) (Fin.ext he)
  · intro a ha
    have ha' := mem_range.mp ha
    refine ⟨(⟨s,mem_range.mp hs⟩,⟨a,by omega⟩), ?_, rfl⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le ha' (min_le_right _ _)⟩,rfl⟩

/-- Independent entries in a symmetric matrix. -/
def upperPositions (m : ℕ) : Finset (Fin m × Fin m) :=
  univ.filter fun p => p.1 ≤ p.2

theorem upperPositions_card (m : ℕ) : (upperPositions m).card = m*(m+1)/2 := by
  have hf : Set.MapsTo (fun p : Fin m × Fin m => p.2.val) ↑(upperPositions m) ↑(range m) :=
    fun p _ => mem_range.mpr p.2.isLt
  rw [card_eq_sum_card_fiberwise hf]
  have hs : ∑ i ∈ range m, (i+1) = m*(m+1)/2 := by
    have he := sum_range_id (m+1)
    rw [sum_range_succ', Nat.add_sub_cancel, Nat.mul_comm, add_zero] at he
    exact he
  refine Eq.trans ?_ hs
  apply sum_congr rfl
  intro j hj
  refine Eq.trans ?_ (card_range (j+1))
  refine card_bij (fun p _ => p.1.val) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hu,he⟩ := mem_filter.mp hp
    have hle := (mem_filter.mp hu).2
    apply mem_range.mpr
    omega
  · intro p hp q hq he
    exact Prod.ext (Fin.ext he) (Fin.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm))
  · intro i hi
    have hij := mem_range.mp hi
    have hjm := mem_range.mp hj
    exact ⟨(⟨i,by omega⟩,⟨j,hjm⟩),mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _, Nat.le_of_lt_succ hij⟩,rfl⟩,rfl⟩

variable {m h r : ℕ}

theorem upperPositions_center_card (hm : m = 2*h+r) :
    ((upperPositions m).filter fun p => h ≤ p.1.val ∧ p.2.val+h < m).card =
      (upperPositions r).card := by
  symm
  refine card_bij (fun p _ => (centerIndex hm p.1, centerIndex hm p.2)) ?_ ?_ ?_
  · intro p hp
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · exact Nat.add_le_add_left (mem_filter.mp hp).2 h
    · dsimp [centerIndex]
      omega
  · intro p _ q _ he
    exact Prod.ext (centerIndex_injective hm (congrArg Prod.fst he))
      (centerIndex_injective hm (congrArg Prod.snd he))
  · intro p hp
    obtain ⟨hu, hc⟩ := mem_filter.mp hp
    have hle := (mem_filter.mp hu).2
    obtain ⟨i,hi⟩ := (mem_center_iff hm p.1).mpr (by omega)
    obtain ⟨j,hj⟩ := (mem_center_iff hm p.2).mpr (by omega)
    refine ⟨(i,j),mem_filter.mpr ⟨mem_univ _, ?_⟩,Prod.ext hi hj⟩
    rw [← hi, ← hj] at hle
    exact Nat.le_of_add_le_add_left hle

theorem pencilIndex_card (hm : m = 2*h+r) (hh : 0 < h) :
    Fintype.card (PencilIndex m h) = m*(m+1)/2 - r*(r+1)/2 := by
  rw [pencilIndex_card_exterior m h hh (by omega), Fintype.card_subtype]
  have hs := card_filter_add_card_filter_not (s := upperPositions m)
    (fun p => h ≤ p.1.val ∧ p.2.val + h < m)
  rw [upperPositions_center_card hm, upperPositions_card, upperPositions_card] at hs
  simp only [upperPositions, filter_filter] at hs
  omega

end Fawzi.B
