/-
SPDX-License-Identifier: Apache-2.0
Four-cell tests suffice when nothing is fixed.
-/
import Binary
open Finset
namespace MarkedCycle
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [DecidableEq I] in
private theorem loses {x y : I → Bool}
    (balance : ∑ i, indicator x i = ∑ i, indicator y i) {j : I} (neq : x j ≠ y j) :
    ∃ i, x i = true ∧ y i = false := by
  by_contra! hf
  have le (i) (_ : i ∈ univ) : indicator x i ≤ indicator y i := by
    cases e : x i
    · simp [indicator,e];split <;> norm_num
    · simp [indicator,e,hf i e]
  have gt : indicator x j < indicator y j := by
    cases e : x j <;> cases b : y j <;> simp_all [indicator]
  exact (ne_of_lt (sum_lt_sum le ⟨j,mem_univ _,gt⟩)) balance

def Rectangle (x : I × J → Bool) (i k : I) (j l : J) : Prop :=
  x (i,j) = true ∧ x (k,j) = false ∧ x (k,l) = true ∧ x (i,l) = false

omit [DecidableEq I] [DecidableEq J] in
theorem rectangle_of_other {x y : I × J → Bool} (m : SameMargins x y) (ne : y ≠ x) :
    ∃ i k j l, Rectangle x i k j l := by
  classical
  let D := (univ : Finset I).filter fun i => ∃ j, x (i,j) ≠ y (i,j)
  let Ones := fun i => (univ : Finset J).filter fun j => x (i,j) = true
  have hD : D.Nonempty := by
    by_contra h
    apply ne
    funext p
    exact Eq.symm (by_contra fun b => h ⟨p.1,mem_filter.mpr ⟨mem_univ _,p.2,b⟩⟩)
  obtain ⟨i,hi,minimal⟩ := exists_min_image D (fun i => (Ones i).card) hD
  obtain ⟨u,hu⟩ := (mem_filter.mp hi).2
  obtain ⟨j,xj,yj⟩ := loses (x:=fun j => x (i,j)) (y:=fun j => y (i,j)) (m.1 i).symm hu
  obtain ⟨k,yk,xk⟩ := loses (x:=fun i => y (i,j)) (y:=fun i => x (i,j)) (m.2 j)
    (j:=i) (by simp [xj,yj])
  have hk : k ∈ D := mem_filter.mpr ⟨mem_univ _,j,by simp [xk,yk]⟩
  have le := minimal k hk
  have ex : ∃ l ∈ Ones k, l ∉ Ones i := by
    by_contra! no
    have sub : Ones k ⊆ Ones i := fun l hl => no l hl
    have ee : Ones k = Ones i := eq_of_subset_of_card_le sub le
    have jmem : j ∈ Ones k := ee.symm ▸ mem_filter.mpr ⟨mem_univ _,xj⟩
    simp [Ones,xk] at jmem
  obtain ⟨l,kl,il⟩ := ex
  refine ⟨i,k,j,l,xj,xk,(mem_filter.mp kl).2,?_⟩
  cases e : x (i,l)
  · rfl
  · exact (il (mem_filter.mpr ⟨mem_univ _,e⟩)).elim

theorem flip_rectangle {x : I × J → Bool} {i k : I} {j l : J} (R : Rectangle x i k j l) :
    ∃ y : I × J → Bool, y (k,j) ≠ x (k,j) ∧ (touched x y).card ≤ 4 ∧ SameMargins x y := by
  obtain ⟨a,b,c,d⟩ := R
  have ik : i ≠ k := by rintro rfl;simp [a] at b
  have jl : j ≠ l := by rintro rfl;simp [a] at d
  have im : 1 < Fintype.card I := Fintype.one_lt_card_iff.mpr ⟨i,k,ik⟩
  have jm : 1 < Fintype.card J := Fintype.one_lt_card_iff.mpr ⟨j,l,jl⟩
  let g : ℕ → I ⊕ J := fun m =>
    if m = 1 then .inr j else if m = 2 then .inl i else if m = 3 then .inr l else .inl k
  have ring : Ring (tail row col x) (head row col x) univ (k,j) 4 := by
    refine ⟨mem_univ _,by decide,g,by simp [g,tail,row,b],by simp [g,head,col,b],
      by simp [g,tail,row,b],?_,?_⟩
    · intro m hm
      interval_cases m
      · exact ⟨(k,j),mem_univ _,by simp [g,tail,row,b],by simp [g,head,col,b]⟩
      · exact ⟨(i,j),mem_univ _,by simp [g,tail,col,a],by simp [g,head,row,a]⟩
      · exact ⟨(i,l),mem_univ _,by simp [g,tail,row,d],by simp [g,head,col,d]⟩
      · exact ⟨(k,l),mem_univ _,by simp [g,tail,col,c],by simp [g,head,row,c]⟩
    · intro u hu v hv
      change u < 4 at hu
      change v < 4 at hv
      interval_cases u <;> interval_cases v <;> simp [g,ik,ik.symm,jl,jl.symm]
  obtain ⟨y,yne,_,card,m⟩ := (table_iff x univ (k,j) 4).mpr
    ⟨4,ring,le_rfl,by omega⟩
  exact ⟨y,yne,card,m⟩

theorem four_test (x : I × J → Bool) :
    (∃ y : I × J → Bool, y ≠ x ∧ SameMargins x y) ↔
    (∃ y : I × J → Bool, y ≠ x ∧ (touched x y).card ≤ 4 ∧ SameMargins x y) := by
  constructor
  · rintro ⟨y,ne,m⟩
    obtain ⟨i,k,j,l,R⟩ := rectangle_of_other m ne
    obtain ⟨z,hz,kz,sz⟩ := flip_rectangle R
    exact ⟨z,fun eq => hz (congrFun eq _),kz,sz⟩
  · rintro ⟨y,ne,_,m⟩
    exact ⟨y,ne,m⟩

end MarkedCycle
