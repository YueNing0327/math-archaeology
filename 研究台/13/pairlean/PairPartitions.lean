/-
SPDX-License-Identifier: Apache-2.0
For blocks as large as the alphabet, an unsplit shared block forces the
same row partition in both columns. No symbol ordering is used.
-/
import PairEquality

noncomputable section
namespace PairDefect
open Finset
open scoped Classical

variable {U A I : Type*} [Fintype U]

lemma block_move {g : U → A} {u v : U} (h : v ∈ block g u) : block g v = block g u := by
  ext x
  rw [mem_block,mem_block,(mem_block _ _ _).mp h]

omit [Fintype U] in
lemma joint_eq {g h : U → A} {u v : U} :
    joint g h v = joint g h u ↔ g v = g u ∧ h v = h u := by simp [joint]

variable (T : I → U → A)

/-- A column stripped of its symbol names. -/
def partition (i : I) := block (T i)

/-- Two columns with distinct partitions separate all rows. -/
def Separated : Prop := ∀ i j, partition T i ≠ partition T j →
  Function.Injective (joint (T i) (T j))

lemma same_partition {i j : I} (e : partition T i = partition T j) (u v : U) :
    T i v = T i u ↔ T j v = T j u := by
  have h : block (T i) u = block (T j) u := congrFun e u
  rw [← mem_block,h,mem_block]

lemma same_deficit {i j : I} (e : partition T i = partition T j) :
    deficit (joint (T i) (T j)) = deficit (T i) := by
  have h (u : U) : block (joint (T i) (T j)) u = block (T i) u := by
    ext v
    rw [mem_block,mem_block,joint_eq,← same_partition T e,and_self]
  unfold deficit
  simp only [← reciprocal_sum,mass,h]

theorem shared_block {r : ℝ} (bal : Uniform T r) (uns : Unsplittable T r)
    {i j : I} {u v : U} (ne : u ≠ v) (same : joint (T i) (T j) v = joint (T i) (T j) u) :
    block (T i) u = block (T j) u := by
  have h := uns i j u v ne same
  have l : block (joint (T i) (T j)) u = block (T i) u := by
    apply eq_of_subset_of_card_le
    · intro x hx
      exact (mem_block _ _ _).mpr (joint_eq.mp ((mem_block _ _ _).mp hx)).1
    · exact (Nat.cast_le (α:=ℝ)).mp (show mass (T i) u ≤ mass (joint (T i) (T j)) u
        by rw [h,bal])
  have q : block (joint (T i) (T j)) u = block (T j) u := by
    apply eq_of_subset_of_card_le
    · intro x hx
      exact (mem_block _ _ _).mpr (joint_eq.mp ((mem_block _ _ _).mp hx)).2
    · exact (Nat.cast_le (α:=ℝ)).mp (show mass (T j) u ≤ mass (joint (T i) (T j)) u
        by rw [h,bal])
  exact l.symm.trans q

lemma shared_or_injective {r : ℝ} (bal : Uniform T r) (uns : Unsplittable T r)
    (i j : I) (u : U) :
    block (T i) u = block (T j) u ∨ Set.InjOn (T j) ↑(block (T i) u) := by
  by_cases eq : block (T i) u = block (T j) u
  · exact Or.inl eq
  right
  intro x hx y hy same
  by_contra ne
  have h : T i y = T i x := ((mem_block _ _ _).mp hy).trans ((mem_block _ _ _).mp hx).symm
  have b := shared_block T bal uns (i:=i) (j:=j) ne (joint_eq.mpr ⟨h,same.symm⟩)
  have z : u ∈ block (T j) x := by rw [← b,block_move hx]; exact self_mem _ _
  exact eq ((block_move hx).symm.trans (b.trans (block_move z).symm))

theorem anchor [Fintype A] {r : ℝ} (bal : Uniform T r) (uns : Unsplittable T r)
    (large : count A ≤ count U / r) {i j : I} {u : U}
    (e : block (T i) u = block (T j) u) : partition T i = partition T j := by
  funext v
  change block (T i) v = block (T j) v
  rcases shared_or_injective T bal uns i j v with h|inj
  · exact h
  have all : (block (T i) v).image (T j) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn inj,card_univ]
    exact (Nat.cast_le (α:=ℝ)).mp (show count A ≤ mass (T i) v by rw [bal]; exact large)
  obtain ⟨w,hw,s⟩ := mem_image.mp
    (show T j u ∈ (block (T i) v).image (T j) by rw [all]; exact mem_univ _)
  have t : w ∈ block (T i) u := by rw [e,mem_block]; exact s
  have b := (block_move hw).symm.trans (block_move t)
  have c : v ∈ block (T j) u := by rw [← e,← b]; exact self_mem _ _
  exact b.trans (e.trans (block_move c).symm)

theorem separated_of_large [Fintype A] {r : ℝ} (bal : Uniform T r) (uns : Unsplittable T r)
    (large : count A ≤ count U / r) : Separated T := by
  intro i j diff u v same
  by_contra ne
  exact diff (anchor T bal uns large (shared_block T bal uns ne same.symm))

variable [Fintype I]

/-- When two rows agree in column i, they agree in exactly its partition class. -/
theorem count_class (sep : Separated T) {i : I} {u v : U} (ne : u ≠ v)
    (same : T i v = T i u) : agreements T u v = mass (partition T) i := by
  have h : univ.filter (fun j => T j v = T j u) = block (partition T) i := by
    ext j
    rw [mem_filter,mem_block]
    constructor
    · intro e
      by_contra diff
      exact ne (sep j i diff (joint_eq.mpr ⟨e.2,same⟩)).symm
    · intro e
      exact ⟨mem_univ _,(same_partition T e u v).mpr same⟩
  unfold agreements mass
  rw [h]

theorem class_size {r : ℝ} (hm : 1 < count U) (k : 1 < count U / r)
    (bal : Uniform T r) (reg : Regular T r) (sep : Separated T) (i : I) :
    mass (partition T) i = count I * (count U/r-1) / (count U-1) := by
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card U
    from Nat.cast_pos.mp (zero_lt_one.trans hm))
  have h : 1 < #(block (T i) u) := Nat.one_lt_cast.mp
    (show 1 < mass (T i) u by rw [bal]; exact k)
  obtain ⟨v,hv,ne⟩ := exists_mem_ne h u
  rw [← count_class T sep ne.symm ((mem_block _ _ _).mp hv)]
  exact reg u v ne.symm

end PairDefect
