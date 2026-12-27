import JointEntropy.PentPool

noncomputable section
open Finset Set
open scoped Classical
namespace JointEntropy.Grid.Pool
variable {m : ℕ} {A B S T : Set (Fin m)}

def countAt (A : Set (Fin m)) (i : Fin m) :=
  ((Finset.range (Nat.factorial m)).filter fun k => i ∈ layer A k).card

theorem count_le (A : Set (Fin m)) (i : Fin m) : countAt A i ≤ Nat.factorial m :=
  (card_filter_le _ _).trans_eq (card_range _)

theorem mem_layer {i : Fin m} {k : ℕ} (hk : k < Nat.factorial m) :
    i ∈ layer A k ↔ k < countAt A i := by
  unfold countAt
  constructor
  · intro hi
    have h : Finset.range (k+1) ⊆ (Finset.range (Nat.factorial m)).filter fun l => i ∈ layer A l := by
      intro l hl
      have h := Nat.le_of_lt_succ (mem_range.mp hl)
      exact mem_filter.mpr ⟨mem_range.mpr (h.trans_lt hk),anti A h hi⟩
    simpa using Finset.card_le_card h
  · contrapose!
    intro hi
    have h : ((Finset.range (Nat.factorial m)).filter fun l => i ∈ layer A l) ⊆ Finset.range k := by
      intro l hl
      exact mem_range.mpr (lt_of_not_ge fun hh => hi (anti A hh (mem_filter.mp hl).2))
    exact (Finset.card_le_card h).trans_eq (card_range _)

theorem sum_bit (A : Set (Fin m)) : ∑ i, bit A i = size A := by
  simp [bit,Finset.sum_boole,size]
  rw [show Finset.univ.filter (fun x => x ∈ A) = A.toFinset by ext; simp, Set.toFinset_card]
  rw [Set.ncard,Set.encard_eq_coe_toFinset_card,ENat.toNat_natCast,Set.toFinset_card]

theorem bit_sum (A : Set (Fin m)) (i : Fin m) :
    ∑ k ∈ Finset.range (Nat.factorial m), bit (layer A k) i = (countAt A i:ℝ) := by
  simp [bit,countAt,Finset.sum_boole]

def errorAt (A : Set (Fin m)) (i : Fin m) : ℝ := mesh m * bit A i - countAt A i

theorem total_error (A : Set (Fin m)) : ∑ i, errorAt A i = 0 := by
  simp only [errorAt,sum_sub_distrib,← mul_sum,sum_bit,← bit_sum]
  rw [sum_comm]
  simp_rw [sum_bit,mass,sub_self]

theorem suffix_error (A : Set (Fin m)) {k : ℕ} (hk : k ≤ Nat.factorial m) :
    (∑ i, bit (layer A k) i * errorAt A i) = 0 := by
  have split (j : ℕ) : (∑ i, bit (layer A k) i * bit (layer A j) i) =
      if j < k then size (layer A k) else size (layer A j) := by
    split
    · rename_i h
      rw [← sum_bit]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ layer A k
      · simp [bit,hi,anti A h.le hi]
      simp [bit,hi]
    · rename_i h
      rw [← sum_bit]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ layer A j
      · simp [bit,hi,anti A (le_of_not_gt h) hi]
      simp [bit,hi]
  have hsum : (∑ j ∈ Finset.range (Nat.factorial m),
      if j < k then size (layer A k) else size (layer A j)) =
      (k:ℝ)*size (layer A k) + potential A k := by
    rw [← sum_range_add_sum_Ico _ hk]
    have a : (∑ j ∈ Finset.range k, if j < k then size (layer A k) else size (layer A j)) =
        (k:ℝ)*size (layer A k) := by
      rw [sum_congr rfl (fun j hj => ite_eq_left (mem_range.mp hj))]
      simp
    rw [a]
    congr 1
    rw [sum_congr rfl (fun j hj => ite_eq_right (not_lt.mpr (mem_Ico.mp hj).1))]
    simp_rw [step]
    have h := sum_range_add_sum_Ico (fun j => potential A j - potential A (j+1)) hk
    rw [sum_range_sub',sum_range_sub',finish] at h
    linarith only [h]
  have h := congrArg (fun z => mesh m * z) (show reward A (layer A k) (level m k) =
      (∑ i, bit (layer A k) i * bit A i) - size (layer A k)*level m k by
    simp only [reward,mul_sub,sum_sub_distrib,← sum_mul,sum_bit])
  have hm := mesh_pos m
  change potential A k = _ at h
  rw [level,mul_sub,mul_left_comm _ (size _),mul_div_cancel₀ _ hm.ne'] at h
  simp only [errorAt,mul_sub,← bit_sum,mul_sum,sum_sub_distrib]
  rw [sum_comm (f := fun i j => bit (layer A k) i * bit (layer A j) i)]
  simp_rw [split]
  rw [hsum]
  simp_rw [mul_left_comm _ (mesh m),← mul_sum]
  linarith only [h]


theorem grouped (A : Set (Fin m)) (f : ℕ → ℝ) :
    (∑ i, f (countAt A i) * errorAt A i) = 0 := by
  have stepwise (i) : f (countAt A i) = f 0 + ∑ k ∈ Finset.range (Nat.factorial m),
      (f (k+1)-f k)*bit (layer A k) i := by
    rw [← sum_range_add_sum_Ico _ (count_le A i)]
    have h₁ : (∑ k ∈ Finset.range (countAt A i), (f (k+1)-f k)*bit (layer A k) i) =
        ∑ k ∈ Finset.range (countAt A i), (f (k+1)-f k) := by
      refine sum_congr rfl fun k hk => ?_
      have h := mem_range.mp hk
      simp [bit,(mem_layer (h.trans_le (count_le A i))).mpr h]
    rw [h₁,sum_range_sub, sum_eq_zero (s := Finset.Ico _ _) (by
      intro k hk
      have h := mem_Ico.mp hk
      simp [bit,mem_layer h.2,not_lt.mpr h.1])]
    ring
  simp_rw [stepwise,add_mul,sum_mul,sum_add_distrib,← mul_sum,total_error,mul_zero,zero_add]
  rw [sum_comm]
  refine sum_eq_zero fun k hk => ?_
  simp_rw [mul_assoc,← mul_sum,suffix_error A (mem_range.mp hk).le,mul_zero]

end JointEntropy.Grid.Pool
