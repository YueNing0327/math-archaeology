import JointEntropy.PentPoolOwn

noncomputable section
open Finset Set
open scoped Classical
namespace JointEntropy.Grid.Pool
variable {m : ℕ} {A B S T : Set (Fin m)}

def rows (F : Fin m → Set (Fin m)) (x : Fin m) := {i | x ∈ F i}
def pooled (F : Fin m → Set (Fin m)) (k : ℕ) := fun i => layer (F i) k

theorem sum_layer (A : Set (Fin m)) :
    (∑ k ∈ Finset.range (Nat.factorial m), ∑ x, bit (layer A k) x) = mesh m * ∑ x, bit A x := by
  simp_rw [sum_bit,mass]

theorem cut_contract (A B : Set (Fin m)) :
    (∑ k ∈ Finset.range (Nat.factorial m), ∑ x, bit (layer A k \ layer B k) x) ≤
      mesh m * ∑ x, bit (A \ B) x := by
  have h (U V W : Set (Fin m)) (hu : W ⊆ U) (hv : W ⊆ V) (x : Fin m) :
      bit (U \ V) x ≤ bit U x - bit W x := by
    by_cases hw : x ∈ W
    · simp [bit,hu hw,hv hw,hw]
    by_cases hx : x ∈ U <;> by_cases hy : x ∈ V <;> simp [bit,hw,hx,hy]
  have a := sum_le_sum (s := Finset.range (Nat.factorial m)) fun k _ =>
    sum_le_sum (s := Finset.univ) fun x _ => h (layer A k) (layer B k) (layer (A ∩ B) k)
      (mono _ Set.inter_subset_left) (mono _ Set.inter_subset_right) x
  simp only [sum_sub_distrib,sum_layer] at a
  refine a.trans_eq ?_
  rw [← mul_sub,← sum_sub_distrib]
  exact congrArg _ (sum_congr rfl fun x _ => by
    by_cases hx : x ∈ A <;> by_cases hy : x ∈ B <;> simp [bit,hx,hy])

def tail (c : Fin m → ℝ) (F : Fin m → Set (Fin m)) (i x : Fin m) :=
  ∑ j, if i < j then bit (F j) x * c j else 0

def rowFee (s : ℝ) (c : Fin m → ℝ) (F : Fin m → Set (Fin m)) (i : Fin m) :=
  ∑ x, (1-bit (F i) x) * min s (tail c F i x)

def quote (s : ℝ) (c : Fin m → ℝ) (F : Fin m → Set (Fin m)) (i : Fin m) (B : Set (Fin m)) :=
  s*(∑ x, bit (B \ F i) x) + ∑ j, if i < j then c j*(∑ x, bit (F j \ B) x) else 0

theorem expand (s : ℝ) (c : Fin m → ℝ) (F : Fin m → Set (Fin m)) (i : Fin m) (B : Set (Fin m)) :
    quote s c F i B = ∑ x, if x ∈ B then s*bit (B \ F i) x else tail c F i x := by
  unfold quote
  rw [mul_sum]
  simp_rw [mul_sum,Finset.ite_sum_zero]
  rw [sum_comm (s := Finset.univ) (t := Finset.univ),← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ B
  · simp [bit,h]
  simp [bit,h,tail,mul_comm]

theorem cross_row {s : ℝ} (hs : 0 ≤ s) {c : Fin m → ℝ} (hc : ∀ i, 0 ≤ c i)
    (F : Fin m → Set (Fin m)) (i : Fin m) :
    (∑ k ∈ Finset.range (Nat.factorial m), rowFee s c (pooled F k) i) ≤ mesh m * rowFee s c F i := by
  let B := F i ∪ {x | s ≤ tail c F i x}
  have ht : rowFee s c F i = quote s c F i B := by
    rw [expand]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : x ∈ F i
    · simp [B,bit,h]
    by_cases h₁ : s ≤ tail c F i x
    · simp [B,bit,h,h₁]
    simp [B,bit,h,h₁,min_eq_right (le_of_not_ge h₁)]
  have hl (k : ℕ) : rowFee s c (pooled F k) i ≤ quote s c (pooled F k) i (layer B k) := by
    rw [expand]
    refine sum_le_sum fun x _ => ?_
    by_cases h : x ∈ pooled F k i
    · have h₁ := mono k (show F i ⊆ B from Set.subset_union_left) h
      simp [bit,h,h₁]
    by_cases h₁ : x ∈ layer B k
    · simp [bit,h,h₁]
    simp [bit,h,h₁]
  refine (sum_le_sum (fun k _ => hl k)).trans ?_
  rw [ht]
  simp only [quote,pooled,sum_add_distrib,← mul_sum,mul_add]
  apply add_le_add
  · rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (cut_contract _ _) hs
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases h : i < j
  · simp only [h,ite_true,← mul_sum]
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (cut_contract _ _) (hc j)
  simp [h]

theorem across {s : ℝ} (hs : 0 ≤ s) {c : Fin m → ℝ} (hc : ∀ i, 0 ≤ c i)
    (F : Fin m → Set (Fin m)) :
    (∑ k ∈ Finset.range (Nat.factorial m), ∑ x, fee s c (rows (pooled F k) x)) ≤
      mesh m * ∑ x, fee s c (rows F x) := by
  have h (G : Fin m → Set (Fin m)) : (∑ x, fee s c (rows G x)) = ∑ i, rowFee s c G i := by
    unfold fee rowFee tail
    rw [sum_comm]
    rfl
  simp_rw [h]
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun i _ => cross_row hs hc F i

end JointEntropy.Grid.Pool
