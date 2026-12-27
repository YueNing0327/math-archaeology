import JointEntropy.PentPoolBalance

noncomputable section
open Finset Set
open scoped Classical
namespace JointEntropy.Grid.Pool
variable {m : ℕ} {A B S T : Set (Fin m)}

def capRate (s : ℝ) (A : Set (Fin m)) (n : ℕ) :=
  min 1 (s / size {i | n ≤ countAt A i})

theorem size_nn (A : Set (Fin m)) : 0 ≤ size A := Nat.cast_nonneg _
theorem rate_nn {s : ℝ} (hs : 0 ≤ s) (A : Set (Fin m)) (n : ℕ) : 0 ≤ capRate s A n :=
  le_min zero_le_one (div_nonneg hs (size_nn _))

theorem rate_covers (A : Set (Fin m)) {s : ℝ} (hs : 0 ≤ s) {k : ℕ} (hk : k < Nat.factorial m) :
    min s (size (layer A k)) ≤ ∑ j, bit (layer A k) j * capRate s A (countAt A j) := by
  have hsize := size_nn (layer A k)
  rcases hsize.eq_or_lt with h|h
  · exact (min_le_right _ _).trans (h ▸ sum_nonneg fun j _ =>
      mul_nonneg (by unfold bit; split <;> norm_num) (rate_nn hs _ _))
  have e : min s (size (layer A k)) =
      (∑ j, bit (layer A k) j) * min 1 (s / size (layer A k)) := by
    rw [sum_bit,mul_min_of_nonneg _ _ h.le,mul_one,mul_div_cancel₀ _ h.ne',min_comm]
  rw [e,sum_mul]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : j ∈ layer A k
  · simp only [bit,hj,ite_true,one_mul,capRate]
    refine min_le_min le_rfl (div_le_div_of_nonneg_left hs ?_ ?_)
    · exact Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr ⟨j,show countAt A j ≤ countAt A j from le_rfl⟩)
    · exact Nat.cast_le.mpr (Set.ncard_le_ncard fun i hi =>
        (mem_layer hk).mpr (lt_of_lt_of_le ((mem_layer hk).mp hj) hi))
  simp [bit,hj]

def after (A : Set (Fin m)) (s : ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range (Nat.factorial m), if n ≤ k then min s (size (layer A k)) else 0

theorem after_bound (A : Set (Fin m)) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    after A s n ≤ (mesh m - n) * (∑ j, if n < countAt A j then
      bit A j * capRate s A (countAt A j) else 0) ∨ Nat.factorial m < n := by
  by_cases hn : n ≤ Nat.factorial m
  case neg => exact .inr (not_le.mp hn)
  left
  let f (u : ℕ) := if n < u then capRate s A u else 0
  have part (i) : (∑ k ∈ Finset.range (Nat.factorial m),
      if n ≤ k then bit (layer A k) i * capRate s A (countAt A i) else 0) ≤
      (mesh m - n) / mesh m * (f (countAt A i) * countAt A i) := by
    rw [← sum_range_add_sum_Ico _ hn, sum_eq_zero (s := Finset.range n) (by
      intro k hk; simp [not_le.mpr (mem_range.mp hk)]),zero_add]
    by_cases hi : n < countAt A i
    · have le := count_le A i
      rw [← sum_Ico_consecutive _ hi.le le, sum_eq_zero (s := Finset.Ico (countAt A i) _) (by
        intro k hk; simp [bit,mem_layer (mem_Ico.mp hk).2,not_lt.mpr (mem_Ico.mp hk).1]),add_zero]
      rw [sum_congr rfl (g := fun _ => capRate s A (countAt A i)) (by
        intro k hk; have h := mem_Ico.mp hk
        simp [h.1,bit,mem_layer (h.2.trans_le le),h.2]),sum_const,Nat.card_Ico,nsmul_eq_mul,
        Nat.cast_sub hi.le]
      simp only [f,hi,ite_true]
      have hm := mesh_pos m
      have hc : (countAt A i:ℝ) ≤ mesh m := Nat.cast_le.mpr le
      have a := mul_nonneg (by positivity : 0 ≤ (n:ℝ)) (sub_nonneg.mpr hc)
      field_simp
      linarith only [mul_nonneg a (rate_nn hs A (countAt A i))]
    · rw [sum_eq_zero (by
        intro k hk
        have h := mem_Ico.mp hk
        simp [bit,mem_layer h.2,not_lt.mpr ((le_of_not_gt hi).trans h.1)])]
      simp [f,hi]
  have aux := sum_le_sum (s := Finset.univ) fun i _ => part i
  rw [sum_comm,← mul_sum] at aux
  have eq := grouped A f
  simp only [errorAt,mul_sub,sum_sub_distrib,mul_left_comm _ (mesh m),← mul_sum] at eq
  rw [← sub_eq_zero.mp eq,← mul_assoc,div_mul_cancel₀ _ (mesh_pos m).ne'] at aux
  have h : after A s n ≤ ∑ k ∈ Finset.range (Nat.factorial m), ∑ i,
      if n ≤ k then bit (layer A k) i * capRate s A (countAt A i) else 0 := by
    refine sum_le_sum fun k hk => ?_
    by_cases a : n ≤ k
    · simpa only [a,ite_true] using rate_covers A hs (mem_range.mp hk)
    simp [a]
  refine (h.trans aux).trans_eq (congrArg ((mesh m - n) * ·) (sum_congr rfl fun j _ => ?_))
  simp [f,mul_comm]


def fee (s : ℝ) (c : Fin m → ℝ) (A : Set (Fin m)) := ∑ i,
  (1-bit A i) * min s (∑ j, if i < j then bit A j * c j else 0)

theorem count_mono (A : Set (Fin m)) : Monotone (countAt A) := by
  intro i j hij
  exact Finset.card_le_card fun k hk => mem_filter.mpr ⟨(mem_filter.mp hk).1,
    (layer_best A k).1 hij (mem_filter.mp hk).2⟩

theorem rate_le (A : Set (Fin m)) {s : ℝ} (hs : 0 ≤ s) (j : Fin m) :
    capRate s A (countAt A j) ≤ min 1 (s / size (Set.Ici j)) := by
  apply min_le_min le_rfl
  apply div_le_div_of_nonneg_left hs
  · exact Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr ⟨j,Set.mem_Ici.mpr le_rfl⟩)
  exact Nat.cast_le.mpr (Set.ncard_le_ncard (fun _ h => count_mono A (Set.mem_Ici.mp h)))

theorem own (A : Set (Fin m)) {s : ℝ} (hs : 0 ≤ s) {c : Fin m → ℝ}
    (hc : ∀ i, min 1 (s / size (Set.Ici i)) ≤ c i) :
    (∑ k ∈ Finset.range (Nat.factorial m), ((m:ℝ)-size (layer A k))*min s (size (layer A k))) ≤
      mesh m * fee s c A := by
  let f (n : ℕ) := min s (∑ j, if n < countAt A j then bit A j * capRate s A (countAt A j) else 0)
  have cost (i : Fin m) : after A s (countAt A i) ≤ (mesh m - countAt A i) * f (countAt A i) := by
    unfold f
    rw [mul_min_of_nonneg _ _ (sub_nonneg.mpr (Nat.cast_le.mpr (count_le A i)))]
    refine le_min ?_ ((after_bound A hs _).resolve_right (not_lt.mpr (count_le A i)))
    have h := count_le A i
    rw [after,← sum_range_add_sum_Ico _ h,sum_eq_zero (s := Finset.range _) (by
      intro k hk; simp [not_le.mpr (mem_range.mp hk)]),zero_add]
    have he : (mesh m - countAt A i)*s = ∑ _ ∈ Finset.Ico (countAt A i) (Nat.factorial m), s := by
      rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub h,mesh]
    rw [he]
    exact sum_le_sum fun k hk => by rw [ite_eq_left (mem_Ico.mp hk).1]; exact min_le_left _ _
  have front (k) (hk : k ∈ Finset.range (Nat.factorial m)) :
      ((m:ℝ)-size (layer A k))*min s (size (layer A k)) = ∑ i,
        if countAt A i ≤ k then min s (size (layer A k)) else 0 := by
    have h : (m:ℝ)-size (layer A k) = ∑ i, (1-bit (layer A k) i) := by
      rw [sum_sub_distrib,sum_bit]; simp
    rw [h,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rcases lt_or_ge k (countAt A i) with h|h
    · simp [bit,mem_layer (mem_range.mp hk),h,not_le.mpr h]
    simp [bit,mem_layer (mem_range.mp hk),h,not_lt.mpr h]
  rw [sum_congr rfl front,sum_comm]
  have e := grouped A f
  have he : (∑ i, (mesh m - countAt A i)*f (countAt A i)) =
      mesh m * ∑ i, (1-bit A i)*f (countAt A i) := by
    simp only [errorAt,mul_sub,sub_mul,one_mul,mul_assoc,mul_comm,mul_left_comm,
      sum_sub_distrib,mul_sum] at e ⊢
    linarith only [e]
  refine (sum_le_sum (fun i _ => cost i)).trans (he.le.trans ?_)
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (mesh_pos m).le
  refine mul_le_mul_of_nonneg_left (min_le_min le_rfl (sum_le_sum fun j _ => ?_))
    (by unfold bit; split <;> norm_num)
  have h := (rate_le A hs j).trans (hc j)
  have hb : 0 ≤ bit A j := by unfold bit; split <;> norm_num
  by_cases hj : countAt A i < countAt A j
  · rw [ite_eq_left hj,ite_eq_left (lt_of_not_ge (fun h => hj.not_ge (count_mono A h)))]
    exact mul_le_mul_of_nonneg_left h hb
  rw [ite_eq_right hj]
  exact ite_nonneg (mul_nonneg hb ((rate_nn hs _ _).trans h)) le_rfl

end JointEntropy.Grid.Pool
