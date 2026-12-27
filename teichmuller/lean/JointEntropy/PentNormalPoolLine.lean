import JointEntropy.PentPoolCap
open Finset Set Function
open scoped Classical
noncomputable section
namespace JointEntropy.Grid.Pool
variable {m d : ℕ}
theorem last_sub (A : Set (Fin m)) : layer A (Nat.factorial m-1) ⊆ A := by
  have ht := (endpoints A (Nat.factorial m-1)).2
  have hm := Nat.factorial_pos m
  rw [Nat.sub_add_cancel hm, level, show (Nat.factorial m:ℝ)/mesh m=1 from div_self (mesh_pos m).ne'] at ht
  intro i hi
  by_contra h
  apply (ht.2 ∅ isUpperSet_empty).not_gt
  unfold reward
  refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,?_⟩
  · simp only [bit,Set.notMem_empty,ite_false]; split_ifs <;> norm_num
  · simp [bit,hi,h]

private theorem layer_inside (A S : Set (Fin m)) (hs : IsUpperSet S) (k : ℕ) :
    layer (A ∩ S) k ⊆ S := by
  let T := layer (A ∩ S) k
  let t := (level m k + level m (k+1))/2
  have h : Best (A ∩ S) T t := layer_best _ _
  have ht : 0 < t := by
    have h0 : 0 ≤ level m k := div_nonneg (Nat.cast_nonneg _) (mesh_pos _).le
    unfold t;linarith only [h0,level_lt m k]
  intro i hi
  change i ∈ T at hi
  by_contra hn
  apply (h.2 (T ∩ S) (h.1.inter hs)).not_gt
  unfold reward
  refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,?_⟩
  · by_cases hj : j ∈ S
    · simp [bit,hj]
    · by_cases hT : j ∈ T <;> simp [bit,hj,hT,ht.le]
  · simp [bit,hi,hn,ht]

private theorem suffix (A S : Set (Fin m)) (hs : IsUpperSet S) :
    (∑ i, if i ∈ S then errorAt A i else 0) ≤ 0 := by
  have h (i : Fin m) : (if i ∈ S then errorAt A i else 0) ≤ errorAt (A ∩ S) i := by
    by_cases hi : i ∈ S
    · have hh : countAt (A ∩ S) i ≤ countAt A i := by
        apply Finset.card_le_card;intro k hk
        exact mem_filter.mpr ⟨(mem_filter.mp hk).1,mono (A := A ∩ S) (B := A) k Set.inter_subset_left (mem_filter.mp hk).2⟩
      simp only [errorAt,bit,mem_inter_iff,hi,and_true,ite_true]
      exact sub_le_sub le_rfl (Nat.cast_le.mpr hh)
    · have hh : countAt (A ∩ S) i = 0 := by
        rw [countAt,card_eq_zero,filter_eq_empty_iff]
        exact fun k _ hk => hi (layer_inside A S hs k hk)
      simp [hi,errorAt,hh,bit]
  exact (sum_le_sum fun i _ => h i).trans_eq (total_error _)

variable [NeZero m]
theorem weight_line (A : Set (Fin m)) {v : Fin m → ℝ} (hv : Monotone v) :
    mesh m * (∑ i, bit A i * v i) ≤
      ∑ k ∈ Finset.range (Nat.factorial m), ∑ i, bit (layer A k) i * v i := by
  let f := fun n : ℕ => if h : n < m then v ⟨n,h⟩ else v 0
  have hf (i : Fin m) : f i.val = v i := by simp [f]
  have decomp (i : Fin m) : v i - f 0 =
      ∑ n ∈ Finset.range m, if n < i.val then f (n+1)-f n else 0 := by
    rw [← sum_filter,show (Finset.range m).filter (fun n => n < i.val) = Finset.range i.val by
      ext n;simp only [mem_filter,Finset.mem_range];omega,sum_range_sub,hf]
  have term (n : ℕ) (_ : n ∈ Finset.range m) :
      (∑ i, errorAt A i * (if n < i.val then f (n+1)-f n else 0)) ≤ 0 := by
    by_cases h : n+1 < m
    · have hn : n < m := by omega
      have ht : 0 ≤ f (n+1)-f n := by
        rw [sub_nonneg,show f n = v ⟨n,hn⟩ from hf ⟨n,hn⟩,show f (n+1) = v ⟨n+1,h⟩ from hf ⟨n+1,h⟩]
        exact hv (by simp [Fin.le_def])
      have hs : IsUpperSet {i : Fin m | n < i.val} := fun _ _ hle hi => lt_of_lt_of_le hi (Fin.val_le_of_le hle)
      have h1 := mul_nonpos_of_nonpos_of_nonneg (suffix A _ hs) ht
      rw [sum_mul] at h1
      simpa only [mem_ofPred_eq,ite_mul,mul_ite,zero_mul,mul_zero] using h1
    · simp [show ∀ i : Fin m, ¬n < i.val from fun i => by omega]
  have hx : (∑ i, errorAt A i * (v i-f 0)) ≤ 0 := by
    simp_rw [decomp,mul_sum]
    rw [sum_comm];exact sum_nonpos term
  simp only [mul_sub,sum_sub_distrib,← sum_mul,total_error,zero_mul,sub_zero] at hx
  rw [sum_comm (s := Finset.range (Nat.factorial m))]
  simp_rw [← sum_mul,bit_sum]
  simp only [errorAt,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum] at hx
  exact sub_nonpos.mp hx

end JointEntropy.Grid.Pool
