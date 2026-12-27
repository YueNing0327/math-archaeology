import JointEntropy.SiteLocalDefs

/-! The exact directed angular kernel obeys the line law. In the
adjacent comparison, deleting a and inserting its successor b change
the tails of earlier cells symmetrically. At a and b themselves we
match the empty cells by a transposition. -/

open Set
open scoped Classical
namespace JointEntropy.Grid.Site
open JointEntropy.Cross

variable {m : ℕ} {p : ℝ}

private theorem factor_nn (hp : 1 < p) : 0 ≤ 1 - 1/p :=
  sub_nonneg.mpr ((div_le_one (zero_lt_one.trans hp)).mpr hp.le)

private theorem omega_inward (hp : 1 < p) {x y u v : ℝ} (hx : x ≤ 1) (hy : y ≤ 1)
    (hu : x ≤ u) (hv : x ≤ v) (hs : u + v = x + y) :
    ω p x + ω p y ≤ ω p u + ω p v := by
  obtain ⟨a, b, ha, hb, hab, he⟩ := Icc_subset_segment
    (show u ∈ Icc x y from ⟨hu, by linarith only [hv, hs]⟩)
  simp only [smul_eq_mul] at he
  have he₁ : a*(1-x) + b*(1-y) = 1-u := by linarith only [hab, he]
  have he₂ : b*(1-x) + a*(1-y) = 1-v := by
    linarith only [hab, he, hs, congrArg (· * (x+y)) hab]
  have cv := (convexOn_rpow hp.le).2 (mem_Ici.mpr (sub_nonneg.mpr hx))
    (mem_Ici.mpr (sub_nonneg.mpr hy))
  have h₁ := cv ha hb hab
  have h₂ := cv hb ha (by linarith only [hab])
  simp only [smul_eq_mul, he₁, he₂] at h₁ h₂
  unfold ω
  rw [← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (factor_nn hp)
  linarith only [h₁, h₂, congrArg (· * ((1-x)^p + (1-y)^p)) hab]

private theorem frac_le {U V : Set (Fin m)} (h : U ⊆ V) : frac U ≤ frac V :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (ncard_le_ncard h)) (Nat.cast_nonneg _)

private theorem omega_sub (hp : 1 < p) {U V : Set (Fin m)} (h : U ⊆ V) :
    ω p (frac U) ≤ ω p (frac V) :=
  mul_le_mul_of_nonneg_left (sub_le_sub_left
    (Real.rpow_le_rpow (sub_nonneg.mpr (frac_mem V).2) (sub_le_sub_left (frac_le h) _)
      (zero_lt_one.trans hp).le) _) (factor_nn hp)

private theorem omega_uncross (hp : 1 < p) (U V : Set (Fin m)) :
    ω p (frac (U ∩ V)) + ω p (frac (U ∪ V)) ≤ ω p (frac U) + ω p (frac V) := by
  refine omega_inward hp (frac_mem _).2 (frac_mem _).2 (frac_le inter_subset_left)
    (frac_le inter_subset_right) ?_
  unfold frac
  rw [← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add, add_comm (U ∩ V).ncard,
    ncard_union_add_ncard_inter]

private theorem atom_submod (hp : 1 < p) (A B : Set (Fin m)) (j : Fin m) :
    atom p (A ∪ B) j + atom p (A ∩ B) j ≤ atom p A j + atom p B j := by
  by_cases ha : j ∈ A <;> by_cases hb : j ∈ B <;> simp [atom, ha, hb]
  · exact omega_sub hp (inter_subset_inter_left _ inter_subset_right)
  · exact omega_sub hp (inter_subset_inter_left _ inter_subset_left)
  · rw [union_inter_distrib_right, inter_inter_distrib_right, add_comm]
    exact omega_uncross hp _ _

private theorem earlier (hp : 1 < p) (U : Set (Fin m)) {a b : Fin m}
    (ha : a ∈ U) (hb : b ∉ U) :
    ω p (frac (U \ {a})) + ω p (frac (insert b U)) ≤ ω p (frac U) + ω p (frac U) := by
  refine omega_inward hp (frac_mem _).2 (frac_mem _).2 (frac_le sdiff_subset)
    (frac_le sdiff_subset) ?_
  have he : (U \ {a}).ncard + (insert b U).ncard = U.ncard + U.ncard := by
    rw [ncard_insert_of_notMem hb]
    have := ncard_sdiff_singleton_add_one ha
    omega
  unfold frac
  rw [← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add, he]

private theorem delete_right (A : Set (Fin m)) {a j : Fin m} (h : a ≤ j) :
    (A \ {a}) ∩ Ioi j = A ∩ Ioi j := by
  ext k
  exact ⟨fun hk => ⟨hk.1.1, hk.2⟩, fun hk => ⟨⟨hk.1, (h.trans_lt hk.2).ne'⟩, hk.2⟩⟩

private theorem atom_adjacent (hp : 1 < p) (A : Set (Fin m)) (a b : Fin m)
    (hab : a.val + 1 = b.val) (ha : a ∈ A) (hb : b ∉ A) (j : Fin m) :
    atom p (A \ {a}) j + atom p (insert b A) j ≤
      atom p A j + atom p A (Equiv.swap a b j) := by
  have hab' : a < b := by omega
  by_cases hja : j = a
  · subst j
    have ht : A ∩ Ioi a = A ∩ Ioi b := by
      refine Subset.antisymm ?_ (inter_subset_inter_right _ (Ioi_subset_Ioi hab'.le))
      intro k hk
      have hne : k ≠ b := fun he => hb (he ▸ hk.1)
      have hka : a < k := hk.2
      exact ⟨hk.1, show b < k by omega⟩
    simp [atom, ha, hb, delete_right A (le_refl a), ht]
  by_cases hjb : j = b
  · subst j
    simp [atom, ha, hb, delete_right A hab'.le]
  rw [Equiv.swap_apply_of_ne_of_ne hja hjb]
  by_cases hj : j ∈ A
  · simp [atom, hj, hja]
  simp only [atom, mem_sdiff, mem_singleton_iff, mem_insert_iff, hj, hjb,
    false_and, or_self, ite_false]
  rcases lt_or_ge j a with hj'|hj'
  · have hbj : b ∈ Ioi j := hj'.trans hab'
    rw [sdiff_inter_right_comm, insert_inter_of_mem hbj]
    exact earlier hp _ ⟨ha, hj'⟩ (fun h => hb h.1)
  · have hbj : b ∉ Ioi j := not_lt.mpr (show b ≤ j by omega)
    rw [delete_right A hj', insert_inter_of_notMem hbj]

theorem law {m : ℕ} [NeZero m] {p : ℝ} (hp : 1 < p) : LineLaw (direct (m:=m) p) where
  submod A B := by
    unfold direct
    rw [← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => atom_submod hp A B j)
      (Nat.cast_nonneg _)
  adjacent A a b hab ha hb := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => atom_adjacent hp A a b hab ha hb j
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp _ (atom p A)] at h
    unfold direct
    rw [two_mul, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

end JointEntropy.Grid.Site
