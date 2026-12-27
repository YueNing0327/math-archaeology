import JointEntropy.GridDefs

/-! Split at two adjacent slices of the original grid.
The loss from shrinking at x is compared with the gain from growing at σx,
where σ interchanges a and b in the k coordinate only. Its being a permutation
means each of the four sums is taken over the whole grid exactly once. -/
noncomputable section
open Set Function
open scoped Classical
namespace JointEntropy.Grid

variable {d m : ℕ} {v : Cell d m → ℝ} {q : Fin d → ℝ} {P : Set (Fin m) → ℝ}

/-- Swap two entire parallel slices, keeping all transverse coordinates. -/
private def swapSlice (k : Fin d) (a b : Fin m) : Equiv.Perm (Cell d m) where
  toFun x := update x k (Equiv.swap a b (x k))
  invFun x := update x k (Equiv.swap a b (x k))
  left_inv x := by simp
  right_inv x := by simp

private theorem swap_slice_at {k : Fin d} {a : Fin m} (b : Fin m) {x : Cell d m}
    (hx : x k = a) : swapSlice k a b x = update x k b := by
  change update x k (Equiv.swap a b (x k)) = _
  rw [hx, Equiv.swap_apply_left]

private theorem swap_slice_off {k : Fin d} {a : Fin m} (b : Fin m) {x : Cell d m}
    (hx : x k ≠ a) : swapSlice k a b x k ≠ b := by
  intro h
  change update x k (Equiv.swap a b (x k)) k = b at h
  rw [update_self] at h
  exact hx ((Equiv.swap a b).injective (h.trans (Equiv.swap_apply_left a b).symm))

/-- Slice a loses a cell precisely when slice b gains its image.
This uses monotonicity, but no sign condition on v. -/
private theorem weight_pair (hv : Monotone v) (A : Set (Cell d m))
    (k : Fin d) (a b : Fin m) (hab : a ≤ b) (x : Cell d m) :
    A.indicator v x - (shrink k a b A).indicator v x ≤
      (grow k a b A).indicator v (swapSlice k a b x) - A.indicator v (swapSlice k a b x) := by
  by_cases hx : x k = a
  · have h : x ≤ update x k b := by
      intro i
      by_cases hi : i = k
      · rw [hi, update_self, hx]
        exact hab
      · rw [update_of_ne hi]
    have ha : update x k a = x := by rw [← hx, update_eq_self]
    rw [swap_slice_at b hx]
    by_cases hm : x ∈ A <;> by_cases hn : update x k b ∈ A <;>
      simp [shrink, grow, hx, ha, hm, hn]
    exact hv h
  · have hy := swap_slice_off b hx
    simp [indicator_apply, shrink, grow, hx, hy]

theorem weightSum_step (hv : Monotone v) (A : Set (Cell d m))
    (k : Fin d) (a b : Fin m) (hab : a ≤ b) :
    2 * weightSum v A ≤ weightSum v (shrink k a b A) + weightSum v (grow k a b A) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ => weight_pair hv A k a b hab x
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Equiv.sum_comp (swapSlice k a b) ((grow k a b A).indicator v),
      Equiv.sum_comp (swapSlice k a b) (A.indicator v)] at h
  unfold weightSum
  linarith only [h]

/-- On each k-line the pair changes only in the case a ∈ A, b ∉ A. -/
private theorem own_line (hP : LineLaw P) (A : Set (Cell d m)) (k : Fin d)
    (a b : Fin m) (hab : a.val + 1 = b.val) (x : Cell d m) :
    P (line (shrink k a b A) k x) + P (line (grow k a b A) k x) ≤ 2*P (line A k x) := by
  by_cases h : a ∈ line A k x ∧ b ∉ line A k x
  · have he : line (shrink k a b A) k x = line A k x \ {a} := by
      ext i
      have hb : update x k b ∉ A := h.2
      simp [line, shrink, hb]
    have hg : line (grow k a b A) k x = insert b (line A k x) := by
      ext i
      have ha : update x k a ∈ A := h.1
      simp [line, grow, ha, or_comm]
    rw [he, hg]
    exact hP.adjacent _ _ _ hab h.1 h.2
  · have himp : update x k a ∈ A → update x k b ∈ A := fun ha =>
      by_contra fun hb => h ⟨ha, hb⟩
    have he : line (shrink k a b A) k x = line A k x := by
      ext i
      simp only [line, shrink, mem_ofPred_eq, update_self, update_idem]
      exact ⟨And.left, fun hi => ⟨hi, fun h' => himp (h' ▸ hi)⟩⟩
    have hg : line (grow k a b A) k x = line A k x := by
      ext i
      simp only [line, grow, mem_ofPred_eq, update_self, update_idem]
      refine ⟨?_, Or.inl⟩
      rintro (hi | ⟨rfl, hi⟩)
      · exact hi
      · exact himp hi
    rw [he, hg, two_mul]

/-- Transverse lines on a and b are intersected and united. Away from
those two slices the corresponding change is zero. -/
private theorem transverse_pair (hP : LineLaw P) (A : Set (Cell d m)) {j k : Fin d}
    (hjk : j ≠ k) (a b : Fin m) (x : Cell d m) :
    P (line (shrink k a b A) j x) - P (line A j x) ≤
      P (line A j (swapSlice k a b x)) - P (line (grow k a b A) j (swapSlice k a b x)) := by
  by_cases hx : x k = a
  · have ha : update x k a = x := by rw [← hx, update_eq_self]
    have he : line (shrink k a b A) j x = line A j x ∩ line A j (update x k b) := by
      ext i
      simp [line, shrink, update_of_ne hjk.symm, hx, update_comm hjk]
    have hg : line (grow k a b A) j (update x k b) =
        line A j (update x k b) ∪ line A j x := by
      ext i
      simp [line, grow, update_of_ne hjk.symm, update_comm hjk, ha]
    rw [swap_slice_at b hx, he, hg, union_comm]
    linarith only [hP.submod (line A j x) (line A j (update x k b))]
  · have hy := swap_slice_off b hx
    have he : line (shrink k a b A) j x = line A j x := by
      ext i
      simp [line, shrink, update_of_ne hjk.symm, hx]
    have hg : line (grow k a b A) j (swapSlice k a b x) = line A j (swapSlice k a b x) := by
      ext i
      simp [line, grow, update_of_ne hjk.symm, hy]
    rw [he, hg, sub_self, sub_self]

theorem charge_step (hP : LineLaw P) (A : Set (Cell d m))
    (j k : Fin d) (a b : Fin m) (hab : a.val + 1 = b.val) :
    charge P j (shrink k a b A) + charge P j (grow k a b A) ≤ 2*charge P j A := by
  unfold charge
  by_cases hjk : j = k
  · subst j
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => own_line hP A k a b hab x
  · have h := Finset.sum_le_sum (s := Finset.univ) fun x _ => transverse_pair hP A hjk a b x
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Equiv.sum_comp (swapSlice k a b) (fun x => P (line A j x)),
      Equiv.sum_comp (swapSlice k a b) (fun x => P (line (grow k a b A) j x))] at h
    linarith only [h]

theorem score_step (hv : Monotone v) (hq : ∀ k, 0 ≤ q k) (hP : LineLaw P)
    (A : Set (Cell d m)) (k : Fin d) (a b : Fin m) (hab : a.val+1=b.val) :
    2*score v q P A ≤ score v q P (shrink k a b A) + score v q P (grow k a b A) := by
  have hw := weightSum_step hv A k a b (show a ≤ b by omega)
  have hc : (∑ j, q j * charge P j (shrink k a b A)) +
      (∑ j, q j * charge P j (grow k a b A)) ≤ 2 * ∑ j, q j * charge P j A := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (charge_step hP A j k a b hab) (hq j)
  unfold score
  linarith only [hw, hc]

end JointEntropy.Grid
