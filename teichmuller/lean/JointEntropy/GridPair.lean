import JointEntropy.GridPrefix
import JointEntropy.GridMixDefs

/-! On a lower set of indices, independent resampling of the coordinate
cannot increase the sum. We compare every ordered pair with its transpose
before cancelling the common, positive number of occupied cells. -/

noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid

private theorem diagonal_sum {α : Type*} (S : Finset α) (x : α → α → ℝ)
    (h : ∀ i j, x i j + x j i ≤ x i i + x j j) :
    (∑ i ∈ S, ∑ j ∈ S, x i j) ≤ (S.card : ℝ) * ∑ i ∈ S, x i i := by
  have hsum : (∑ i ∈ S, ∑ j ∈ S, (x i j + x j i)) ≤
      ∑ i ∈ S, ∑ j ∈ S, (x i i + x j j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
  have ht : (∑ i ∈ S, ∑ j ∈ S, x j i) = ∑ i ∈ S, ∑ j ∈ S, x i j := Finset.sum_comm
  simp only [Finset.sum_add_distrib, ht, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  linarith only [hsum]

variable {d m : ℕ} [NeZero m] {f : Pt d → ℝ} {v : Fin m → Pt d}

/-- Value with the other coordinates of cell i, sampled in the kth
coordinate of cell j. -/
private def pair_entry (f : Pt d → ℝ) (v : Fin m → Pt d) (k : Fin d) (i j : Fin m) : ℝ :=
  ∫ t in Ioo (0:ℝ) 1, f (update (v i) k (((j.val:ℝ)+t)/m))

private theorem pair_ordered (hf : Continuous f) (hdr : DR f) (k : Fin d)
    (hv : ∀ i, v i ∈ Icc 0 1) (hm : Antitone v) {i j : Fin m} (hij : i ≤ j) :
    pair_entry f v k i j + pair_entry f v k j i ≤
      pair_entry f v k i i + pair_entry f v k j j := by
  have hi (a b : Fin m) :
      Integrable (fun t : ℝ => f (update (v a) k (((b.val:ℝ)+t)/m)))
        (volume.restrict (Ioo 0 1)) := by
    have ht : Continuous (fun t : ℝ => ((b.val:ℝ)+t)/m) := by fun_prop
    have hc : Continuous (fun t : ℝ => f (update (v a) k (((b.val:ℝ)+t)/m))) :=
      hf.comp (continuous_const.update k ht)
    exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  unfold pair_entry
  rw [← integral_add (hi i j) (hi j i), ← integral_add (hi i i) (hi j j)]
  refine setIntegral_mono_on ((hi i j).add (hi j i)) ((hi i i).add (hi j j))
    measurableSet_Ioo ?_
  intro t ht
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have ht0 := ht.1
  refine hdr k (hv j) (hv i) (hm hij) _ _ (by positivity)
    (div_le_div_of_nonneg_right (add_le_add_left ?_ t) hm0.le) ?_
  · exact_mod_cast (show i.val ≤ j.val from hij)
  · have hj : (j.val:ℝ)+1 ≤ m := by exact_mod_cast j.isLt
    exact (div_le_one hm0).mpr (by linarith only [hj, ht.2])

private theorem pair_exchange (hf : Continuous f) (hdr : DR f) (k : Fin d)
    (hv : ∀ i, v i ∈ Icc 0 1) (hm : Antitone v) (i j : Fin m) :
    pair_entry f v k i j + pair_entry f v k j i ≤
      pair_entry f v k i i + pair_entry f v k j j := by
  rcases le_total i j with h|h
  · exact pair_ordered hf hdr k hv hm h
  · rw [add_comm, add_comm (pair_entry f v k i i)]
    exact pair_ordered hf hdr k hv hm h

/-- Normal-direction comparison with a coordinate independent of the
remaining antitone profile. A zero-length prefix contributes zero. -/
theorem pair_avg {d m : ℕ} [NeZero m] {f : Pt d → ℝ} {A : Set (Fin m)}
    {v : Fin m → Pt d} (hf : Continuous f) (hdr : DR f) (k : Fin d)
    (hA : IsLowerSet A) (hv : ∀ i, v i ∈ Icc 0 1) (hm : Antitone v) :
    (∑ i ∈ A.toFinset, ∫ t in Ioo (0:ℝ) 1, f (update (v i) k (t * frac A))) ≤
      ∑ i ∈ A.toFinset, ∫ t in Ioo (0:ℝ) 1, f (update (v i) k (((i.val:ℝ)+t)/m)) := by
  rcases A.toFinset.eq_empty_or_nonempty with h | h
  · simp only [h, Finset.sum_empty, le_refl]
  have hn : 0 < (A.ncard:ℝ) := by
    rw [Set.ncard_eq_toFinset_card' A]
    exact_mod_cast Finset.card_pos.mpr h
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [Finset.mul_sum]
  calc
    _ = ∑ i ∈ A.toFinset, ∑ j ∈ A.toFinset, pair_entry f v k i j := by
      apply Finset.sum_congr rfl
      intro i _
      have hc : Continuous (fun t : ℝ => f (update (v i) k t)) :=
        hf.comp (continuous_const.update k continuous_id')
      exact prefix_avg hA hc
    _ ≤ _ := by
      rw [Set.ncard_eq_toFinset_card' A]
      exact diagonal_sum A.toFinset (pair_entry f v k) (pair_exchange hf hdr k hv hm)

end JointEntropy.Grid
end
