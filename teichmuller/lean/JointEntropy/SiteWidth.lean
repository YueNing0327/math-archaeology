import JointEntropy.SiteLocalDefs

/-! The exact line width, without filling intervening gaps. A growing
horizontal cell contributes its original section, and each moving side
contributes the same width functional on the corresponding border. -/
open Set MeasureTheory
open scoped Classical
namespace JointEntropy.Grid.Site
open Ramp

variable {d m : ℕ} {t p : ℝ}

private theorem cell_deriv (f : Fibres d m) (x : Cell d m) {i : Fin m} (hi : t ∈ segment i) :
    HasDerivAt (fun s => mass x s * len (f x) s)
      ((sectionAt f i).indicator (fun y => mass y t) x +
        ∑ k, (if x k = i then omitMass x k t else 0) * len (f x) t) t := by
  have hd := (mass_deriv x hi).mul (len_deriv hi (f x))
  rw [add_comm]
  simpa only [Finset.sum_mul, sectionAt, indicator_apply, mem_ofPred_eq,
    mul_ite, mul_one, mul_zero] using! hd

private theorem side_sum (f : Fibres (d+1) m) (k : Fin (d+1)) (i : Fin m) (t : ℝ) :
    (∑ x, (if x k = i then omitMass x k t else 0) * len (f x) t) =
      widthSum (border f k i) t := by
  let e : Cell d m × Fin m ≃ Cell (d+1) m :=
    (Equiv.prodComm _ _).trans (Fin.insertNthEquiv (fun _ => Fin m) k)
  rw [← e.sum_comp (fun x => (if x k = i then omitMass x k t else 0) * len (f x) t),
    Fintype.sum_prod_type, widthSum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (∑ j : Fin m, (if (k.insertNth j x : Cell (d+1) m) k = i then omitMass (k.insertNth j x) k t
    else 0) * len (f (k.insertNth j x)) t) = _
  simp only [Fin.insertNth_apply_same, omit_insert, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, border]

theorem width_deriv_all (f : Fibres (d+1) m) {i : Fin m} (hi : t ∈ segment i) :
    HasDerivAt (widthSum f) (totalArea (sectionAt f i) t +
      ∑ k, widthSum (border f k i) t) t := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun x _ => cell_deriv f x hi
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ)
    (t := (Finset.univ : Finset (Fin (d+1))))] at hd
  simp_rw [side_sum] at hd
  exact hd

theorem width_cont (f : Fibres d m) : Continuous (widthSum f) :=
  continuous_finsetSum _ fun x _ =>
    (continuous_finsetProd _ fun j _ => width_continuous (x j)).mul (len_continuous (f x))

theorem width_zero (f : Fibres d m) : widthSum f 0 = 0 := by
  simp [widthSum, len, cut]

private theorem empty_len (m : ℕ) (t : ℝ) : len (∅ : Set (Fin m)) t = 0 := by
  simp [len, cut, strip]

theorem width_le {D : Set (Cell d m)} {f : Fibres d m} (hf : stands D f) (ht : 0 ≤ t) :
    widthSum f t ≤ t*totalArea D t := by
  rw [widthSum, totalArea, weightSum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx, mul_comm t]
    exact mul_le_mul_of_nonneg_left (len_bounds (f x) ht).2
      (Finset.prod_nonneg fun _ _ => width_nonneg _ _)
  · rw [indicator_of_notMem hx, hf x hx, empty_len, mul_zero, mul_zero]

private theorem clipped_edge (j : Fin m) (t : ℝ) :
    min (edgeTop j) t - min ((j.val:ℝ)/m) t = width j t := by
  have h : (j.val:ℝ)/m ≤ edgeTop j :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _)
  rw [width_formula]
  change min (edgeTop j) t - _ = max (min (edgeTop j) t - (j.val:ℝ)/m) 0
  rcases le_total ((j.val:ℝ)/m) t with h'|h'
  · rw [min_eq_left h', max_eq_left (sub_nonneg.mpr (le_min h h'))]
  · rw [min_eq_right (h'.trans h), min_eq_right h', sub_self, max_eq_right (sub_nonpos.mpr h')]

/-- With no base coordinate the power root is the height itself.
The two clipped endpoints telescope separately inside each occupied cell. -/
theorem zero_join (hp : 1 < p) (c : Pt 0) (A : Set (Fin m)) (y : Pt 0)
    (ht : 0 ≤ t) : join A (fun v => rootCost p c v y) t = len A t := by
  have he (v : ℝ) (hv : 0 ≤ v) : rootCost p c v y = v := by
    rw [rootCost, show powerSum p c y = 0 by simp [powerSum], add_zero, one_div,
      Real.rpow_rpow_inv hv (zero_lt_one.trans hp).ne']
  rw [join, he 0 le_rfl, zero_add, len_sum]
  have hl : (∑ i, A.indicator (fun j => width j t) i) =
      ∑ i ∈ A.toFinset, width i t := by
    simpa only [Set.coe_toFinset] using
      (Finset.sum_indicator_subset (fun j => width j t) (Finset.subset_univ A.toFinset))
  rw [hl]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : 0 ≤ edgeTop j := by unfold edgeTop; positivity
  rw [he _ (le_min hs ht), he _ (le_min (by positivity) ht), clipped_edge]

theorem zero_virtual (m : ℕ) [NeZero m] (hp : 1 < p) : Virtual 0 m p := by
  intro c _ D f hf t ht
  have hg : gMean p c = 1 := by
    simp [gMean, disc, powerSum, measureReal_def, unit_volume]
  simp only [bill, hg, one_mul, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  unfold widthSum virtual weightSum
  refine le_of_eq (Finset.sum_congr rfl fun x _ => ?_)
  rw [show mass x t = 1 by simp [mass], one_mul]
  by_cases hx : x ∈ D
  · have hb : productBox x t = unit 0 := by ext y; simp [productBox, unit]
    rw [indicator_of_mem hx, hb]
    simp_rw [tab, zero_join hp c _ _ ht.1]
    simp [measureReal_def, unit_volume]
  · rw [indicator_of_notMem hx, hf x hx, empty_len]

end JointEntropy.Grid.Site
