import JointEntropy.RampMass

/-! The growing clipped graph gains volume from the active top and
from the lateral faces. The independent identity for clipped lengths
counts each cell once after removing the redundant line coordinate. -/

open Set Function Filter
open scoped Classical Topology
namespace JointEntropy.Grid.Ramp

variable {d m : ℕ} {t : ℝ} {i : Fin m}

private theorem clip_deriv {a : ℝ} (hne : a ≠ t) :
    HasDerivAt (fun s => min a s) (if t < a then 1 else 0) t := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [ite_eq_right h.not_gt]
    refine (hasDerivAt_const t a).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with s hs using min_eq_left hs.le
  · rw [ite_eq_left h]
    refine (hasDerivAt_id' t).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with s hs using min_eq_right hs.le

private theorem bulk_cell_deriv (f : Cell d m → ℝ) (x : Cell d m) (h : t ∈ segment i)
    (hne : f x ≠ t) :
    HasDerivAt (fun s => mass x s * min (f x) s)
      ((active f t).indicator (fun y => mass y t) x +
        ∑ k, (if x k = i then omitMass x k t else 0) * min (f x) t) t := by
  have hd := (mass_deriv x h).mul (clip_deriv hne)
  rw [add_comm]
  simpa only [Finset.sum_mul, active, indicator_apply, mem_ofPred_eq,
    mul_ite, mul_one, mul_zero] using! hd

private theorem bulk_face_sum (f : Cell (d+1) m → ℝ) (k : Fin (d+1))
    (i : Fin m) (t : ℝ) :
    (∑ x, (if x k = i then omitMass x k t else 0) * min (f x) t) =
      bulk (onFace f k i) t := by
  let e : Cell d m × Fin m ≃ Cell (d+1) m :=
    (Equiv.prodComm _ _).trans (Fin.insertNthEquiv (fun _ => Fin m) k)
  rw [← e.sum_comp (fun x => (if x k = i then omitMass x k t else 0) * min (f x) t),
    Fintype.sum_prod_type, bulk]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (∑ j : Fin m, (if (k.insertNth j x : Cell (d+1) m) k = i then omitMass (k.insertNth j x) k t
    else 0) * min (f (k.insertNth j x)) t) = _
  simp only [Fin.insertNth_apply_same, omit_insert, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, onFace]

theorem bulk_deriv {f : Cell (d+1) m → ℝ} (h : t ∈ segment i) (hne : ∀ x, f x ≠ t) :
    HasDerivAt (bulk f) (totalArea (active f t) t +
      ∑ k : Fin (d+1), bulk (onFace f k i) t) t := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun x _ => bulk_cell_deriv f x h (hne x)
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ)
    (t := (Finset.univ : Finset (Fin (d+1))))] at hd
  simp_rw [bulk_face_sum] at hd
  exact hd

theorem bulk_continuous (f : Cell d m → ℝ) : Continuous (bulk f) :=
  continuous_finsetSum _ fun x _ =>
    (continuous_finsetProd _ fun j _ => width_continuous (x j)).mul
      (continuous_const.min continuous_id')

theorem bulk_one [NeZero m] {f : Cell d m → ℝ} (hf : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    (m:ℝ)^d * bulk f 1 = blockVolume (active f 0) f := by
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [bulk, Finset.mul_sum, blockVolume, weightSum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [mass, width_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    one_div, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hm), one_mul,
    min_eq_left (hf1 x), active, indicator_apply, mem_ofPred_eq]
  split
  · rfl
  · exact le_antisymm (not_lt.mp ‹¬ 0 < f x›) (hf x)

private theorem update_mass (x : Cell d m) (k : Fin d) (j : Fin m) (t : ℝ) :
    mass (update x k j) t = omitMass x k t * width j t := by
  rw [mass, ← Finset.prod_erase_mul _ _ (Finset.mem_univ k), update_self, omitMass]
  congr 1
  exact Finset.prod_congr rfl fun l hl => by rw [update_of_ne (Finset.mem_erase.mp hl).1]

theorem tiled_length [NeZero m] (D : Set (Cell d m)) (t : ℝ) (k : Fin d) :
    axes k t (fun x => len (line D k x) t) = totalArea D t := by
  have h (x : Cell d m) : omitMass x k t * len (line D k x) t =
      ∑ j, D.indicator (fun y => mass y t) (update x k j) := by
    rw [len_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [indicator_apply, line, mem_ofPred_eq, update_mass, mul_ite, mul_zero]
  unfold axes
  simp_rw [h]
  rw [sum_update, ← mul_assoc, one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne m)),
    one_mul]
  rfl

theorem tiling_bound [NeZero m] (D : Set (Cell d m)) (ht : 0 ≤ t) (k : Fin d) :
    projection D k t ≤ t * totalArea D t := by
  rw [← tiled_length D t k, projection, axes, axes, mul_left_comm t]
  conv_rhs => arg 2; rw [Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
  have hm : 0 ≤ omitMass x k t := Finset.prod_nonneg fun _ _ => width_nonneg _ _
  have hl := len_bounds (line D k x) ht
  rw [sq, mul_left_comm t]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl.2 hl.1) hm

end JointEntropy.Grid.Ramp

