import JointEntropy.QuartDefs

/-! Convert the normal grid estimate on a (d+1)-face to units of m⁻ᵈ.
The same division by m converts the grid cardinality into the volume
counted on any of its d-dimensional bases. -/
open MeasureTheory Set Teichmuller
namespace JointEntropy.Grid.Quart

variable {d m : ℕ} [NeZero m] {p : ℝ} {a : Table (d+2)}

theorem volume_eq (A : Set (Cell (d+1) m)) (i : Fin (d+1)) :
    blockVolume (foot A i) (rowLength (tracks A i)) = V A := by
  rw [cell_volume, V, seats, one_div, div_eq_inv_mul]

omit [NeZero m] in
private theorem charge_nonneg (hp : 1 < p) (A : Set (Cell (d+1) m)) (i : Fin (d+1)) :
    0 ≤ charge (premium p) i A := by
  refine Finset.sum_nonneg fun x _ => setIntegral_nonneg measurableSet_Ioo ?_
  intro s hs
  refine mul_nonneg ?_ (tentDensity_nonneg hp (Ioo_subset_Icc_self hs))
  obtain ⟨t, _, he⟩ := minFee_attained (strip_measurable (line A i x)) (strip_sub _) (1-s) s
  rw [he]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2.le) measureReal_nonneg)
    (mul_nonneg hs.1.le measureReal_nonneg)

private theorem physical_surplus (ha : Positive a) (hp : 1 < p) (k : Fin (d+2)) (A : Set (Cell (d+1) m)) :
    seats A * edgeMean a p k k - (m:ℝ)^(d+1) * (∫ y in region A, normalFee a p k y) =
      (a k k)^(1/p) * weightSum (surplus p (relative a k)) A := by
  let c := relative a k
  have hc := relative_nonneg ha k
  have hm : (m:ℝ)^(d+1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne m))
  have hg : Continuous (fun x => gMean p c - disc p (powerSum p c x)) := by
    have h : (fun x => gMean p c - disc p (powerSum p c x)) =
        fun x => loss p c x - (1-gMean p c) := by funext x; unfold loss; ring
    rw [h]
    exact (loss_continuous hp hc).sub continuous_const
  have he (x : Pt (d+1)) (hx : x ∈ region A) :
      edgeMean a p k k - normalFee a p k x =
        (a k k)^(1/p) * (gMean p c - disc p (powerSum p c x)) := by
    have ht : (fun j => |(k.insertNth 1 x : Pt (d+2)) (k.succAbove j)|) = x := by
      funext j
      rw [Fin.insertNth_apply_succAbove, abs_of_nonneg ((unit_sub (d+1) (region_sub A hx)).1 j)]
    rw [normalFee, edgeMean_eq ha hp, radial_eq ha hp k (Fin.insertNth_apply_same ..), ht, mul_sub]
  have h := setIntegral_congr_fun (μ := volume) (region_measurable A) he
  have hi := (unit_integrable (normalFee_continuous ha hp k)).mono_set (region_sub A)
  have hi' := (unit_integrable (d := d+1) (continuous_const (y := edgeMean a p k k))).mono_set
    (region_sub A)
  rw [integral_sub hi' hi, integral_const_mul, setIntegral_const, smul_eq_mul, region_volume] at h
  have hs := region_avg A hg
  rw [← show surplus p (relative a k) = (fun x : Cell (d+1) m =>
      avg x (fun y => gMean p c - disc p (powerSum p c y))) from funext (surplus_avg hp hc)] at hs
  rw [hs, mul_left_comm, ← h, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hm, seats_card]

theorem normal (ha : Positive a) (hp : 1 < p) (k : Fin (d+2))
    (A : Set (Cell (d+1) m)) :
    V A * edgeMean a p k k - (m:ℝ)^d * (∫ y in region A, normalFee a p k y) ≤
      ∑ i, marginal a p k (axis k i)*N p A i := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hC := Real.rpow_nonneg (ha k k).le (1/p)
  have hc := relative_nonneg ha k
  apply le_of_mul_le_mul_left _ hm
  rw [V, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hm.ne', ← mul_assoc, ← pow_succ',
    physical_surplus ha hp, Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (normal_score hp hc A) hC).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [axis, marginal_eq ha hp, N, mul_left_comm (m:ℝ), mul_div_cancel₀ _ hm.ne', mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (qHat_bounds hp hc i).2 (charge_nonneg hp A i)) hC

end JointEntropy.Grid.Quart
