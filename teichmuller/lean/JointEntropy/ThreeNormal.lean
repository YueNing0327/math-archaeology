import JointEntropy.ThreeDefs
import JointEntropy.ThreeVolume
import JointEntropy.ThreePremium

/-! On a rectangular frame the only nonempty coordinate lines coincide
with the selected spans. Keep the original premium bound, then recover
the physical normal fee via the exact face normalization. -/
open MeasureTheory Set Function Teichmuller
namespace JointEntropy.Grid.Three

variable {m : ℕ} {a : Table 3} {p : ℝ} {D : Window m}

private theorem frame_line_cases (D : Window m) (i : Fin 2) (x : Cell 2 m) :
    line (frame D) i x = ∅ ∨ line (frame D) i x = D i := by
  rcases (line (frame D) i x).eq_empty_or_nonempty with h | ⟨t, ht⟩
  · exact Or.inl h
  right
  ext s
  constructor
  · intro hs
    have hu : update x i s ∈ frame D := hs
    simpa only [update_self] using hu i (mem_univ _)
  · intro hs
    have hu : update x i t ∈ frame D := ht
    change update x i s ∈ univ.pi D
    intro j hj
    by_cases hji : j = i
    · subst j
      simpa only [update_self] using hs
    simpa only [update_of_ne hji] using hu j hj

variable [NeZero m]

private theorem premium_frame (hp : 1 < p) (hv : valid D) (i : Fin 2) :
    charge (premium p) i (frame D) ≤ seats (frame D) * eta p (D i) := by
  have hs : seats (frame D) = ∑ x, frac (line (frame D) i x) := by
    simpa only [seats, weightSum, mul_one] using
      sum_line_density (frame D) i (fun _ => 1)
  rw [charge, hs, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rcases frame_line_cases D i x with hx | hx
  · rw [hx, premium_empty p]
    simp [frac]
  · rw [hx]
    exact (premium_cap hp (hv i)).1

private theorem physical_surplus (ha : Positive a) (hp : 1 < p) (k : Fin 3) (A : Board m) :
    seats A * edgeMean a p k k - (m:ℝ)^2 * (∫ y in region A, normalFee a p k y) =
      (a k k)^(1/p) * weightSum (surplus p (relative a k)) A := by
  let c := relative a k
  have hc := relative_nonneg ha k
  have hm : (m:ℝ)^2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne m))
  have hg : Continuous (fun x => gMean p c - disc p (powerSum p c x)) := by
    have h : (fun x => gMean p c - disc p (powerSum p c x)) =
        fun x => loss p c x - (1-gMean p c) := by funext x; unfold loss; ring
    rw [h]
    exact (loss_continuous hp hc).sub continuous_const
  have he (x : Pt 2) (hx : x ∈ region A) :
      edgeMean a p k k - normalFee a p k x =
        (a k k)^(1/p) * (gMean p c - disc p (powerSum p c x)) := by
    have ht : (fun j => |(k.insertNth 1 x : Pt 3) (k.succAbove j)|) = x := by
      funext j
      rw [Fin.insertNth_apply_succAbove, abs_of_nonneg ((unit_sub 2 (region_sub A hx)).1 j)]
    rw [normalFee, edgeMean_eq ha hp, radial_eq ha hp k (Fin.insertNth_apply_same ..), ht, mul_sub]
  have h := setIntegral_congr_fun (μ := volume) (region_measurable A) he
  have hi := (unit_integrable (normalFee_continuous ha hp k)).mono_set (region_sub A)
  have hi' := (unit_integrable (d := 2) (continuous_const (y := edgeMean a p k k))).mono_set
    (region_sub A)
  rw [integral_sub hi' hi, integral_const_mul, setIntegral_const, smul_eq_mul, region_volume] at h
  have hs := region_avg A hg
  rw [← show surplus p (relative a k) = (fun x : Cell 2 m =>
      avg x (fun y => gMean p c - disc p (powerSum p c y))) from funext (surplus_avg hp hc)] at hs
  rw [hs, mul_left_comm, ← h, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hm, seats_card]

theorem normal_frame (ha : Positive a) (hp : 1 < p) (k : Fin 3) (hv : valid D) :
    normCharge a p k D ≤ (m:ℝ) * ∫ y in region (frame D), normalFee a p k y := by
  have hC := Real.rpow_nonneg (ha k k).le (1/p)
  have hc := relative_nonneg ha k
  have h : seats (frame D) * edgeMean a p k k -
      (m:ℝ)^2 * (∫ y in region (frame D), normalFee a p k y) ≤
      seats (frame D) * ∑ i : Fin 2, marginal a p k (axis k i) * eta p (D i) := by
    rw [physical_surplus ha hp]
    refine (mul_le_mul_of_nonneg_left (normal_score hp hc (frame D)) hC).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [axis, marginal_eq ha hp]
    have h₁ := mul_le_mul_of_nonneg_left (premium_frame hp hv i) (qHat_bounds hp hc i).1
    have h₂ := mul_le_mul_of_nonneg_right (qHat_bounds hp hc i).2
      (mul_nonneg (seats_nonneg (frame D)) (premium_cap hp (hv i)).2)
    refine (mul_le_mul_of_nonneg_left (h₁.trans h₂) hC).trans_eq ?_
    ring
  rw [frame_vol D] at h
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos m) : 0 < (m:ℝ))
  rw [normCharge, ← mul_assoc, mul_sub, ← mul_assoc, ← sq]
  exact sub_le_comm.mp h

end JointEntropy.Grid.Three

