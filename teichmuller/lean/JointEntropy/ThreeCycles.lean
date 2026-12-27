import JointEntropy.ThreeDefs
import JointEntropy.RectOpt

/-! Three directions: decompose the balanced marginal table into
two-cycles and at most one oriented triangle. The rectangle test
controls the dangerous triangle at its *actual* two widths. -/

noncomputable section
open Set Teichmuller
open scoped Classical
namespace JointEntropy.Grid.Three
variable {m : ℕ} [NeZero m] {p : ℝ}

private theorem width_mem {X : Set (Fin m)} (h : spanOK X) :
    frac X ∈ Ioc (0:ℝ) 1 :=
  ⟨div_pos (Nat.cast_pos.mpr ((Set.ncard_pos X.toFinite).mpr h.1)) (Nat.cast_pos.mpr (NeZero.pos m)),
    (frac_mem X).2⟩

private theorem wall_count (X : Set (Fin m)) : 1 ≤ count X := by
  unfold count
  split <;> norm_num

private theorem normal_cap (hrect : RectTest 3 p) {x y : ℝ}
    (hx : x ∈ Ioc (0:ℝ) 1) (hy : y ∈ Ioc (0:ℝ) 1) :
    heightFactor p x ≤ 2*y/x + 2/y - 3 := by
  have h := (hrect.2 x hx).trans (rectCap_le_cost (n := 3) (by norm_num) hx hy)
  norm_num [rectCost] at h
  exact h

/-- Each normal/tangential round trip. For two walls, test the
last width 1 and enlarge only the returning price. -/
private theorem round_trip (hrect : RectTest 3 p) {X : Set (Fin m)} (hx : spanOK X) :
    0 ≤ (-1-eta p X) + (2*(count X/frac X)-1) := by
  have hw := width_mem hx
  have h₁ : 1 ≤ 1 / frac X := (one_le_div hw.1).mpr hw.2
  unfold count eta
  split
  · linarith
  · have h := normal_cap hrect hw (show (1:ℝ) ∈ Ioc (0:ℝ) 1 by norm_num)
    rw [mul_one, div_one] at h
    have h₂ : 1 ≤ 2 / frac X := (one_le_div hw.1).mpr (by linarith [hw.2])
    linarith only [h, h₂]

/-- The tangential round trip. -/
private theorem across {X Y : Set (Fin m)} (hx : spanOK X) (hy : spanOK Y) :
    0 ≤ (count X*frac Y/frac X-1) + (count Y*frac X/frac Y-1) := by
  have hx' := (width_mem hx).1
  have hy' := (width_mem hy).1
  have h₁ := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (wall_count X) hy'.le) hx'.le
  have h₂ := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (wall_count Y) hx'.le) hy'.le
  have h : 2 ≤ frac Y/frac X + frac X/frac Y := by
    field_simp
    nlinarith only [sq_nonneg (frac Y - frac X)]
  rw [one_mul] at h₁ h₂
  linarith only [h, h₁, h₂]

/-- The directed triangle starting from the fixed face, with first
tangential direction X and last direction Y. -/
private theorem triangle (hrect : RectTest 3 p) {X Y : Set (Fin m)}
    (hx : spanOK X) (hy : spanOK Y) :
    0 ≤ (-1 - eta p X) + (count X*frac Y/frac X-1) + (2*(count Y/frac Y)-1) := by
  have hw := width_mem hx
  have hw' := width_mem hy
  have hcount := div_le_div_of_nonneg_right (wall_count Y) hw'.1.le
  have hi : 2/frac Y ≤ 2*(count Y/frac Y) := by
    rw [show 2/frac Y = 2*(1/frac Y) by ring]
    exact mul_le_mul_of_nonneg_left hcount (by norm_num)
  by_cases hX : 0 ∈ X
  · rw [count, eta, ite_eq_left hX, ite_eq_left hX, one_mul]
    have hlo : frac Y ≤ frac Y/frac X :=
      (le_div_iff₀ hw.1).mpr (mul_le_of_le_one_right hw'.1.le hw.2)
    have h : 3 ≤ frac Y + 2/frac Y := by
      have hy0 := hw'.1
      field_simp
      nlinarith only [sq_nonneg (frac Y-1), hw'.2]
    linarith only [hi, hlo, h]
  · rw [count, eta, ite_eq_right hX, ite_eq_right hX]
    linarith only [hi, normal_cap hrect hw hw']

/-- u,v leave the normal, x,y return, and z,w are the two
opposite tangential currents. No symmetry is assumed. -/
private theorem six_edges {u v x y z w a b c d e f : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hi : x+z = u+w) (hj : y+w = v+z)
    (hac : 0 ≤ a+c) (hbd : 0 ≤ b+d) (hef : 0 ≤ e+f)
    (haed : 0 ≤ a+e+d) (hbfc : 0 ≤ b+f+c) :
    0 ≤ u*a + v*b + x*c + y*d + z*e + w*f := by
  rcases le_total w z with h | h
  · rw [show u = x + (z-w) by linarith only [hi], show y = v + (z-w) by linarith only [hj]]
    linarith only [mul_nonneg hx hac, mul_nonneg hv hbd, mul_nonneg hw hef,
      mul_nonneg (sub_nonneg.mpr h) haed]
  · rw [show v = y + (w-z) by linarith only [hj], show x = u + (w-z) by linarith only [hi]]
    linarith only [mul_nonneg hu hac, mul_nonneg hy hbd, mul_nonneg hz hef,
      mul_nonneg (sub_nonneg.mpr h) hbfc]

private theorem three_sum (k : Fin 3) (g : Fin 3 → ℝ) :
    (∑ i, g i) = g k + (g (axis k 0) + g (axis k 1)) := by
  rw [Fin.sum_univ_succAbove _ k, Fin.sum_univ_two]
  rfl

theorem three_cycles {a : Table 3} (ha : Positive a) (hp : 1 < p) (hrect : RectTest 3 p)
    (hb : InBalance a p) (k : Fin 3) {D : Window m} (hv : valid D) :
    rectVol D * ∑ i, rowMean a p i ≤ normCharge a p k D + ∑ i : Fin 2, sideCharge a p k i D := by
  let I := axis k 0
  let J := axis k 1
  have hm := marginal_nonneg ha hp.le
  have hdiag (i : Fin 3) : marginal a p i i = 0 := by simp [marginal]
  have hi : marginal a p I k + marginal a p I J = marginal a p k I + marginal a p J I := by
    have h := hb I
    rw [three_sum k, three_sum k, show axis k 0 = I from rfl, hdiag, zero_add, zero_add] at h
    exact h
  have hj : marginal a p J k + marginal a p J I = marginal a p k J + marginal a p I J := by
    have h := hb J
    rw [three_sum k, three_sum k, show axis k 1 = J from rfl, hdiag, add_zero, add_zero] at h
    exact h
  have hsum := six_edges (hm k I) (hm k J) (hm I k) (hm J k) (hm I J) (hm J I) hi hj
    (round_trip hrect (hv 0)) (round_trip hrect (hv 1)) (across (hv 0) (hv 1))
    (triangle hrect (hv 0) (hv 1)) (triangle hrect (hv 1) (hv 0))
  have hv0 : 0 ≤ rectVol D :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (frac_mem _).1) (frac_mem _).1
  rw [normCharge, Fin.sum_univ_two, Fin.sum_univ_two, sideCharge, sideCharge,
    ← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hv0
  have hoop : opposite 0 = 1 := by decide
  have hoop' : opposite 1 = 0 := by decide
  rw [hoop, hoop', three_sum k]
  simp only [rowMean_eq ha hp.le, three_sum k, hdiag]
  unfold I J at hsum
  linarith only [hsum]

end JointEntropy.Grid.Three
