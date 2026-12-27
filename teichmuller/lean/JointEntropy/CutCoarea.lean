import JointEntropy.CutDefs

/-! Discrete coarea for the positive-orthant cut criterion. The threshold
parameter is integrated over the entire real line. Only 0 < t < v(x)
contributes in cell x; the exterior value at the final face stays zero.
There is no sign assumption on the cell integral of g or on a wall price. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace JointEntropy.Grid

variable {d m : ℕ} {g : Pt d → ℝ} {w : Fin d → Pt d → ℝ}

private def levelBit (a : ℝ) : ℝ → ℝ := (Ioo 0 a).indicator 1

private theorem bit_integrable (a : ℝ) : Integrable (levelBit a) :=
  (integrable_indicator_iff measurableSet_Ioo).mpr
    (integrableOn_const (C := (1:ℝ)) measure_Ioo_lt_top.ne)

private theorem bit_integral {a : ℝ} (ha : 0 ≤ a) :
    (∫ t, levelBit a t) = a := by
  rw [levelBit, integral_indicator_one measurableSet_Ioo, Real.volume_real_Ioo_of_le ha, sub_zero]

private theorem bit_mono {a b : ℝ} (hab : a ≤ b) :
    levelBit a ≤ levelBit b :=
  indicator_le_indicator_of_subset (Ioo_subset_Ioo_right hab) (fun _ => zero_le_one)

private theorem jump_integral {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ t, |levelBit a t - levelBit b t|) = |a-b| := by
  rcases le_total b a with h | h
  · simp_rw [abs_of_nonneg (sub_nonneg.mpr (bit_mono h _)), abs_of_nonneg (sub_nonneg.mpr h)]
    rw [integral_sub (bit_integrable _) (bit_integrable _), bit_integral ha, bit_integral hb]
  · simp_rw [abs_of_nonpos (sub_nonpos.mpr (bit_mono h _)), abs_of_nonpos (sub_nonpos.mpr h)]
    rw [integral_neg, integral_sub (bit_integrable _) (bit_integrable _),
      bit_integral ha, bit_integral hb]

private theorem after_levelBit (v : Cell d m → ℝ) (x : Cell d m) (i : Fin d) (t : ℝ) :
    after x i (fun y => levelBit (v y) t) = levelBit (after x i v) t := by
  unfold after
  split
  · rfl
  · simp [levelBit]

private theorem after_nonneg {v : Cell d m → ℝ} (hv : ∀ x, 0 ≤ v x)
    (x : Cell d m) (i : Fin d) : 0 ≤ after x i v := by
  unfold after
  split
  · exact hv _
  · exact le_rfl

/-- This is a signed identity, using integrability of the continuous
function g on the bounded unit cube. -/
theorem cellPay_indicator (hg : Continuous g) (A : Set (Cell d m)) :
    cellPay g (A.indicator (fun _ => 1)) = ∫ y in region A, g y := by
  rw [cellPay, region_box_integral A ((unit_integrable hg).mono_set (region_sub A))]
  have he (x : Cell d m) : (∫ y in box x, g y) * A.indicator (fun _ => (1:ℝ)) x =
      A.indicator (fun z => ∫ y in box z, g y) x := by
    by_cases h : x ∈ A <;> simp [h]
  simp_rw [he]
  simpa only [Set.coe_toFinset] using
    Finset.sum_indicator_subset (fun z : Cell d m => ∫ y in box z, g y)
      (Finset.subset_univ A.toFinset)

private theorem cuts_level [NeZero m] (h : Cuts g w) (hg : Continuous g)
    (v : Cell d m → ℝ) (t : ℝ) :
    (∑ x, (∫ y in box x, g y) * levelBit (v x) t) ≤
      ∑ i, ∑ x, topWall (w i) i x *
        |levelBit (v x) t - levelBit (after x i v) t| := by
  let A := {x | t ∈ Ioo 0 (v x)}
  have he : A.indicator (fun _ => (1:ℝ)) = fun x => levelBit (v x) t := by
    funext x
    by_cases hx : t ∈ Ioo 0 (v x)
    · rw [indicator_of_mem (show x ∈ A from hx), levelBit, indicator_of_mem hx]
      rfl
    · rw [indicator_of_notMem (show x ∉ A from hx), levelBit, indicator_of_notMem hx]
  have hc := h m A
  rw [← cellPay_indicator hg A] at hc
  simp only [gridCost, gridVar, cellPay, he, after_levelBit] at hc
  exact hc

/-- All binary cuts imply the weighted cell inequality, including the
last-cell jump. This proof is linear in both the signed source and the
wall weights; it never discards a cell on grounds of its sign. -/
theorem Cuts.coarea [NeZero m] (h : Cuts g w) (hg : Continuous g)
    (v : Cell d m → ℝ) (hv : ∀ x, 0 ≤ v x) :
    cellPay g v ≤ ∑ i, gridVar (w i) i v := by
  let pay (x : Cell d m) (t : ℝ) := (∫ y in box x, g y) * levelBit (v x) t
  let jump (i : Fin d) (x : Cell d m) (t : ℝ) :=
    topWall (w i) i x * |levelBit (v x) t - levelBit (after x i v) t|
  have hpay (x : Cell d m) : Integrable (pay x) :=
    (bit_integrable _).const_mul _
  have hjump (i : Fin d) (x : Cell d m) : Integrable (jump i x) :=
    ((bit_integrable _).sub (bit_integrable _)).abs.const_mul _
  have hd (i : Fin d) : Integrable (fun t => ∑ x, jump i x t) :=
    integrable_finsetSum _ (fun x _ => hjump i x)
  have hco := integral_mono (integrable_finsetSum _ (fun x _ => hpay x))
    (integrable_finsetSum _ (fun i _ => hd i)) (cuts_level h hg v)
  rw [integral_finsetSum _ (fun x _ => hpay x), integral_finsetSum _ (fun i _ => hd i)] at hco
  have hleft (x : Cell d m) : (∫ t, pay x t) = (∫ y in box x, g y) * v x := by
    rw [show pay x = fun t => (∫ y in box x, g y) * levelBit (v x) t by rfl,
      integral_const_mul, bit_integral (hv x)]
  have hright (i : Fin d) : (∫ t, ∑ x, jump i x t) = gridVar (w i) i v := by
    rw [integral_finsetSum _ (fun x _ => hjump i x), gridVar]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold jump
    rw [integral_const_mul, jump_integral (hv x) (after_nonneg hv x i)]
  simp_rw [hleft, hright] at hco
  exact hco

end JointEntropy.Grid
