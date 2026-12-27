import JointEntropy.PentProjectionPoint

noncomputable section
open Set MeasureTheory
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} {p x : ℝ}


open Ramp Function
open scoped Classical
variable {n : ℕ}

def mask (opp : Bool) (z : Fin m) (x : ℝ) := if opp then width z x else 1/(m:ℝ)
def portion (opp : Bool) (i z : Fin m) := (m:ℝ)^2 * ∫ x in segment i, mask opp z x

theorem mask_nn (opp : Bool) (z : Fin m) (x : ℝ) : 0 ≤ mask opp z x := by
  cases opp
  · exact one_div_nonneg.mpr (Nat.cast_nonneg _)
  · exact width_nonneg _ _

theorem mask_int (opp : Bool) (i z : Fin m) : IntegrableOn (mask opp z) (segment i) := by
  cases opp
  · exact integrableOn_const measure_Ioo_lt_top.ne
  · exact (width_continuous z).integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem full [NeZero m] (i z : Fin m) : portion false i z = 1 := by
  simp only [portion,mask,Bool.false_eq_true,↓reduceIte,setIntegral_const,smul_eq_mul,segment_length]
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  field_simp

private theorem mask_order (i z : Fin m) (h : i < z) :
    (∫ x in segment i, width z x) + (∫ x in segment z, width i x) = (1/(m:ℝ))^2 := by
  have htop : ((i.val:ℝ)+1)/m ≤ (z.val:ℝ)/m :=
    div_le_div_of_nonneg_right (by exact_mod_cast Fin.lt_def.mp h) (Nat.cast_nonneg _)
  have h₀ : ∀ x ∈ segment i, width z x = 0 := by
    intro x hx
    rw [width_formula,max_eq_right (sub_nonpos.mpr ((min_le_right _ _).trans
      ((show x ≤ ((i.val:ℝ)+1)/m from hx.2.le).trans htop)))]
  have h₁ : ∀ x ∈ segment z, width i x = 1/(m:ℝ) := by
    intro x hx
    rw [width_formula,min_eq_left (htop.trans hx.1.le),add_div,add_sub_cancel_left,
      max_eq_left (one_div_nonneg.mpr (Nat.cast_nonneg _))]
  rw [setIntegral_congr_fun (segment_measurable _) h₀,setIntegral_congr_fun (segment_measurable _) h₁,
    integral_zero,zero_add,setIntegral_const,smul_eq_mul,segment_length,sq]

theorem complement [NeZero m] (i z : Fin m) : portion true i z + portion true z i = 1 := by
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  simp only [portion,mask,↓reduceIte,← mul_add]
  suffices h : (∫ x in segment i, width z x) + (∫ x in segment z, width i x) = (1/(m:ℝ))^2 by
    rw [h]; field_simp
  rcases lt_trichotomy i z with h|rfl|h
  · exact mask_order _ _ h
  · have he : ∀ x ∈ segment i, width i x = x - (i.val:ℝ)/m := by
      intro x hx
      rw [width_formula,min_eq_right hx.2.le,max_eq_left (sub_nonneg.mpr hx.1.le)]
    have hi : IntegrableOn (fun x => x) (segment i) :=
      continuous_id'.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [setIntegral_congr_fun (segment_measurable _) he,integral_sub hi
      (integrableOn_const measure_Ioo_lt_top.ne),setIntegral_const,smul_eq_mul,segment_length,
      segment,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _)),integral_id]
    ring
  · rw [add_comm]; exact mask_order _ _ h

def second (p : ℝ) (J : Rows m) := ∑ y, ∫ t in segment y, scaled p (J y) t
def bonus (opp : Bool) (I J : Rows m) (y z : Fin m) :=
  if opp then 0.6 * H I J y else Δ I J y z

/-- The two remaining local statements of rise-next and adjacent.
Both refer to the very same rows, columns and real cell widths. -/
def PlaneTest (p : ℝ) (opp : Bool) : Prop :=
  ∀ {m : ℕ}, [NeZero m] → ∀ {x : ℝ} (I J : Rows m), x ∈ Ioc (0:ℝ) 1 →
    (∀ y z, y ∈ I z ↔ z ∈ J y) →
    1.001 * (1/(m:ℝ) * angles p x I) + (if opp then 0 else 0.36 * second p J) ≤
      B (poor I) 1 + (1/(m:ℝ)) * ∑ y, ∑ z, if y ∈ I z then
        mask opp z x * dueAt x I J y z + 1/(m:ℝ) * bonus opp I J y z else 0

def extra (opp : Bool) (A : Set (Cell n m)) (j k : Fin n) (a : Cell n m) :=
  if opp then 0.6*internal A j k a else delta A j k a
def part (opp : Bool) (A : Set (Cell n m)) (i j k l : Fin n) (a : Cell n m) :=
  portion opp (a i) (a k) * rest A i j k l a + extra opp A j k a

theorem part_bound (A : Set (Cell n m)) (a : Cell n m) (opp : Bool) {i j k l : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) (hx : x ∈ segment (a i)) (y z : Fin m) :
    let b := MinAxis.point a j k y z
    let I := plane A a j k
    let J := plane A a k j
    (if y ∈ I z then mask opp z x * dueAt x I J y z + 1/(m:ℝ) * bonus opp I J y z else 0) ≤
      mask opp (b k) x * A.indicator (rest A i j k l) b + 1/(m:ℝ) * A.indicator (extra opp A j k) b := by
  intro b I J
  have he : y ∈ I z ↔ b ∈ A := by
    change update (update a k z) j y ∈ A ↔ update (update a j y) k z ∈ A
    rw [update_comm hjk]
  by_cases h : y ∈ I z
  · obtain ⟨h₁,h₂,h₃⟩ := plane_eq (l := l) A a hij hjk hki hx y z h
    have hk : b k = z := by simp [b,MinAxis.point]
    rw [ite_eq_left h,indicator_of_mem (he.mp h),indicator_of_mem (he.mp h),hk]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ (mask_nn _ _ _))
      (by simp only [bonus,extra,I,J,h₂,h₃,b,le_refl])
  · rw [ite_eq_right h,indicator_of_notMem (mt he.mpr h),indicator_of_notMem (mt he.mpr h)]
    simp

end JointEntropy.Grid.PentProjection
