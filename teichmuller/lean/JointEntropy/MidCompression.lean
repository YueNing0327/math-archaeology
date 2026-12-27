import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The 64-step compensation of unified_mid.md §2, for the common n ≥ 11
price. The curvature cap is constant (unlike ten-compression.md).
The mesh defines the function; the mixed inequality holds at *every* u. -/

noncomputable section
namespace JointEntropy
open MeasureTheory Set

def midRequired (u : ℝ) : ℝ :=
  let w := 0.173 + u
  max 0 ((0.153*(1+w)^2 + (1+2*w)*0.377 - 1) / w^2)

def midStep : ℝ := 0.6932 / 64
def midNode (j : ℕ) : ℝ := j * midStep
def midSample (j : ℕ) : ℝ := midRequired (midNode (j+1))
def midPiece (j : ℕ) : Set ℝ := Ioc (midNode j) (midNode (j+1))

def midCurve (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 64, (midPiece j).indicator (fun _ => midSample j) u

def midMass : ℝ := ∫ u in Ioc 0 0.6932, midCurve u
def midIn : ℝ := ∫ u in Ioc 0 0.6932, (0.173+u) * midCurve u
def midOut : ℝ := ∫ u in Ioc 0 0.6932, (0.6932-u) * midCurve u

private theorem midNode_mono : Monotone midNode := by
  intro i j hij
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (by norm_num [midStep])

private theorem midNode_zero : midNode 0 = 0 := by simp [midNode]
private theorem midNode_last : midNode 64 = 0.6932 := by norm_num [midNode, midStep]

private theorem midPiece_sub {j : ℕ} (hj : j ∈ Finset.range 64) :
    midPiece j ⊆ Ioc 0 0.6932 := by
  exact Ioc_subset_Ioc ((le_of_eq midNode_zero.symm).trans (midNode_mono (Nat.zero_le j)))
    ((midNode_mono (Finset.mem_range.mp hj)).trans_eq midNode_last)

private theorem midPiece_disjoint {i j : ℕ} (hij : i ≠ j) :
    Disjoint (midPiece i) (midPiece j) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact Ioc_disjoint_Ioc_of_le (midNode_mono h)
  · exact (Ioc_disjoint_Ioc_of_le (midNode_mono h)).symm

theorem midCurve_piece {j : ℕ} {u : ℝ} (hj : j ∈ Finset.range 64) (hu : u ∈ midPiece j) :
    midCurve u = midSample j := by
  unfold midCurve
  rw [Finset.sum_eq_single_of_mem j hj]
  · exact indicator_of_mem hu _
  · intro i _ hij
    exact indicator_of_notMem (fun hi => Set.disjoint_left.mp (midPiece_disjoint hij) hi hu) _

private theorem midPiece_cover {u : ℝ} (hu : u ∈ Ioc 0 0.6932) :
    ∃ j ∈ Finset.range 64, u ∈ midPiece j := by
  have aux (n : ℕ) (h : u ∈ Ioc 0 (midNode n)) : ∃ j ∈ Finset.range n, u ∈ midPiece j := by
    induction n with
    | zero => simp [midNode_zero] at h
    | succ n ih =>
      rcases le_or_gt u (midNode n) with he | he
      · obtain ⟨j, hj, hj'⟩ := ih ⟨h.1, he⟩
        exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), hj'⟩
      · exact ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self _), he, h.2⟩
  exact aux 64 (by rwa [midNode_last])

private theorem midCurve_outside {u : ℝ} (h : u ∉ Ioc 0 0.6932) : midCurve u = 0 := by
  exact Finset.sum_eq_zero fun j hj => indicator_of_notMem (fun hu => h (midPiece_sub hj hu)) _

/-- Algebraic difference of the untruncated rational envelope. Its sign
uses (M+K)(1+w) < 1 on the entire interval. -/
theorem midRequired_mono : MonotoneOn midRequired (Icc 0 0.6932) := by
  intro u hu v hv huv
  let w := 0.173 + u
  let z := 0.173 + v
  have hw : 0 < w := by unfold w; linarith [hu.1]
  have hz : 0 < z := by unfold z; linarith [hv.1]
  have hwz : w ≤ z := add_le_add_right huv _
  have h₁ : 0 ≤ 1-0.530*(1+w) := by unfold w; linarith [hu.2]
  have h₂ : 0 ≤ 1-0.530*(1+z) := by unfold z; linarith [hv.2]
  unfold midRequired
  apply max_le_max le_rfl
  apply (div_le_div_iff₀ (sq_pos_of_pos hw) (sq_pos_of_pos hz)).mpr
  have h := mul_nonneg (sub_nonneg.mpr hwz)
    (add_nonneg (mul_nonneg hz.le h₁) (mul_nonneg hw.le h₂))
  dsimp [w,z] at h ⊢
  linarith only [h]

theorem midCurve_bounds {u : ℝ} (hu : u ∈ Icc (0:ℝ) 0.6932) :
    0 ≤ midCurve u ∧ midRequired u ≤ midCurve u ∧ midCurve u ≤ midRequired 0.6932 := by
  have hp : 0 ≤ midRequired u := le_max_left _ _
  have hz : midRequired 0 = 0 := by norm_num [midRequired]
  rcases hu.1.eq_or_lt with h0 | h0
  · rw [← h0, midCurve_outside (by simp : (0:ℝ) ∉ Ioc 0 0.6932), hz]
    exact ⟨le_rfl, le_rfl, le_max_left _ _⟩
  obtain ⟨j,hj,h⟩ := midPiece_cover ⟨h0, hu.2⟩
  have he : midNode (j+1) ∈ Icc (0:ℝ) 0.6932 :=
    ⟨hu.1.trans h.2, (midNode_mono (Finset.mem_range.mp hj)).trans_eq midNode_last⟩
  rw [midCurve_piece hj h, midSample]
  have hlow := midRequired_mono hu he h.2
  exact ⟨hp.trans hlow, hlow, midRequired_mono he (right_mem_Icc.mpr (by norm_num)) he.2⟩

/-- The mixed criterion for the worst permitted negative curvature 0.153. -/
def midTest (u m x y : ℝ) : Prop :=
  (x+y-1)*m + x*y*0.153 ≤ 1 + midCurve u * (1-x) * (1-y)

theorem mid_inside {u m : ℝ} (hu : u ∈ Icc (0:ℝ) 0.6932)
    (hm : m ∈ Icc (0:ℝ) 0.377) :
    midTest u m (1 + (0.173+u)) (1 + (0.173+u)) := by
  have hw : 0 < 0.173+u := by linarith [hu.1]
  have h := (div_le_iff₀ (sq_pos_of_pos hw)).mp
    ((le_max_right _ _).trans (midCurve_bounds hu).2.1)
  unfold midTest
  linarith only [h, mul_le_mul_of_nonneg_left hm.2 (show 0 ≤ 1+2*(0.173+u) by positivity)]

theorem mid_cross {u m y : ℝ} (hu : u ∈ Icc (0:ℝ) 0.6932)
    (hm : m ∈ Icc (0:ℝ) 0.377) (hy : y ∈ Icc (0:ℝ) 1) :
    midTest u m (1+(0.173+u)) y := by
  have hw : 0 < 0.173+u := by linarith [hu.1]
  have hpk : midRequired 0.6932 ≤ 0.751 := by norm_num [midRequired]
  have hp := (midCurve_bounds hu).2.2.trans hpk
  have haux : 0 ≤ 0.377 + (1+(0.173+u))*0.153 - midCurve u*(0.173+u) := by
    linarith only [mul_le_mul_of_nonneg_right hp hw.le, hu.2]
  have hc : 0 ≤ (1+(0.173+u))+y-1 := by linarith [hy.1]
  unfold midTest
  linarith only [mul_le_mul_of_nonneg_left hm.2 hc, hu.2,
    mul_nonneg (sub_nonneg.mpr hy.2) haux]

theorem mid_outside {u m x y : ℝ} (hu : u ∈ Icc (0:ℝ) 0.6932)
    (hm : m ∈ Icc (0:ℝ) 0.377) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    midTest u m x y := by
  have hs : x+y-1 ≤ 1 := by linarith [hx.2, hy.2]
  have hm' := mul_le_of_le_one_left hm.1 hs
  have hxy := (mul_le_of_le_one_right hx.1 hy.2).trans hx.2
  have hp := mul_nonneg (mul_nonneg (midCurve_bounds hu).1 (sub_nonneg.mpr hx.2))
    (sub_nonneg.mpr hy.2)
  unfold midTest
  linarith only [hm', hxy, hp, hm.2]

/-- Includes both orders of the in/out pair and all u at piece boundaries. -/
theorem mid_mixed {u m a b : ℝ} (hu : u ∈ Icc (0:ℝ) (Real.log 2))
    (hm : m ∈ Icc (0:ℝ) 0.377)
    (ha : a = -0.173 ∨ a = Real.log 2) (hb : b = -0.173 ∨ b = Real.log 2) :
    midTest u m (1+u-a) (1+u-b) := by
  have h : u ∈ Icc (0:ℝ) 0.6932 :=
    ⟨hu.1, by linarith only [hu.2, Real.log_two_lt_d9]⟩
  have hout : 1+u-Real.log 2 ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith only [hu.1, Real.log_two_lt_d9], by linarith only [hu.2]⟩
  have he : 1+u-(-0.173) = 1+(0.173+u) := by ring
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rw [he]
    exact mid_inside h hm
  · rw [he]
    exact mid_cross h hm hout
  · rw [he]
    have hd := mid_cross h hm hout
    unfold midTest at hd ⊢
    linarith only [hd]
  · exact mid_outside h hm hout hout

/-- Integrating an affine weight gives the exact midpoint rule here, since
the multiplier is constant on each half-open piece. -/
theorem mid_affine_integral (a b : ℝ) :
    (∫ u in Ioc 0 0.6932, (a+b*u) * midCurve u) =
      ∑ j ∈ Finset.range 64, midStep * midSample j * (a+b*(midNode j + midStep/2)) := by
  let f := fun (j : ℕ) (u : ℝ) => (a+b*u)*midSample j
  have hi (j : ℕ) (_ : j ∈ Finset.range 64) :
      Integrable ((midPiece j).indicator (f j)) volume := by
    have hc : Continuous (f j) := by unfold f; fun_prop
    exact (integrable_indicator_iff measurableSet_Ioc).mpr
      (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have he (u : ℝ) : (a+b*u)*midCurve u =
      ∑ j ∈ Finset.range 64, (midPiece j).indicator (f j) u := by
    rw [midCurve, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : u ∈ midPiece j <;> simp [h, f]
  have hz (u : ℝ) (hu : u ∉ Ioc 0 0.6932) : (a+b*u)*midCurve u = 0 := by
    rw [midCurve_outside hu, mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  simp_rw [he]
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [midPiece, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le
    (midNode_mono (Nat.le_succ j))]
  unfold f
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_add intervalIntegrable_const
      ((show Continuous (fun x : ℝ => b * x) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    integral_id, midNode, midNode, Nat.cast_succ]
  ring

theorem mid_mass_formula :
    midMass = ∑ j ∈ Finset.range 64, midStep * midSample j := by
  simpa only [zero_mul, add_zero, one_mul, mul_one, midMass] using mid_affine_integral 1 0

theorem mid_out_formula :
    midOut = ∑ j ∈ Finset.range 64,
      midStep * midSample j * (0.6932-midNode j-midStep/2) := by
  simpa only [neg_one_mul, ← sub_eq_add_neg, sub_add_eq_sub_sub, midOut] using
    mid_affine_integral 0.6932 (-1)

theorem mid_in_formula :
    midIn = ∑ j ∈ Finset.range 64, midStep * midSample j * (0.173+midNode j+midStep/2) := by
  simpa only [one_mul, midIn, ← add_assoc] using mid_affine_integral 0.173 1

private theorem mid_exact_bounds :
    0.26321531 < midMass ∧ midMass < 0.26321532 ∧
    0.17877849 < midIn ∧ midIn < 0.17877850 := by
  rw [mid_mass_formula, mid_in_formula]
  norm_num [Finset.sum_range_succ, midSample, midNode, midStep, midRequired]

theorem mid_weights :
    0.26321531 < midMass ∧ midMass < 0.26321532 ∧
    0.04921859 < midOut ∧ midOut < 0.04921863 ∧
    0.17877849 < midIn ∧ midIn < 0.17877850 := by
  have hs : midOut + midIn = (0.6932 + 0.173) * midMass := by
    rw [mid_out_formula, mid_in_formula, mid_mass_formula, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have aux (q o i : ℝ) (eq : o + i = (0.6932 + 0.173) * q)
      (hq : 0.26321531 < q ∧ q < 0.26321532 ∧ 0.17877849 < i ∧ i < 0.17877850) :
      0.26321531 < q ∧ q < 0.26321532 ∧ 0.04921859 < o ∧ o < 0.04921863 ∧
      0.17877849 < i ∧ i < 0.17877850 := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hq
    exact ⟨h₁,h₂,by linarith,by linarith,h₃,h₄⟩
  exact aux midMass midOut midIn hs mid_exact_bounds

private theorem reserve_aux (m o i : ℝ)
    (h : 0.26321531 < m ∧ m < 0.26321532 ∧ 0.04921859 < o ∧ o < 0.04921863 ∧
      0.17877849 < i ∧ i < 0.17877850) :
    let r := m - 0.10
    0 < r ∧ o < (Real.log 2 + 0.173) * r ∧
      (Real.log 2 + 0.173) * r < i ∧
      2 * 0.6932 / 0.173 * i < 1.432709 := by
  intro r
  obtain ⟨hm,hm',_,ho,hi,hi'⟩ := h
  have hr : 0 < r := by unfold r; linarith
  have h₁ := mul_lt_mul_of_pos_right Real.log_two_gt_d9 hr
  have h₂ := mul_lt_mul_of_pos_right Real.log_two_lt_d9 hr
  exact ⟨hr, by linarith [show r = m - 0.10 from rfl],
    by linarith [show r = m - 0.10 from rfl], by linarith⟩

theorem mid_reserve :
    let r := midMass - 0.10
    0 < r ∧ midOut < (Real.log 2 + 0.173) * r ∧
      (Real.log 2 + 0.173) * r < midIn ∧
      2 * 0.6932 / 0.173 * midIn < 1.432709 :=
  reserve_aux midMass midOut midIn mid_weights

/-- The jump when an old derivative changes its prefix status, independent
of any additional nonnegative jump in the price slope. -/
theorem mid_switch_jump {slope deriv : ℝ} (hs : 1 ≤ slope) (hd : deriv ≤ 0.10) :
    0.90 * (Real.log 2 + 0.173) ≤ (Real.log 2 + 0.173) * (slope - deriv) := by
  rw [mul_comm (0.90:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith only [hs, hd])
    (by linarith only [Real.log_two_gt_d9])

/-- Actual coefficient, then the rounded budget (both strict). -/
theorem mid_error :
    (2 * Real.log 2 / 0.173) * midIn < 1.432709 ∧
      (2 * 0.6932 / 0.173) * midIn < 1.45 := by
  obtain ⟨_, _, _, h⟩ := mid_reserve
  obtain ⟨_, _, _, _, hi, _⟩ := mid_weights
  have aux (i : ℝ) (h₁ : 0.17877849 < i) (h₂ : (2 * 0.6932 / 0.173) * i < 1.432709) :
      (2 * Real.log 2 / 0.173) * i < 1.432709 ∧ (2 * 0.6932 / 0.173) * i < 1.45 := by
    have hc : 2 * Real.log 2 / 0.173 ≤ 2 * 0.6932 / 0.173 := by
      exact div_le_div_of_nonneg_right (by linarith only [Real.log_two_lt_d9]) (by norm_num)
    exact ⟨(mul_le_mul_of_nonneg_right hc (by linarith only [h₁])).trans_lt h₂,
      h₂.trans (by norm_num)⟩
  exact aux midIn hi h

/-- After the two equal-area terms cancel, a total removed width bounded
by (2 log 2 / d) V₂ costs at most 1.45 V₂. This includes V₂ = 0. -/
theorem mid_removed_bound {removed V₂ : ℝ} (hv : 0 ≤ V₂)
    (h : removed ≤ 2 * Real.log 2 / 0.173 * V₂) :
    midIn * removed ≤ 1.45 * V₂ := by
  obtain ⟨_, _, _, _, he, _⟩ := mid_weights
  obtain ⟨her, _⟩ := mid_error
  have hi : 0 ≤ midIn := le_of_lt (lt_trans (by norm_num : (0:ℝ) < 0.17877849) he)
  calc
    _ ≤ midIn * (2 * Real.log 2 / 0.173 * V₂) := mul_le_mul_of_nonneg_left h hi
    _ = (2 * Real.log 2 / 0.173 * midIn) * V₂ := by rw [← mul_assoc, mul_comm midIn]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (le_of_lt her) (by norm_num)) hv

end JointEntropy

