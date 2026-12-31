/-
SPDX-License-Identifier: Apache-2.0
A local four-corner constraint controls the pairing with balanced edge transports.
-/
import FlowTransport

noncomputable section
namespace RectangleTransfer.Flow
open Finset
open scoped Classical

variable {X Y : Type*} {E : X → Y → Prop}

/-- The local constraint; no division by two at the four corners. -/
def Local (W : Edge X) (f : Cell E → ℝ) : Prop :=
  ∀ b : Box E, |delta b f| ≤ W b.i b.i'

def slope (f : Cell E → ℝ) (u v : X) (c : Y) : ℝ :=
  atCell f v c - atCell f u c

theorem Local.on_pair {W : Edge X} {f : Cell E → ℝ} (test : Local W f)
    {u v : X} {c d : Y} (hc : E u c ∧ E v c) (hd : E u d ∧ E v d) :
    |slope f u v c - slope f u v d| ≤ W u v := by
  let b : Box E := ⟨u,v,d,c,hd.1,hc.1,hd.2,hc.2⟩
  have eq : slope f u v c - slope f u v d = delta b f := by
    simp only [slope,atCell_inside f hc.1,atCell_inside f hc.2,atCell_inside f hd.1,
      atCell_inside f hd.2,delta,b]
    ring
  rw [eq]
  exact test b

/-- The public box type allows repeated rows and columns; these impose no extra tests
    when the error allowance is nonnegative. -/
lemma distinct_enough {W : Edge X} {f : Cell E → ℝ} (pos : ∀ u v, 0 ≤ W u v)
    (test : ∀ b : Box E, b.i ≠ b.i' → b.j ≠ b.j' → |delta b f| ≤ W b.i b.i') :
    Local W f := by
  rintro ⟨u,v,c,d,hu,hu',hv,hv'⟩
  by_cases a : u=v
  · subst v
    simpa [delta] using pos u u
  by_cases b : c=d
  · subst d
    simpa [delta] using pos u v
  exact test _ a b

/-- If the coefficients have sum zero, only the width of the range on their
    support matters. This includes a completely unused row pair. -/
theorem centered [Fintype Y] (a x : Y → ℝ) (zero : ∑ i, a i = 0) (w : ℝ)
    (osc : ∀ i j, a i ≠ 0 → a j ≠ 0 → |x i - x j| ≤ w) :
    2 * |∑ i, a i * x i| ≤ w * ∑ i, |a i| := by
  by_cases none : ∀ i, a i = 0
  · simp [none]
  push Not at none
  let s := univ.filter (fun i => a i ≠ 0)
  have active : s.Nonempty := by
    obtain ⟨i,hi⟩ := none
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨j,hj,lo⟩ := s.exists_min_image x active
  let z := 2*x j+w
  have point (i) : |a i * (2*x i - z)| ≤ w * |a i| := by
    by_cases e : a i = 0
    · simp [e]
    have ge := lo i (mem_filter.mpr ⟨mem_univ _,e⟩)
    have le := (abs_le.mp (osc i j e (mem_filter.mp hj).2)).2
    have b : |2*x i-z| ≤ w := by
      unfold z
      rw [abs_le]
      constructor <;> linarith
    rw [abs_mul,mul_comm w]
    exact mul_le_mul_of_nonneg_left b (abs_nonneg _)
  have eq : (∑ i, a i * (2*x i-z)) = 2 * ∑ i, a i * x i := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,zero,zero_mul,sub_zero,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have e := (abs_sum_le_sum_abs (fun i => a i * (2*x i-z)) univ).trans
    (sum_le_sum (fun i _ => point i))
  rw [eq,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),← mul_sum] at e
  exact e

variable [Fintype X] [Fintype Y]

omit [Fintype Y] in
/-- Discrete integration by parts with two ordered copies of every edge. -/
theorem by_parts (b : Edge X) (sk : Skew b) (f : Cell E → ℝ) (c : Y) :
    (∑ u, ∑ v, b u v * slope f u v c) =
    2 * ∑ v, boundary b v * atCell f v c := by
  have reverse (u : X) : ∑ v, b u v = -boundary b u := by
    unfold boundary
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun v _ => sk u v
  simp only [slope,mul_sub,sum_sub_distrib]
  rw [sum_comm (f:=fun u v => b u v * atCell f v c)]
  simp only [← sum_mul,reverse,neg_mul,sum_neg_distrib,sub_neg_eq_add,two_mul]
  rfl

theorem sum_charge (W : Edge X) (t : Y → Edge X) :
    2 * (∑ c, charge W (t c)) = ∑ u, ∑ v, W u v * (∑ c, |t c u v|) := by
  rw [mul_sum]
  simp only [charge,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  simp only [mul_sum]

/-- The estimate for an arbitrary signed table. The transports need only
    have the prescribed boundaries, legal support and zero aggregate. -/
theorem estimate {W : Edge X} {f : Cell E → ℝ} (test : Local W f)
    (h : Y → X → ℝ) (t : Y → Edge X)
    (inside : ∀ c, Inside E c (t c))
    (bd : ∀ c v, boundary (t c) v = h c v)
    (zero : ∀ u v, aggregate t u v = 0) :
    2 * |∑ c, ∑ x, h c x * atCell f x c| ≤ ∑ c, charge W (t c) := by
  have eq : (∑ u, ∑ v, ∑ c, t c u v * slope f u v c) =
      2 * (∑ c, ∑ x, h c x * atCell f x c) := by
    rw [mul_sum]
    calc
      _ = ∑ u, ∑ c, ∑ v, t c u v * slope f u v c :=
        sum_congr rfl (fun u _ => sum_comm)
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro c _
        rw [by_parts _ (inside c).1]
        simp only [bd]
  have result : 2 * |∑ u, ∑ v, ∑ c, t c u v * slope f u v c| ≤
      2 * ∑ c, charge W (t c) := by
    rw [sum_charge]
    refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)) ?_
    rw [mul_sum]
    apply sum_le_sum
    intro u _
    refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)) ?_
    rw [mul_sum]
    apply sum_le_sum
    intro v _
    exact centered (fun c => t c u v) (slope f u v) (zero u v) (W u v)
      (fun i j a b => test.on_pair ((inside i).2 _ _ a) ((inside j).2 _ _ b))
  rw [eq,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at result
  linarith

end RectangleTransfer.Flow
