/-
SPDX-License-Identifier: Apache-2.0
From a closed-flow filling inequality to the expectation bound, with unweighted
and weighted versions. The given domain need not have any dedicated edge columns.
-/
import FlowEstimate

noncomputable section
namespace RectangleTransfer.Flow
open Finset

variable {X Y : Type*} {E : X → Y → Prop}
variable [Fintype X] [Fintype Y]

/-- A filling of b by column cycles (not necessarily simple). -/
structure Fills (E : X → Y → Prop) (b : Edge X) (z : Y → Edge X) : Prop where
  inside : ∀ c, Inside E c (z c)
  closed : ∀ c, Closed (z c)
  result : aggregate z = b

/-- The geometric assumption. It makes no reference to data tables or readings. -/
def FillingBound (E : X → Y → Prop) (L : ℝ) : Prop :=
  ∀ b : Edge X, OnRows E b → Closed b →
    ∃ z : Y → Edge X, Fills E b z ∧ (∑ c, length (z c)) ≤ L * length b

omit [Fintype X] [Fintype Y] in
lemma Inside.subtract {c : Y} {a b : Edge X} (ha : Inside E c a) (hb : Inside E c b) :
    Inside E c (fun u v => a u v - b u v) := by
  constructor
  · intro u v
    dsimp only
    rw [ha.1 u v,hb.1 u v]
    ring
  · intro u v nz
    by_cases h : a u v = 0
    · exact hb.2 u v (by intro e;exact nz (by simp only [h,e,sub_self]))
    · exact ha.2 u v h

omit [Fintype Y] in
lemma charge_sub {W : Edge X} (pw : ∀ u v, 0 ≤ W u v) (a b : Edge X) :
    charge W (fun u v => a u v - b u v) ≤ charge W a + charge W b := by
  have step : (∑ u, ∑ v, W u v * |a u v - b u v|) ≤
      (∑ u, ∑ v, W u v * |a u v|) + ∑ u, ∑ v, W u v * |b u v| := by
    simp only [← sum_add_distrib]
    apply sum_le_sum
    intro u _
    apply sum_le_sum
    intro v _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) (pw u v)
  unfold charge
  linarith

/-- Subtract the filling column by column. Only the aggregate changes, not
    the boundary in any column. -/
theorem repair {W : Edge X} {f : Cell E → ℝ} (pw : ∀ u v, 0 ≤ W u v)
    (test : Local W f) (h : Y → X → ℝ) (s z : Y → Edge X)
    (legal : ∀ c, Inside E c (s c)) (bd : ∀ c x, boundary (s c) x = h c x)
    (fill : Fills E (aggregate s) z) :
    2 * |∑ c, ∑ x, h c x * atCell f x c| ≤
      (∑ c, charge W (s c)) + ∑ c, charge W (z c) := by
  let t := fun c u v => s c u v - z c u v
  have on (c : Y) : Inside E c (t c) := (legal c).subtract (fill.inside c)
  have border (c : Y) (x : X) : boundary (t c) x = h c x := by
    have e := fill.closed c x
    unfold boundary at e
    unfold boundary t
    rw [sum_sub_distrib,e,sub_zero]
    exact bd c x
  have neutral (u v : X) : aggregate t u v = 0 := by
    have eq := congrFun (congrFun fill.result u) v
    unfold aggregate at eq
    unfold aggregate t
    rw [sum_sub_distrib,eq,sub_self]
  refine (estimate test h t on border neutral).trans ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun c _ => charge_sub pw (s c) (z c)

/-- Rebate for opposite flows in different columns. The price bound is
    needed only on nontrivial edges that actually occur in the row graph. -/
lemma rebate {W : Edge X} {w : ℝ}
    (bound : ∀ u v, u ≠ v → joint E u v → W u v ≤ w)
    (s : Y → Edge X) (legal : ∀ c, Inside E c (s c)) :
    (∑ c, charge W (s c)) ≤ charge W (aggregate s) +
      w * ((∑ c, length (s c)) - length (aggregate s)) := by
  have point (u v : X) :
      W u v * ∑ c, |s c u v| ≤ W u v * |aggregate s u v| +
        w * ((∑ c, |s c u v|) - |aggregate s u v|) := by
    by_cases z : ∀ c, s c u v = 0
    · simp [aggregate,z]
    push Not at z
    obtain ⟨c,hc⟩ := z
    have ne : u ≠ v := by
      intro h
      subst v
      exact hc ((legal c).1.diag _)
    have pw := bound u v ne ⟨c,(legal c).2 _ _ hc⟩
    have cost : |aggregate s u v| ≤ ∑ c, |s c u v| := abs_sum_le_sum_abs _ _
    linarith only [mul_le_mul_of_nonneg_right pw (sub_nonneg.mpr cost)]
  have e := sum_le_sum (s:=univ) fun u _ => sum_le_sum (s:=univ) fun v _ => point u v
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib] at e
  have a := sum_charge W s
  have b := sum_charge (unit : Edge X) s
  simp only [unit,one_mul] at b
  change 2 * ∑ c, length (s c) = _ at b
  have c : 2 * charge W (aggregate s) = ∑ u, ∑ v, W u v * |aggregate s u v| := by
    unfold charge
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have d := length_eq (aggregate s)
  rw [← a,← b,← c,← d] at e
  linarith

/-- The weighted geometric premise is stated at the exact target cost.
    One need not postulate attainment separately when providing a filling. -/
def WeightedFilling (E : X → Y → Prop) (W : Edge X) (K : ℝ) : Prop :=
  ∀ b : Edge X, OnRows E b → Closed b →
    ∃ z : Y → Edge X, Fills E b z ∧
      charge W b + (∑ c, charge W (z c)) ≤ 2*K*length b

/-- The weighted upper half of (2), applying also to the unaugmented domain.
    We only ask for a single constant K such that all edge prices are ≤ 2K
    and the weighted closed-flow bound holds. -/
theorem weighted {K : ℝ} {W : Edge X} {f : Cell E → ℝ}
    (pw : ∀ u v, 0 ≤ W u v)
    (edge : ∀ u v, u ≠ v → joint E u v → W u v ≤ 2*K)
    (fills : WeightedFilling E W K)
    (test : Local W f)
    (P Q : Law E) (hr : rows P = rows Q) (hc : cols P = cols Q) :
    |expectation P f - expectation Q f| ≤ K * distance P Q := by
  obtain ⟨s,legal,bd,closed,cost⟩ := transport_plan P Q hr hc
  obtain ⟨z,fill,hz⟩ := fills _ (aggregate_of_inside legal) closed
  have cap := repair pw test (signed P Q) s z legal bd fill
  have save := rebate edge s legal
  rw [cost] at save
  rw [expectation_signed]
  linarith

omit [Fintype Y] in
lemma constant_charge (w : ℝ) (b : Edge X) :
    charge (fun _ _ => w) b = w * length b := by
  unfold length charge unit
  simp only [one_mul,← mul_sum]
  ring

theorem uniform_to_weighted {L w : ℝ} (pw : 0 ≤ w) (fills : FillingBound E L) :
    WeightedFilling E (fun _ _ => w) (w*(1+L)/2) := by
  intro b legal closed
  obtain ⟨z,hz,cost⟩ := fills b legal closed
  refine ⟨z,hz,?_⟩
  simp only [constant_charge,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left cost pw]

/-- The bound with the actual total variation of the two laws retained. -/
theorem scaled {L w : ℝ} (nL : 0 ≤ L) (nw : 0 ≤ w) (fills : FillingBound E L)
    (f : Cell E → ℝ) (test : ∀ b : Box E, |delta b f| ≤ w)
    (P Q : Law E) (hr : rows P = rows Q) (hc : cols P = cols Q) :
    |expectation P f - expectation Q f| ≤ w*(1+L)/2 * distance P Q := by
  have e : w ≤ 2*(w*(1+L)/2) := by linarith only [mul_nonneg nw nL]
  exact weighted (W:=fun _ _ => w) (fun _ _ => nw) (fun _ _ _ _ => e)
    (uniform_to_weighted nw fills) test P Q hr hc

/-- Direct transfer: no dedicated columns are assumed. -/
theorem transfer {L w : ℝ} (nL : 0 ≤ L) (nw : 0 ≤ w) (fills : FillingBound E L)
    (f : Cell E → ℝ) (test : ∀ b : Box E, |delta b f| ≤ w)
    (P Q : Law E) (hr : rows P = rows Q) (hc : cols P = cols Q) :
    |expectation P f - expectation Q f| ≤ w*(1+L)/2 := by
  have nn : 0 ≤ w*(1+L)/2 :=
    div_nonneg (mul_nonneg nw (add_nonneg zero_le_one nL)) (by norm_num)
  exact (scaled nL nw fills f test P Q hr hc).trans
    (mul_le_of_le_one_right nn (distance_le_one P Q))

end RectangleTransfer.Flow
