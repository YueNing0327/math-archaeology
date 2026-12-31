/-
SPDX-License-Identifier: Apache-2.0
The sign of b u v is positive from u to v; divergence means inflow minus outflow.
Both orientations are stored. Every edge cost is therefore halved.
-/
import FlowData

noncomputable section
namespace RectangleTransfer.Flow
open Finset

variable {X Y : Type*} {E : X → Y → Prop}

abbrev Edge (X : Type*) := X → X → ℝ

def Skew (b : Edge X) : Prop := ∀ u v, b u v = - b v u

lemma Skew.diag {b : Edge X} (h : Skew b) (u : X) : b u u = 0 := by linarith [h u u]

/-- Storage of an undirected edge relation. Loops always have zero flow. -/
def joint (E : X → Y → Prop) (u v : X) : Prop := ∃ c, E u c ∧ E v c

def OnRows (E : X → Y → Prop) (b : Edge X) : Prop :=
  Skew b ∧ ∀ u v, b u v ≠ 0 → joint E u v

def Inside (E : X → Y → Prop) (c : Y) (b : Edge X) : Prop :=
  Skew b ∧ ∀ u v, b u v ≠ 0 → E u c ∧ E v c

variable [Fintype X]

def boundary (b : Edge X) (v : X) : ℝ := ∑ u, b u v
def Closed (b : Edge X) : Prop := ∀ v, boundary b v = 0

/-- With symmetric prices this is exactly the once-per-edge norm in Transfer §2. -/
def charge (W b : Edge X) : ℝ := (∑ u, ∑ v, W u v * |b u v|) / 2

def unit : Edge X := fun _ _ => 1
def length (b : Edge X) : ℝ := charge unit b

lemma length_eq (b : Edge X) : 2 * length b = ∑ u, ∑ v, |b u v| := by
  simp only [length,charge,unit,one_mul,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

lemma length_nonneg (b : Edge X) : 0 ≤ length b := by
  have h : 0 ≤ ∑ u, ∑ v, |b u v| := sum_nonneg fun u _ => sum_nonneg fun v _ => abs_nonneg _
  rw [← length_eq] at h
  linarith

section OneColumn
variable (h : X → ℝ)

def incoming (v : X) : ℝ := max (h v) 0
def outgoing (u : X) : ℝ := max (-h u) 0
def surplus : ℝ := ∑ v, incoming h v

omit [Fintype X] in
lemma split_mass (x : X) :
    incoming h x - outgoing h x = h x ∧ incoming h x + outgoing h x = |h x| := by
  unfold incoming outgoing
  rcases le_total 0 (h x) with e | e
  · simp [e,abs_of_nonneg e]
  · simp [e,abs_of_nonpos e]

lemma balanced (zero : ∑ x, h x = 0) : (∑ u, outgoing h u) = surplus h := by
  have h' : ∑ x, (incoming h x - outgoing h x) = 0 :=
    (sum_congr rfl (fun x _ => (split_mass h x).1)).trans zero
  rw [sum_sub_distrib] at h'
  exact (sub_eq_zero.mp h').symm

lemma surplus_eq (zero : ∑ x, h x = 0) : 2*surplus h = ∑ x, |h x| := by
  have e := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun x _ => (split_mass h x).2)
  rw [sum_add_distrib,balanced h zero] at e
  rw [two_mul]
  exact e

/-- Residual product coupling. A zero surplus yields the zero transport. -/
def ship (u v : X) : ℝ := outgoing h u * incoming h v / surplus h

lemma ship_nonneg (u v : X) : 0 ≤ ship h u v :=
  div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _))
    (sum_nonneg (fun _ _ => le_max_right _ _))

lemma ship_in (zero : ∑ x, h x = 0) (v : X) :
    ∑ u, ship h u v = incoming h v := by
  by_cases s : surplus h = 0
  · have e := (sum_eq_zero_iff_of_nonneg
      (s:=univ) (f:=incoming h) (fun i _ => le_max_right _ _)).mp s v (mem_univ _)
    simp [ship,s,e]
  · simp only [ship,div_eq_mul_inv,← sum_mul,balanced h zero]
    rw [← div_eq_mul_inv,mul_div_cancel_left₀ _ s]

lemma ship_out (zero : ∑ x, h x = 0) (u : X) :
    ∑ v, ship h u v = outgoing h u := by
  by_cases s : surplus h = 0
  · have e := (sum_eq_zero_iff_of_nonneg
      (s:=univ) (f:=outgoing h) (fun i _ => le_max_right _ _)).mp
        ((balanced h zero).trans s) u (mem_univ _)
    simp [ship,s,e]
  · simp only [ship,div_eq_mul_inv,← sum_mul,← mul_sum]
    change outgoing h u * surplus h * (surplus h)⁻¹ = _
    rw [← div_eq_mul_inv,mul_div_cancel_right₀ _ s]

def transport : Edge X := fun u v => ship h u v - ship h v u

lemma transport_skew : Skew (transport h) := by
  intro u v
  simp [transport]

theorem transport_boundary (zero : ∑ x, h x = 0) (v : X) :
    boundary (transport h) v = h v := by
  simp only [boundary,transport,sum_sub_distrib,ship_in h zero,ship_out h zero]
  exact (split_mass h v).1

lemma ship_abs (u v : X) : |transport h u v| = ship h u v + ship h v u := by
  unfold transport
  rcases le_total 0 (h u) with e | e
  · have z : ship h u v = 0 := by simp [ship,outgoing,e]
    simp [z,abs_of_nonneg (ship_nonneg h v u)]
  · have z : ship h v u = 0 := by simp [ship,incoming,e]
    simp [z,abs_of_nonneg (ship_nonneg h u v)]

theorem transport_length (zero : ∑ x, h x = 0) :
    2 * length (transport h) = ∑ x, |h x| := by
  rw [length_eq,← surplus_eq h zero,two_mul]
  simp only [ship_abs,sum_add_distrib,ship_in h zero,ship_out h zero,balanced h zero]
  rfl

lemma transport_inside {c : Y} (support : ∀ x, ¬E x c → h x = 0) :
    Inside E c (transport h) := by
  refine ⟨transport_skew h,?_⟩
  intro u v nz
  constructor
  · by_contra e
    exact nz (by simp [transport,ship,incoming,outgoing,support u e])
  · by_contra e
    exact nz (by simp [transport,ship,incoming,outgoing,support v e])
end OneColumn

variable [Fintype Y]

def aggregate (s : Y → Edge X) : Edge X := fun u v => ∑ c, s c u v

omit [Fintype X] in
lemma aggregate_of_inside {s : Y → Edge X} (legal : ∀ c, Inside E c (s c)) :
    OnRows E (aggregate s) := by
  constructor
  · intro u v
    unfold aggregate
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun c _ => (legal c).1 u v
  · intro u v nz
    by_contra bad
    apply nz
    apply sum_eq_zero
    intro c _
    by_contra e
    exact bad ⟨c,(legal c).2 _ _ e⟩

lemma aggregate_length (s : Y → Edge X) :
    length (aggregate s) ≤ ∑ c, length (s c) := by
  have h : 2 * length (aggregate s) ≤ 2 * ∑ c, length (s c) := by
    rw [length_eq,mul_sum]
    simp only [length_eq]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun c u => ∑ v, |s c u v|)]
    apply sum_le_sum
    intro u _
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun c v => |s c u v|)]
    exact sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _)
  linarith

/-- Construct the column transports directly, measuring their cost exactly. -/
theorem transport_plan (P Q : Law E) (hr : rows P = rows Q) (hc : cols P = cols Q) :
    ∃ s : Y → Edge X, (∀ c, Inside E c (s c)) ∧
      (∀ c x, boundary (s c) x = signed P Q c x) ∧
      Closed (aggregate s) ∧ (∑ c, length (s c)) = distance P Q := by
  let s := fun c => transport (signed P Q c)
  have ready (c : Y) (x : X) : boundary (s c) x = signed P Q c x :=
    transport_boundary _ (signed_cols P Q hc c) x
  refine ⟨s,fun c => transport_inside _ (fun _ => signed_legal P Q),ready,?_,?_⟩
  · intro v
    unfold boundary aggregate
    rw [sum_comm]
    exact (sum_congr rfl (fun c _ => ready c v)).trans (signed_rows P Q hr v)
  · have h : 2 * (∑ c, length (s c)) = 2 * distance P Q := by
      rw [mul_sum,distance_eq]
      exact sum_congr rfl fun c _ => transport_length _ (signed_cols P Q hc c)
    linarith

end RectangleTransfer.Flow
