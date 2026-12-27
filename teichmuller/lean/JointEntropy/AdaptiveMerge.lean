import JointEntropy.AdaptivePlane
import JointEntropy.AdaptiveRow
import JointEntropy.NarrowMerge

/-! Adaptive cutoff inside the physical sheet estimate, with the same
1/6 tariff on both projections. Summing the projection bound uses only
the second conclusion of plane_cell, independent of the cutoff. -/
noncomputable section
open MeasureTheory Set Teichmuller
namespace JointEntropy.Grid.Adaptive

variable {d m : ℕ} {p : ℝ} {P : Low.Tariff} {w : Plan}

section
variable [NeZero m] [NeZero d]

theorem merge_row {I : Cell d m → Set ℝ} {D : Set (Cell d m)} {c : Pt (d+1)}
    (hd : ∀ x, x ∈ D ↔ 0 < rowLength I x)
    (hi : ∀ x, MeasurableSet (I x)) (hs : ∀ x, I x ⊆ Ioo 0 1)
    (ht : Adaptive.SheetTest w P p) (hp : 1 < p) (hc : ∀ j, 0 < c j)
    (h₁ : Narrow.FirstProjection d m P p) (i : Fin (d+1)) :
    let E := Narrow.badBase I
    let θ := tilt c i
    let b := merged c i
    Narrow.bill (gMean p c) (qMean p c i) (fun j => qMean p c (i.succAbove j)) P D I ≤
      boost p c i * ((1-θ)*(graphPay p b D (Narrow.firstHt I) + Narrow.payTwo w.α w.A p b E (Narrow.secondHt I)) +
        θ*(graphPay p b D (fun _ => 1) + graphPay p b E (fun _ => 1))) := by
  intro E θ b
  have hc' : 0 ≤ c := fun j => (hc j).le
  have hb (j : Fin d) : 0 < b j :=
    div_pos (hc _) (add_pos zero_lt_one (hc i))
  have hb' : 0 ≤ b := merged_nonneg hc' i
  have hL := (boost_pos p hc' i).le
  have hθ := tilt_mem hc' i
  have hmon := merge_mono hp hc' i
  have hpr (j : Fin d) : Narrow.lateral P D I j ≤ projMass D j + projMass E j := by
    rw [Narrow.lateral, projMass, projMass, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => (Adaptive.plane_cell hd hi hs ht hp zero_lt_one j x).2
  have htot (j : Fin d) : projMass D j + projMass E j ≤ seats D + seats E :=
    add_le_add (proj_seats D j) (proj_seats E j)
  have hmix := merge_balance (qMean_pos p hc' i)
    (fun j => mul_nonneg hL (qMean_pos p hb' j)) hθ (merge_mean hp hc' i)
    hmon.1 hmon.2 ((volume_seats hd hs).trans (le_add_of_nonneg_right (seats_nonneg E)))
    (Narrow.recess_bound hd) hpr htot
  refine hmix.trans ?_
  have h := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (Adaptive.transfer_row hd hi hs ht hp hb h₁) (sub_nonneg.mpr hθ.2))
    (mul_le_mul_of_nonneg_left (pure_pair hp hb' D E) hθ.1)) hL
  refine le_trans (le_of_eq ?_) h
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

theorem fullBill_reduce {a : Table (d+2)} (ha : Positive a)
    (ht : Adaptive.SheetTest w P p) (hp : 1 < p) (h₁ : Narrow.FirstProjection d m P p)
    (k : Fin (d+2)) (i : Fin (d+1)) (A : Set (Cell (d+1) m)) :
    let θ := tilt (core a k i) (crossIndex k i)
    let b := baseCoeff a k i
    let D := foot A i
    let I := tracks A i
    let E := Narrow.badBase I
    Narrow.fullBill a k i p P A ≤
      fullScale a k i p * ((1-θ)*(graphPay p b D (Narrow.firstHt I) + Narrow.payTwo w.α w.A p b E (Narrow.secondHt I)) +
        θ*(graphPay p b D (fun _ => 1) + graphPay p b E (fun _ => 1))) := by
  have hc (j : Fin (d+1)) : 0 < core a k i j := div_pos (ha _ _) (ha _ _)
  have hd (x) : x ∈ foot A i ↔ 0 < rowLength (tracks A i) x := Iff.rfl
  have hself : 0 ≤ selfScale a k i p := Real.rpow_nonneg (ha _ _).le _
  have h := Adaptive.merge_row hd (fun _ => strip_measurable _) (fun _ => strip_sub _)
    ht hp hc h₁ (crossIndex k i)
  dsimp only
  rw [fullScale, mul_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hself)
  simp only [Narrow.fullBill, Narrow.bill, cross_marginal ha hp, side_marginal ha hp,
    edgeMean_eq ha hp, mul_add, Finset.mul_sum, selfScale, core, mul_assoc]
  ring

end

theorem tangential_of_first [NeZero d] (ht : Adaptive.SheetTest w P p) (hp : 1 < p)
    (hpay : Narrow.CanPay p w.α w.A)
    (h₁ : ∀ m : ℕ, [NeZero m] → Narrow.FirstProjection d m P p)
    {a : Table (d+2)} (ha : Positive a) :
    Narrow.TangentialCuts a p P := by
  intro k m hm A i
  apply le_of_mul_le_mul_left _ (pow_pos (Nat.cast_pos.mpr (NeZero.pos m) : 0 < (m:ℝ)) d)
  rw [show k.succAbove i = axis k i from rfl, Narrow.fullBill_eq]
  exact (Adaptive.fullBill_reduce ha ht hp (h₁ m) k i A).trans
    (Narrow.mix_wall ha hp hpay k i A)

/-- The reserve and single-line tests supply the bottom-graph comparison
in all dimensions and on every finite grid. -/
theorem tangential_cuts [NeZero d] {a : Table (d+2)} (ha : Positive a) (hp : 1 < p)
    (hr : Low.Reserve P) (hl : Low.LineTest P p)
    (hpay : Narrow.CanPay p w.α w.A) (ht : Adaptive.SheetTest w P p) : Narrow.TangentialCuts a p P :=
  tangential_of_first ht hp hpay (fun m _ => Narrow.Ramp.first_projection hr hl hp d m) ha

/-- The price-safe table and the four analytic tests suffice for the
full physical face estimate, with no grid hypothesis left. -/
theorem face_cuts_of_tests [NeZero d] {a : Table (d+2)} (ha : Positive a) (hp : 1 < p)
    (hs : PriceSafe a p P.F P.B) (hr : Low.Reserve P) (hl : Low.LineTest P p)
    (hpay : Narrow.CanPay p w.α w.A) (ht : Adaptive.SheetTest w P p) :
    FaceCuts a p (∑ i, rowMean a p i) :=
  Narrow.face_cuts ha hp hs hl (tangential_cuts ha hp hr hl hpay ht)

end JointEntropy.Grid.Adaptive
