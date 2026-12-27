import JointEntropy.RefinedRow
import JointEntropy.HexPhysical
import JointEntropy.HexCollect
import JointEntropy.HexRampClaim

noncomputable section
open MeasureTheory Set Teichmuller
namespace JointEntropy.Grid.Refined
open JointEntropy.Grid.Adaptive (Plan)

variable {d m : ℕ} {p : ℝ} {w : Plan}

section
variable [NeZero m] [NeZero d]

theorem merge_row {I : Cell d m → Set ℝ} {D : Set (Cell d m)} {c : Pt (d+1)}
    (hd : ∀ x, x ∈ D ↔ 0 < rowLength I x)
    (hi : ∀ x, MeasurableSet (I x)) (hs : ∀ x, I x ⊆ Ioo 0 1)
    (ht : Refined.SheetTest w p) (hp : 1 < p) (hc : ∀ j, 0 < c j)
    (h₁ : Six.FirstProjection d m p) (i : Fin (d+1)) :
    let E := Six.badBase I
    let θ := tilt c i
    let b := merged c i
    Six.bill (gMean p c) (qMean p c i) (fun j => qMean p c (i.succAbove j)) D I ≤
      boost p c i * ((1-θ)*(graphPay p b D (Six.firstHt I) + Six.payTwo w.α w.A p b E (Six.secondHt I)) +
        θ*(graphPay p b D (fun _ => 1) + graphPay p b E (fun _ => 1))) := by
  intro E θ b
  have hc' : 0 ≤ c := fun j => (hc j).le
  have hb (j : Fin d) : 0 < b j :=
    div_pos (hc _) (add_pos zero_lt_one (hc i))
  have hb' : 0 ≤ b := merged_nonneg hc' i
  have hL := (boost_pos p hc' i).le
  have hθ := tilt_mem hc' i
  have hmon := merge_mono hp hc' i
  have hpr (j : Fin d) : Six.lateral D I j ≤ projMass D j + projMass E j := by
    rw [Six.lateral, projMass, projMass, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => (Refined.plane_cell hd hi hs ht hp zero_lt_one j x).2
  have htot (j : Fin d) : projMass D j + projMass E j ≤ seats D + seats E :=
    add_le_add (proj_seats D j) (proj_seats E j)
  have hmix := merge_balance (qMean_pos p hc' i)
    (fun j => mul_nonneg hL (qMean_pos p hb' j)) hθ (merge_mean hp hc' i)
    hmon.1 hmon.2 ((volume_seats hd hs).trans (le_add_of_nonneg_right (seats_nonneg E)))
    (Six.recess_bound hd) hpr htot
  refine hmix.trans ?_
  have h := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (Refined.transfer_row hd hi hs ht hp hb h₁) (sub_nonneg.mpr hθ.2))
    (mul_le_mul_of_nonneg_left (pure_pair hp hb' D E) hθ.1)) hL
  refine le_trans (le_of_eq ?_) h
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

theorem fullBill_reduce {a : Table (d+2)} (ha : Positive a)
    (ht : Refined.SheetTest w p) (hp : 1 < p) (h₁ : Six.FirstProjection d m p)
    (k : Fin (d+2)) (i : Fin (d+1)) (A : Set (Cell (d+1) m)) :
    let θ := tilt (core a k i) (crossIndex k i)
    let b := baseCoeff a k i
    let D := foot A i
    let I := tracks A i
    let E := Six.badBase I
    Six.fullBill a k i p A ≤
      fullScale a k i p * ((1-θ)*(graphPay p b D (Six.firstHt I) + Six.payTwo w.α w.A p b E (Six.secondHt I)) +
        θ*(graphPay p b D (fun _ => 1) + graphPay p b E (fun _ => 1))) := by
  have hc (j : Fin (d+1)) : 0 < core a k i j := div_pos (ha _ _) (ha _ _)
  have hd (x) : x ∈ foot A i ↔ 0 < rowLength (tracks A i) x := Iff.rfl
  have hself : 0 ≤ selfScale a k i p := Real.rpow_nonneg (ha _ _).le _
  have h := Refined.merge_row hd (fun _ => strip_measurable _) (fun _ => strip_sub _)
    ht hp hc h₁ (crossIndex k i)
  dsimp only
  rw [fullScale, mul_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hself)
  simp only [Six.fullBill, Six.bill, cross_marginal ha hp, side_marginal ha hp,
    edgeMean_eq ha hp, mul_add, Finset.mul_sum, selfScale, core, mul_assoc]
  ring

end

theorem tangential_of_first [NeZero d] (ht : Refined.SheetTest w p) (hp : 1 < p)
    (hpay : Six.CanPay p w.α w.A)
    (h₁ : ∀ m : ℕ, [NeZero m] → Six.FirstProjection d m p)
    {a : Table (d+2)} (ha : Positive a) :
    Six.TangentialCuts a p := by
  intro k m hm A i
  apply le_of_mul_le_mul_left _ (pow_pos (Nat.cast_pos.mpr (NeZero.pos m) : 0 < (m:ℝ)) d)
  rw [show k.succAbove i = axis k i from rfl, Six.fullBill_eq]
  exact (Refined.fullBill_reduce ha ht hp (h₁ m) k i A).trans
    (Six.mix_wall ha hp hpay k i A)


theorem cuts_of_sheets [NeZero d] {a : Table (d+2)} (ha : Positive a)
    (hp : p ∈ Ioc (1:ℝ) (R 6)) (hs : PriceSafe a p 2.0472 sixNegative)
    (hr : Hex.Reserve) (hpay : Six.CanPay p w.α w.A) (ht : SheetTest w p) :
    FaceCuts a p (∑ i, rowMean a p i) :=
  Six.face_cuts ha hp hs
    (tangential_of_first ht hp.1 hpay (fun m _ => Six.Ramp.first_of_reserve hr hp d m) ha)

end JointEntropy.Grid.Refined
