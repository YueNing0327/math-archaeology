import JointEntropy.DecDefs
import JointEntropy.DecCollect
import JointEntropy.DecInvoice
import JointEntropy.DecLedger
import JointEntropy.DecRow
import JointEntropy.MergeRow

/-! Fix a face and merge its incoming normal into one of its side axes.
The arithmetic of seats and the mixed means are price-independent.
The two-layer comparison and the lateral invoice use the ten-dimensional tariff. -/
noncomputable section
open MeasureTheory Set Teichmuller
namespace JointEntropy.Grid.Dec

variable {d m : ℕ} {p r : ℝ}

section
variable [NeZero m] [NeZero d]

theorem merge_row {I : Cell d m → Set ℝ} {D : Set (Cell d m)} {c : Pt (d+1)}
    (hd : ∀ x, x ∈ D ↔ 0 < rowLength I x)
    (hi : ∀ x, MeasurableSet (I x)) (hs : ∀ x, I x ⊆ Ioo 0 1)
    (hr : Ten.admissible r) (hp : p ∈ Icc (6.208:ℝ) 6.21) (hc : ∀ j, 0 < c j)
    (h₁ : FirstProjection d m r p) (i : Fin (d+1)) :
    let E := badBase I
    let θ := tilt c i
    let b := merged c i
    bill (gMean p c) (qMean p c i) (fun j => qMean p c (i.succAbove j)) r D I ≤
      boost p c i * ((1-θ)*(graphPay p b D (firstHt I) + payTwo p b E (secondHt I)) +
        θ*(graphPay p b D (fun _ => 1) + graphPay p b E (fun _ => 1))) := by
  intro E θ b
  have hp' : 1 < p := by linarith only [hp.1]
  have hc' : 0 ≤ c := fun j => (hc j).le
  have hb (j : Fin d) : 0 < b j :=
    div_pos (hc _) (add_pos zero_lt_one (hc i))
  have hb' : 0 ≤ b := merged_nonneg hc' i
  have hL := (boost_pos p hc' i).le
  have hθ := tilt_mem hc' i
  have hmon := merge_mono hp' hc' i
  have hpr (j : Fin d) : lateral r D I j ≤ projMass D j + projMass E j :=
    (Dec.plane_ledger hd hi hs hr hp zero_lt_one j).2
  have htot (j : Fin d) : projMass D j + projMass E j ≤ seats D + seats E :=
    add_le_add (proj_seats D j) (proj_seats E j)
  have hmix := merge_balance (qMean_pos p hc' i)
    (fun j => mul_nonneg hL (qMean_pos p hb' j)) hθ (merge_mean hp' hc' i)
    hmon.1 hmon.2 ((volume_seats hd hs).trans (le_add_of_nonneg_right (seats_nonneg E)))
    (recess_bound hd) hpr htot
  refine hmix.trans ?_
  have h := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (Dec.transfer_row hd hi hs hr hp hb h₁) (sub_nonneg.mpr hθ.2))
    (mul_le_mul_of_nonneg_left (pure_pair hp' hb' D E) hθ.1)) hL
  refine le_trans (le_of_eq ?_) h
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

theorem fullBill_reduce {a : Table (d+2)} (ha : Positive a)
    (hr : Ten.admissible r) (hp : p ∈ Icc (6.208:ℝ) 6.21) (h₁ : FirstProjection d m r p)
    (k : Fin (d+2)) (i : Fin (d+1)) (A : Set (Cell (d+1) m)) :
    let θ := tilt (core a k i) (crossIndex k i)
    let b := baseCoeff a k i
    let D := foot A i
    let I := tracks A i
    let E := badBase I
    fullBill a k i p r A ≤
      fullScale a k i p * ((1-θ)*(graphPay p b D (firstHt I) + payTwo p b E (secondHt I)) +
        θ*(graphPay p b D (fun _ => 1) + graphPay p b E (fun _ => 1))) := by
  have hp' : 1 < p := by linarith only [hp.1]
  have hc (j : Fin (d+1)) : 0 < core a k i j := div_pos (ha _ _) (ha _ _)
  have hd (x) : x ∈ foot A i ↔ 0 < rowLength (tracks A i) x := Iff.rfl
  have ht : 0 ≤ selfScale a k i p := Real.rpow_nonneg (ha _ _).le _
  have h := Dec.merge_row hd (fun _ => strip_measurable _) (fun _ => strip_sub _)
    hr hp hc h₁ (crossIndex k i)
  dsimp only
  rw [fullScale, mul_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h ht)
  simp only [fullBill, bill, cross_marginal ha hp', side_marginal ha hp',
    edgeMean_eq ha hp', mul_add, Finset.mul_sum, selfScale, core, mul_assoc]
  ring

end

theorem tangential_of_first [NeZero d] (hr : Ten.admissible r) (hp : p ∈ Icc (6.208:ℝ) 6.21)
    (h₁ : ∀ m : ℕ, [NeZero m] → FirstProjection d m r p)
    {a : Table (d+2)} (ha : Positive a) :
    TangentialCuts a p 1.431 (Ten.B r) := by
  intro k m hm A i
  apply le_of_mul_le_mul_left _ (pow_pos (Nat.cast_pos.mpr (NeZero.pos m) : 0 < (m:ℝ)) d)
  rw [show k.succAbove i = axis k i from rfl, Dec.fullBill_eq]
  exact (Dec.fullBill_reduce ha hr hp (h₁ m) k i A).trans
    (Dec.mix_wall ha ⟨by linarith only [hp.1], hp.2⟩ k i A)

end JointEntropy.Grid.Dec
