import JointEntropy.MergeMean
import JointEntropy.MergeMono
import JointEntropy.MergeBalance
import JointEntropy.MergeSeats
import JointEntropy.MergeOrder
import JointEntropy.TransferRow

/-! Apply both projections to the *same* graph, then unfold the
fixed-axis edge. The projection premise only concerns bottom graphs. -/
noncomputable section
open MeasureTheory Set Teichmuller
namespace JointEntropy.Grid

variable {d m : ℕ} {p r : ℝ}

theorem seats_card (D : Set (Cell d m)) : seats D = (D.ncard:ℝ) := by
  rw [Set.ncard_eq_toFinset_card D]
  simp only [seats, weightSum_eq, Finset.sum_const,
    nsmul_eq_mul, mul_one]

theorem qMean_pos {c : Pt d} (p : ℝ) (hc : 0 ≤ c) (j : Fin d) :
    0 ≤ qMean p c j := by
  apply integral_nonneg
  intro u
  exact mul_nonneg (mul_nonneg (hc j) (Real.rpow_nonneg (abs_nonneg _) _))
    (Real.rpow_nonneg (add_nonneg zero_le_one (powerSum_nonneg p hc u)) _)

theorem tilt_mem {c : Pt (d+1)} (hc : 0 ≤ c) (i : Fin (d+1)) :
    tilt c i ∈ Icc (0:ℝ) 1 := by
  have h : 0 < 1+c i := add_pos_of_pos_of_nonneg zero_lt_one (hc i)
  exact ⟨div_nonneg (hc i) h.le, (div_le_one h).mpr (le_add_of_nonneg_left zero_le_one)⟩

theorem boost_pos {c : Pt (d+1)} (p : ℝ) (hc : 0 ≤ c) (i : Fin (d+1)) :
    0 < boost p c i := Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (hc i)) _

variable [NeZero m]

theorem pure_pair {c : Pt d} (hp : 1 < p) (hc : 0 ≤ c) (D E : Set (Cell d m)) :
    gMean p c * (seats D + seats E) + (∑ j, qMean p c j * (projMass D j + projMass E j)) ≤
    graphPay p c D (fun _ => 1) + graphPay p c E (fun _ => 1) := by
  simp only [seats_card, mul_add, Finset.sum_add_distrib]
  rw [add_add_add_comm]
  exact add_le_add (pure_projection hp hc D) (pure_projection hp hc E)

variable [NeZero d]

theorem merge_row {I : Cell d m → Set ℝ} {D : Set (Cell d m)} {c : Pt (d+1)}
    (hd : ∀ x, x ∈ D ↔ 0 < rowLength I x)
    (hi : ∀ x, MeasurableSet (I x)) (hs : ∀ x, I x ⊆ Ioo 0 1)
    (hr : 9 ≤ r) (hp : p ∈ Icc (5:ℝ) 6.07) (hc : ∀ j, 0 < c j)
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
    (plane_ledger hd hi hs hr hp zero_lt_one j).2
  have htot (j : Fin d) : projMass D j + projMass E j ≤ seats D + seats E :=
    add_le_add (proj_seats D j) (proj_seats E j)
  have hmix := merge_balance (qMean_pos p hc' i)
    (fun j => mul_nonneg hL (qMean_pos p hb' j)) hθ (merge_mean hp' hc' i)
    hmon.1 hmon.2 ((volume_seats hd hs).trans (le_add_of_nonneg_right (seats_nonneg E)))
    (recess_bound hd) hpr htot
  refine hmix.trans ?_
  have h := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (transfer_row hd hi hs hr hp hb h₁) (sub_nonneg.mpr hθ.2))
    (mul_le_mul_of_nonneg_left (pure_pair hp' hb' D E) hθ.1)) hL
  refine le_trans (le_of_eq ?_) h
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

theorem fullBill_reduce {a : Table (d+2)} (ha : Positive a)
    (hr : 9 ≤ r) (hp : p ∈ Icc (5:ℝ) 6.07) (h₁ : FirstProjection d m r p)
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
  have h := merge_row hd (fun _ => strip_measurable _) (fun _ => strip_sub _)
    hr hp hc h₁ (crossIndex k i)
  dsimp only
  rw [fullScale, mul_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h ht)
  simp only [fullBill, bill, cross_marginal ha hp', side_marginal ha hp',
    edgeMean_eq ha hp', mul_add, Finset.mul_sum, selfScale, core, mul_assoc]
  ring

end JointEntropy.Grid
