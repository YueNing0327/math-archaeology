import JointEntropy.QuartDefs
import JointEntropy.MergeRow
import JointEntropy.KernelProjection

/-! On the lower-dimensional base use the actual row length on D
and zero height on the additional support E. Only a nonnegative kernel
loss is relaxed, by replacing qHat with the larger marginal qMean. -/

open MeasureTheory Set Teichmuller
namespace JointEntropy.Grid.Quart

variable {d m : ℕ} {p : ℝ}

theorem widthCharge_nonneg (hp : 1 < p) (D : Set (Cell d m))
    (v : Cell d m → ℝ) (j : Fin d) : 0 ≤ widthCharge p D v j := by
  refine Finset.sum_nonneg fun x _ => integral_nonneg fun t => ?_
  have hb := (frac_mem (line D j x)).1
  rcases hb.eq_or_lt with h | h
  · simp [levelBill, ← h]
  apply mul_nonneg h.le
  refine kernel_nonneg hp ⟨div_nonneg (frac_mem _).1 h.le, (div_le_one h).mpr ?_⟩
  rw [← width_split]
  exact sub_le_self _ (frac_mem _).1

theorem transfer_le (hp : 1 < p) (D : Set (Cell d m)) (I : Cell d m → Set ℝ) (j : Fin d) :
    transfer p D I j ≤ projMass D j + projMass (badBase I) j :=
  sub_le_self _ (widthCharge_nonneg hp D (rowLength I) j)

private theorem zero_height [NeZero m] (hp : 1 < p) {c : Pt d} (hc : 0 ≤ c) (E : Set (Cell d m)) :
    (∑ j, qMean p c j * projMass E j) ≤ graphPay p c E (fun _ => 0) := by
  have h := second_projection hp hc E (fun _ => 0) (fun _ => le_rfl)
  have he : blockVolume E (fun _ => 0) = 0 := by simp [blockVolume, weightSum_eq]
  simpa only [he, constant_T2, Finset.sum_const_zero, mul_zero, sub_zero, zero_add] using h

theorem projection_pair [NeZero m] (hp : 1 < p) {c : Pt d} (hc : 0 ≤ c) (D : Set (Cell d m))
    (I : Cell d m → Set ℝ) :
    gMean p c * blockVolume D (rowLength I) + (∑ j, qMean p c j * transfer p D I j) ≤
      graphPay p c D (rowLength I) + graphPay p c (badBase I) (fun _ => 0) := by
  refine le_trans ?_ (add_le_add
    (second_projection hp hc D (rowLength I) (fun _ => measureReal_nonneg))
    (zero_height hp hc (badBase I)))
  rw [add_assoc, ← Finset.sum_add_distrib]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
  have h := mul_le_mul_of_nonneg_right (qHat_bounds hp hc j).2
    (widthCharge_nonneg hp D (rowLength I) j)
  unfold transfer
  unfold widthCharge at h ⊢
  linarith only [h]

private theorem relative_row [NeZero m] {I : Cell d m → Set ℝ} {D : Set (Cell d m)} {c : Pt (d+1)}
    (hd : ∀ x, x ∈ D ↔ 0 < rowLength I x) (hs : ∀ x, I x ⊆ Ioo 0 1)
    (hp : 1 < p) (hc : 0 ≤ c) (i : Fin (d+1)) :
    let E := badBase I
    let θ := tilt c i
    let b := merged c i
    paper (gMean p c) (qMean p c i) (fun j => qMean p c (i.succAbove j)) p D I ≤
      boost p c i * ((1-θ)*(graphPay p b D (rowLength I) + graphPay p b E (fun _ => 0)) +
        θ*(graphPay p b D (fun _ => 1) + graphPay p b E (fun _ => 1))) := by
  intro E θ b
  have hb : 0 ≤ b := merged_nonneg hc i
  have hL := (boost_pos p hc i).le
  have hθ := tilt_mem hc i
  have hmon := merge_mono hp hc i
  have htot (j : Fin d) : projMass D j + projMass E j ≤ seats D + seats E :=
    add_le_add (proj_seats D j) (proj_seats E j)
  have hmix := merge_balance (qMean_pos p hc i)
    (fun j => mul_nonneg hL (qMean_pos p hb j)) hθ (merge_mean hp hc i)
    hmon.1 hmon.2 ((volume_seats hd hs).trans (le_add_of_nonneg_right (seats_nonneg E)))
    (le_refl _) (transfer_le hp D I) htot
  refine hmix.trans ?_
  have h := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (projection_pair hp hb D I) (sub_nonneg.mpr hθ.2))
    (mul_le_mul_of_nonneg_left (pure_pair hp hb D E) hθ.1)) hL
  refine le_trans (le_of_eq ?_) h
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

/-- Return to the physical row by restoring the diagonal factor. Both
sets and their row heights are taken on the original signed-face grid. -/
theorem row {d m : ℕ} [NeZero d] [NeZero m] {p : ℝ} {a : Table (d+2)}
    (ha : Positive a) (hp : 1 < p)
    (k : Fin (d+2)) (i : Fin (d+1)) (A : Set (Cell (d+1) m)) :
    let θ := tilt (core a k i) (crossIndex k i)
    let c := baseCoeff a k i
    let D := foot A i
    let I := tracks A i
    let E := badBase I
    paper (edgeMean a p (axis k i) (axis k i)) (marginal a p (axis k i) k)
      (fun j => marginal a p (axis k i) (side k i j)) p D I ≤
      fullScale a k i p * ((1-θ)*(graphPay p c D (rowLength I) + graphPay p c E (fun _ => 0)) +
        θ*(graphPay p c D (fun _ => 1) + graphPay p c E (fun _ => 1))) := by
  have hc : 0 ≤ core a k i := relative_nonneg ha _
  have hd (x) : x ∈ foot A i ↔ 0 < rowLength (tracks A i) x := Iff.rfl
  have ht : 0 ≤ selfScale a k i p := Real.rpow_nonneg (ha _ _).le _
  have h := relative_row hd (fun _ => strip_sub _) hp hc (crossIndex k i)
  dsimp only
  rw [fullScale, mul_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h ht)
  simp only [paper, cross_marginal ha hp, side_marginal ha hp,
    edgeMean_eq ha hp, mul_add, Finset.mul_sum, selfScale, core, mul_assoc]
  ring

end JointEntropy.Grid.Quart

