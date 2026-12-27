import JointEntropy.SiteGrowth
import JointEntropy.SiteFace
import JointEntropy.SiteMoney

/-! Rank-chain (3), retaining displacement: no assumption of a lower
set and no assumption that the clipping coordinate is a mesh point. -/
open MeasureTheory Set
namespace JointEntropy.Grid.Site
open Ramp
variable {m d : ℕ} [NeZero m] {p : ℝ}

omit [NeZero m] in
theorem debit_cont {c : Pt d} (hp : 1<p) (hc : 0≤c) (E : Set (Cell d m)) :
    ContinuousOn (debit p c E) (Icc 0 1) :=
  ((base_cont hp hc).mul (area_cont E).continuousOn).add
    (continuousOn_finsetSum _ fun k _ => (unitRate_cont hp hc k).mul (proj_cont E k).continuousOn)

theorem next (hp : 1<p) (ih : claim d m p) : claim (d+1) m p := by
  intro c hc E u hu
  let F := fun s => debit p c E s + -money E (rootCost p c 1) s
  have hroot := rootCost_continuous hp c 1
  have hcont : ContinuousOn F (Icc 0 1) :=
    (debit_cont hp hc E).add (money_cont hroot E).continuousOn.neg
  have hdec : AntitoneOn F (Icc 0 1) := by
    refine jet_mono hcont (knots (fun _ : Cell (d+1) m => 0)) ?_
    intro t ht he
    obtain ⟨⟨i,hi⟩,_⟩ := away ht he
    have hmoney := jet_of_deriv (money_deriv hroot E hi).neg
    refine ((debit_jet hp hc E ht hi).add hmoney).mono ?_
    rw [← sub_eq_add_neg]
    exact sub_nonpos.mpr (Finset.sum_le_sum fun k _ =>
      new_face hp hc ih k (piece E k i) ⟨ht.1,ht.2.le⟩)
  have h := hdec (left_mem_Icc.mpr zero_le_one) hu hu.1
  dsimp only [F] at h
  rw [money_zero, show debit p c E 0 = 0 by simp [debit,area_zero,proj_zero],
    neg_zero,add_zero,← sub_eq_add_neg] at h
  exact sub_nonpos.mp h

theorem clipped (hp : 1<p) : claim d m p := by
  induction d with
  | zero => exact zero p m
  | succ d ih => exact next hp ih

omit [NeZero m] in
theorem coeffs_one (p : ℝ) (c : Pt d) : coeffs p c 1 = c := by
  funext j
  simp [coeffs]

theorem area_one (E : Set (Cell d m)) :
    (m:ℝ)^d * totalArea E 1 = seats E := by
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  simp only [totalArea,seats,weightSum_eq,Finset.mul_sum,mass,width_one,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,one_div,inv_pow,mul_inv_cancel₀ (pow_ne_zero d hm)]

noncomputable def position (E : Set (Cell d m)) (k : Fin d) := ∑ x, B (line E k x) 1

theorem flat {c : Pt d} (hp : 1<p) (hc : 0≤c) (E : Set (Cell d m)) :
    gMean p c * seats E + ∑ k, qMean p c k * position E k ≤
    graphPay p c E (fun _ => 1) := by
  have h := mul_le_mul_of_nonneg_left (clipped hp c hc E 1 (right_mem_Icc.mpr zero_le_one))
    (pow_nonneg (Nat.cast_nonneg m) d)
  have he (k) : unitRate p c k 1 = qMean p c k := by
    simpa only [one_mul,coeffs_one] using unitRate_eq hp c k zero_le_one
  have hb : money E (rootCost p c 1) 1 = pay p c E (fun _ => 1) 1 := by simp [money,pay]
  rw [hb,pay_one p c E (fun _ => le_rfl),debit,base,coeffs_one,mul_add,mul_left_comm,
    area_one,Finset.mul_sum] at h
  simp only [he,proj,mul_left_comm ((m:ℝ)^d) (qMean p c _),axes_one] at h
  exact h

end JointEntropy.Grid.Site
