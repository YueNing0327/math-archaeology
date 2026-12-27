import JointEntropy.SiteBase
import JointEntropy.SiteProj
import JointEntropy.SiteRates

/-! The merged coefficient differences pay for replacing B by u times the area. -/
open MeasureTheory Set
namespace JointEntropy.Grid.Site
open Ramp
variable {m d : ℕ} [NeZero m] {p t : ℝ} {c : Pt (d+1)}

theorem face_debit (hp : 1<p) (hc : 0≤c) (k : Fin (d+1))
    (E : Set (Cell d m)) (ht : 0<t) :
    faceBill p c k E t ≤ boost p (coeffs p c t) k * debit p (lower p c k t) E t := by
  let a := coeffs p c t
  let L := boost p a k
  let b := lower p c k t
  let F := fun j => unitRate p c (k.succAbove j) t - L*unitRate p b j t
  have ha := coeffs_nn p hc ht.le
  have he (j) : t * F j = qMean p a (k.succAbove j) - L * qMean p (merged a k) j := by
    rw [show merged a k = coeffs p b t from (lower_eq p c k t).symm, ← unitRate_eq hp b j ht.le]
    unfold F
    rw [mul_sub,unitRate_eq hp c _ ht.le,mul_left_comm t]
  have hd (j) : 0 ≤ F j := nonneg_of_mul_nonneg_right
    ((sub_nonneg.mpr ((merge_mono hp ha k).2 j)).trans_eq (he j).symm) ht
  have hf : L * base p b t - base p c t =
      2*t*unitRate p c k t + ∑ j, t*F j := by
    simp_rw [he]
    rw [mul_assoc 2,unitRate_eq hp c _ ht.le,base,base,show coeffs p b t = merged a k from lower_eq ..]
    exact merge_mean hp ha k
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (proj_le E j ht.le) (hd j))
  have eq : (∑ j, F j * (t * totalArea E t)) = (∑ j, t * F j) * totalArea E t := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [eq] at h
  have hl := congrArg (fun x => x * totalArea E t) hf
  simp only [F,sub_mul,mul_assoc L,Finset.sum_sub_distrib,← Finset.mul_sum] at h hl
  change _ ≤ L * debit p b E t
  unfold faceBill debit
  linarith only [h,hl]

theorem new_face (hp : 1<p) (hc : 0≤c) (ih : claim d m p)
    (k : Fin (d+1)) (E : Set (Cell d m)) (ht : t ∈ Ioc (0:ℝ) 1) :
    faceBill p c k E t ≤ money E (fun y => rootCost p c 1 (k.insertNth t y)) t := by
  simp_rw [lower_root p hc k ht.1.le]
  rw [money_mul]
  exact (face_debit hp hc k E ht.1).trans (mul_le_mul_of_nonneg_left
    (ih _ (lower_nonneg p hc k ht.1.le) E t ⟨ht.1.le,ht.2⟩)
    (boost_pos p (coeffs_nn p hc ht.1.le) k).le)

end JointEntropy.Grid.Site
