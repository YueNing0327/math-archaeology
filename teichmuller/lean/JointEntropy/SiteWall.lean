import JointEntropy.SiteRestore
import JointEntropy.SiteWidth
import JointEntropy.SiteMix
import JointEntropy.SiteBilling

/-! On the fixed side the original void cost is retained, while the
coefficient of the angular loss is compared *after* multiplication by
the complement of the tilt. -/
open MeasureTheory Set
namespace JointEntropy.Grid.Site
open Ramp
variable {m d : ℕ} [NeZero m] {p t : ℝ} {c : Pt (d+1)}

noncomputable def sliceBill (p : ℝ) (c : Pt (d+1)) (k : Fin (d+1))
    (D : Set (Cell d m)) (f : Fibres d m) (t : ℝ) :=
  ∑ j, (qMean p c (k.succAbove j)*proj D j t - qHat p c (k.succAbove j)*lossCost p f j t)

theorem side (hp : 1 < p) (hc : 0 ≤ c) (ih : Virtual d m p)
    (k : Fin (d+1)) {D : Set (Cell d m)} {f : Fibres d m} (hf : stands D f)
    (ht : t ∈ Ioc (0:ℝ) 1) :
    gMean p c * widthSum f t + 2*qMean p c k*(t*totalArea D t) +
      sliceBill p c k D f t ≤ realWall p c k D f t := by
  have hθ := tilt_mem hc k
  have hb := merged_nonneg hc k
  have hmono := merge_mono hp hc k
  have hbal := rebate_balance (C := fun j => proj D j t - lossCost p f j t)
    hθ (merge_mean hp hc k) hmono.1 hmono.2 (merge_rebate hp hc k) (width_le hf ht.1.le)
    (fun j => sub_le_self _ (cost_nonneg hp f j ht.1.le)) (fun j => proj_le D j ht.1.le)
  simp only [sub_sub_cancel] at hbal
  have h₁ := ih (merged c k) hb D f hf t ⟨ht.1.le,ht.2⟩
  have h₂ := flat_t hp hb D ht
  have hmix := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hθ.2))
    (mul_le_mul_of_nonneg_left h₂ hθ.1)) (boost_pos p hc k).le
  refine hbal.trans ((le_trans (le_of_eq ?_) hmix).trans (mix_wall hp hc k D f ht.1))
  simp only [bill,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

theorem side_sum (hp : 1 < p) (hc : 0 ≤ c) (ih : Virtual d m p)
    {D : Set (Cell (d+1) m)} {f : Fibres (d+1) m} (hf : stands D f) (i : Fin m)
    (ht : t ∈ Ioc (0:ℝ) 1) :
    gMean p c * (∑ k, widthSum (border f k i) t) +
      (∑ k, faceValue 0 (qMean p c) k (piece D k i) t) -
      (∑ k, ∑ j, qHat p c (k.succAbove j)*lossCost p (border f k i) j t) ≤
      ∑ k, realWall p c k (piece D k i) (border f k i) t := by
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have he : stands (piece D k i) (border f k i) := fun _ h => hf _ h
  have h := side hp hc ih k he ht
  simp only [sliceBill,Finset.sum_sub_distrib] at h
  unfold faceValue value
  linarith only [h]

end JointEntropy.Grid.Site
