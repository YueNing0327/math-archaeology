import JointEntropy.PentStationary
import JointEntropy.PentNormalPhysical
import JointEntropy.PentProjection
import JointEntropy.PentWallRows
import JointEntropy.PentTestRows
import JointEntropy.PentRange

/-! All prices below are for the original balanced table. Splitting an
entire row proportionally preserves its ratios and its wall capacity. -/
open Set Teichmuller JointEntropy.Five
namespace JointEntropy.Grid.PentFace
open Quart
variable {m : ℕ} [NeZero m] {p : ℝ} {a : Table 5}

theorem split_pay (ha : Positive a) (hp : 1 < p) (hu : p ≤ 9.5) (hr : RectTest 5 p)
    (hb : InBalance a p) (k : Fin 5) (A : Set (Cell 4 m)) (h : Internal a p k A) :
    0 ≤ residualBill (fiveFlow a p k) (N p A) (pi₁ A) (residual a p k A) := by
  let Q := table a p k
  let X := fun i => marginal a p k (axis k i)
  let Y := fun i => marginal a p (axis k i) k
  let W := residual a p k A
  have hq (i j) (hne : i ≠ j) : 0 < Q i j :=
    Mix.marginal_pos ha hp fun he => hne (Fin.succAbove_right_injective he)
  have hz (i) : Q i i = 0 := by simp [Q,table,marginal]
  have he (i) : Y i + (∑ j, Q i j) = X i + ∑ j, Q j i := by
    have hh := hb (axis k i)
    rw [Fin.sum_univ_succAbove _ k,Fin.sum_univ_succAbove _ k] at hh
    exact hh
  obtain ⟨u,hpos,hs⟩ := Mix.stationary hq
  obtain ⟨z,hzmax⟩ := Finite.exists_max u
  let r := fun i => u i / u z
  let t := fun i => 1 - r i
  have hposr (i) : 0 < r i := div_pos (hpos i) (hpos z)
  have ht (i) : 0 ≤ t i := sub_nonneg.mpr ((div_le_one (hpos z)).mpr (hzmax i))
  have htz : t z = 0 := by rw [show t z = 1-u z/u z from rfl,div_self (hpos z).ne',sub_self]
  have hbal (i) : (∑ j, r i * Q i j) = ∑ j, r j * Q j i := by
    simp_rw [r,div_mul_eq_mul_div,← Finset.sum_div,hs i]
  have rem (i) : Y i + (∑ j, t i * Q i j) = X i + ∑ j, t j * Q j i := by
    simp only [t,sub_mul,one_mul,Finset.sum_sub_distrib]
    linarith only [he i,hbal i]
  have a₀ := stationary_pay ha hp hu k A h (net_row ha hp k A) hposr hbal
  have a₁ := Pent.remainder hp hr hu A Q X Y W t z hq hz (fun _ => marginal_nonneg ha hp.le _ _)
    (fun _ => marginal_nonneg ha hp.le _ _) ht htz rem (net_row ha hp k A) (price_row ha hp k A)
  change 0 ≤ ∑ i, (X i * (-N p A i) + Y i * pi₁ A i + W i)
  simp only [t,W,sub_mul,one_mul,mul_neg,Finset.sum_add_distrib,Finset.sum_neg_distrib,
    Finset.sum_sub_distrib] at a₁ ⊢
  linarith only [a₀,a₁]

theorem internal_of_plane (ha : Positive a) (hp : p ∈ Ioc (1:ℝ) 9.411)
    (hreal : PentCredit.RealRows p) (hop : PentProjection.PlaneTest p true)
    (had : PentProjection.PlaneTest p false) (k : Fin 5) (A : Set (Cell 4 m)) : Internal a p k A := by
  intro r hr K hK e U hU hf
  exact ⟨_,PentWall.four_rows_ready ha hp hr k A e hU hf hK
    (PentProjection.projection hp hop had A e) (PentWall.tests hreal hp.2 m a k r e U)⟩

end JointEntropy.Grid.PentFace

namespace Teichmuller
open JointEntropy Grid PentFace

theorem five_of_plane (hreal : PentCredit.RealRows (R 5))
    (hop : PentProjection.PlaneTest (R 5) true) (had : PentProjection.PlaneTest (R 5) false) :
    BoxWins 5 (R 5) := by
  have hp : 1 < R 5 := by linarith only [(rect_bounds (show 3 ≤ 5 by decide)).1]
  apply boxWins_of_cuts (d := 4) hp
  intro a ha hb k m hm A
  exact settle ha hp hb k A (split_pay ha hp (by linarith only [five_upper])
    (rect_greatest (by decide : 3 ≤ 5)).1 hb k A
    (internal_of_plane ha ⟨hp,five_upper.le⟩ hreal hop had k A))

theorem all_of_plane (hreal : PentCredit.RealRows (R 5))
    (hop : PentProjection.PlaneTest (R 5) true) (had : PentProjection.PlaneTest (R 5) false) :
    AllDimensions := all_iff_five.mpr (five_of_plane hreal hop had)

end Teichmuller
