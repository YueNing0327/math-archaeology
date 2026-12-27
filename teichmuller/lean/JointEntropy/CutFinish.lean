import JointEntropy.CutSigned
import JointEntropy.CutCoarea
import JointEntropy.CutVariation
import JointEntropy.CutSettlement

/-! From unmirrored positive grid cuts to the full signed face, and then
to all admissible regions. No grid approximation of a BV competitor is
part of the assumptions. -/
open MeasureTheory Filter Set Teichmuller
open scoped Topology
namespace JointEntropy.Grid

variable {d : ℕ} {p C : ℝ} {a : Table (d+1)}

theorem Cuts.smooth {g : Pt d → ℝ} {w : Fin d → Pt d → ℝ}
    (h : Cuts g w) (hg : Continuous g)
    (hw : ∀ i, Continuous (w i)) (hpos : ∀ i y, 0 ≤ w i y) :
    SmoothCut g w := by
  intro u hu hn
  have hc : Tendsto (fun ε : ℝ => ∑ i, (smoothVar (w i) i u + ε))
      (𝓝[>] 0) (𝓝 (∑ i, smoothVar (w i) i u)) := by
    simpa only [ContinuousWithinAt, add_zero] using
      ((show Continuous (fun ε : ℝ => ∑ i, (smoothVar (w i) i u + ε)) by fun_prop).continuousAt
        (x := 0)).continuousWithinAt (s := Ioi 0)
  apply ge_of_tendsto hc
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' := mem_Ioi.mp hε
  apply le_of_tendsto (cellPay_tendsto hg hu.continuous)
  have hsteps := eventually_all.mpr fun i => variation_bound hu hn (hw i) (hpos i) i hε'
  filter_upwards [eventually_gt_atTop (0:ℕ), hsteps] with m hm hs
  have : NeZero m := ⟨hm.ne'⟩
  exact (h.coarea hg (fun x : Cell d m => u (topPoint x)) (fun _ => hn _)).trans
    (Finset.sum_le_sum (fun i _ => hs i))

theorem FaceCuts.smooth (ha : Positive a) (hp : 1 < p) (h : FaceCuts a p C) :
    FaceSmooth a p C := fun k =>
  (h k).smooth (continuous_const.sub (normalFee_continuous ha hp k))
    (tangentFee_continuous a hp.le k) (fun _ _ => weight_nonneg ha.nonneg _ _ _)

/-- The sufficient grid test applies to arbitrary strictly positive
coefficient tables before scaling, and to all finite perimeter sets. -/
theorem boxWins_of_cuts (hp : 1 < p)
    (h : ∀ a : Table (d+1), Positive a → InBalance a p →
      FaceCuts a p (∑ i, rowMean a p i)) : BoxWins (d+1) p :=
  boxWins_of_balanced_unit hp.le fun a ha hb =>
    FaceSmooth.unit ha hp.le (FaceCuts.smooth ha hp (h a ha hb))

theorem wins_of_tangential (hd : 10 ≤ d) (hp : p ∈ Ioc 1 (Teichmuller.R (d+1)))
    (ht : ∀ a : Table (d+1), Positive a → InBalance a p →
      TangentialCuts a p 1.377 (midB (((d+1:ℕ):ℝ)-2))) :
    BoxWins (d+1) p :=
  boxWins_of_cuts hp.1 (fun a ha hb => mid_face_cuts hd hp ha hb (ht a ha hb))

/-- At the actual endpoint the remaining row test alone suffices for
equality of the two maxima. No monotonicity assumption is made here. -/
theorem equality_of_tangential (hd : 10 ≤ d)
    (ht : ∀ a : Table (d+1), Positive a → InBalance a (Teichmuller.R (d+1)) →
      TangentialCuts a (Teichmuller.R (d+1)) 1.377 (midB (((d+1:ℕ):ℝ)-2))) :
    pStar (d+1) = Teichmuller.R (d+1) := by
  have hn : 3 ≤ d+1 := by omega
  have hp : 1 < Teichmuller.R (d+1) := by linarith only [(rect_bounds hn).1]
  exact le_antisymm (pStar_bounds hn).2.1
    ((geometric_greatest hn).2 ⟨hp.le, wins_of_tangential hd ⟨hp,le_rfl⟩ ht⟩)

end JointEntropy.Grid

