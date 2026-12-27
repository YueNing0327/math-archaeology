import JointEntropy.ThreeSide
import JointEntropy.ThreeFlat
import JointEntropy.ThreeBridge
import JointEntropy.ThreeNormal
import JointEntropy.ThreeMargin
import JointEntropy.ThreeFloor
import JointEntropy.ThreeAffine
import JointEntropy.ThreeCycles

/-! Signed rectangle bridge for n=3. The sign and normalization follow
from actual cell prices. A cut with holes in its projections first
splits along such a hole; a full rectangle need not be assumed. -/
open MeasureTheory Set Teichmuller
namespace JointEntropy.Grid.Three

variable {p : ℝ} {a : Table 3}

theorem rectangle_test (ha : Positive a) (hp : 1 < p) (hrect : RectTest 3 p)
    (hb : InBalance a p) (k : Fin 3) :
    Rectangles (fun y => (∑ i, rowMean a p i) - normalFee a p k y) (tangentFee a p k) := by
  intro m _ D hv
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hu := region_sub (frame D)
  have hf : volume (region (frame D)) ≠ ⊤ := measure_ne_top_of_subset hu (by rw [unit_volume]; simp)
  have hn := normalFee_continuous ha hp k
  have hv' : (m:ℝ)*volume.real (region (frame D)) = rectVol D := by
    rw [region_volume, ← seats_card, frame_vol]
    field_simp
  have hs (i : Fin 2) : sideCharge a p k i D ≤ rectPay (tangentFee a p k i) i D :=
    (side_flat ha hp k i hv).trans (rectPay_flat (tangentFee_continuous a hp.le k i) i
      (tangent_convex ha hp k i) hv)
  have h := (three_cycles ha hp hrect hb k hv).trans (add_le_add
    (normal_frame ha hp k hv) (Finset.sum_le_sum fun i _ => hs i))
  simp only [rectPay, Finset.sum_add_distrib] at h
  rw [margin_sum (g := fun y => (∑ i, rowMean a p i) - normalFee a p k y) (continuous_const.sub hn),
    integral_sub (integrableOn_const hf) ((unit_integrable hn).mono_set hu),
    setIntegral_const, smul_eq_mul, mul_sub, ← mul_assoc, hv']
  linarith only [h]

theorem face_test (ha : Positive a) (hp : 1 < p) (hrect : RectTest 3 p)
    (hb : InBalance a p) : FaceCuts a p (∑ i, rowMean a p i) := by
  intro k m _ A
  rw [net_iff (g := fun y => (∑ i, rowMean a p i) - normalFee a p k y) (continuous_const.sub (normalFee_continuous ha hp k))]
  exact signed_fill (rectangle_test ha hp hrect hb k) (margin_nonneg ha hp k)
    (fun U i => floor_net (tangentFee_continuous a hp.le k i) i (tangent_mono ha hp k i)
      (fun _ => weight_nonneg ha.nonneg _ _ _) U) A

end JointEntropy.Grid.Three

namespace Teichmuller

theorem sharp_three : SharpIn 3 := by
  refine (sharp_iff_endpoint (by decide)).mpr ?_
  have hp : 1 < R 3 := by linarith only [(rect_bounds (show 3 ≤ 3 by decide)).1]
  exact JointEntropy.Grid.boxWins_of_cuts (d := 2) hp
    (fun _ ha hb => JointEntropy.Grid.Three.face_test ha hp (rect_greatest le_rfl).1 hb)

theorem pStar_three : pStar 3 = R 3 := sharp_three.2.2.1

end Teichmuller
