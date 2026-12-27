import JointEntropy.MinAxisDefs

/-! The credit for a sector is the same whether collected by the larger
coordinate or deposited on the smaller one. Cell indices may coincide;
only a singleton in each real slice is discarded. -/

open MeasureTheory Set Function
namespace JointEntropy.Grid.MinAxis
open Ramp
variable {m : ℕ}

private noncomputable def transfer (x y : ℝ) := if y < x then x-0.71*y else 0

private theorem transfer_int (i j : Fin m) :
    Integrable (uncurry transfer)
      ((volume.restrict (segment i)).prod (volume.restrict (segment j))) := by
  let L (p : ℝ × ℝ) := p.1-0.71*p.2
  have hc : Continuous L := by unfold L; fun_prop
  have hi : IntegrableOn L (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) (volume.prod volume) :=
    hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hsub (k : Fin m) : segment k ⊆ Icc (0:ℝ) 1 :=
    (segment_sub k).trans Ioo_subset_Icc_self
  have heq : uncurry transfer = {p : ℝ × ℝ | p.2 < p.1}.indicator L := by
    ext p
    simp only [uncurry, transfer, indicator_apply, mem_ofPred, L]
  rw [Measure.prod_restrict, heq]
  exact ((hi.mono_set (prod_mono (hsub i) (hsub j))).indicator
    (measurableSet_lt measurable_snd measurable_fst)).integrable

private theorem deposit_eq (y : ℝ) (i : Fin m) :
    (∫ x in segment i, transfer x y) = deposit y i := by
  unfold deposit
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [show ∀ᵐ x : ℝ, x ≠ y by simp [ae_iff]] with x hxy
  rcases lt_or_gt_of_ne hxy with h | h
  · rw [transfer, ite_eq_right h.not_gt, ite_eq_right h.not_ge]
  · rw [transfer, ite_eq_left h, ite_eq_left h.le]

theorem draw_int (i j : Fin m) :
    IntegrableOn (fun x => draw x j) (segment i) :=
  (transfer_int i j).integral_prod_left

theorem deposit_int (i j : Fin m) :
    IntegrableOn (fun x => deposit x j) (segment i) :=
  (transfer_int j i).integral_prod_right.congr
    (Filter.Eventually.of_forall fun x => deposit_eq x j)

theorem refund (i j : Fin m) :
    (∫ x in segment i, draw x j) = ∫ y in segment j, deposit y i :=
  (integral_integral_swap (transfer_int i j)).trans
    (integral_congr_ae (Filter.Eventually.of_forall fun y => deposit_eq y i))

end JointEntropy.Grid.MinAxis
