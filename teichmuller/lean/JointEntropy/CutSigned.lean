import JointEntropy.CutSign
import JointEntropy.CutWall
import JointEntropy.CutPull
import JointEntropy.UnitFaces

/-! Signed-face assembly. The two outer walls are each counted once,
for functions without reflection symmetry. -/
noncomputable section
open MeasureTheory Set Teichmuller
open scoped ENNReal
namespace JointEntropy.Grid
variable {d : ℕ} {a : Table (d+1)} {p C : ℝ} {u : Pt (d+1) → ℝ}

private theorem integrable_face {f : Pt (d+1) → ℝ} (k : Fin (d+1)) (hf : Continuous f) :
    Integrable f (boxFace (-1) 1 k 1) :=
  boxFace_continuous_integrable hf k (by change (1:ℝ) ∈ Icc (-1) 1; norm_num)

private theorem tangential_eq (a : Table (d+1)) (p : ℝ) (u : Pt (d+1) → ℝ)
    (k : Fin (d+1)) (i : Fin d) :
    faceTerm a p 1 u k 1 (k.succAbove i) = fun x =>
      variationTerm a p u (k.succAbove i) x + boundaryPair a p u (k.succAbove i) x 1 / 2 := by
  ext x
  simp [faceTerm, k.succAbove_ne i, faceSize]

theorem term_finite (ha : Positive a) (hp : 1 ≤ p)
    (hu : ContDiff ℝ 1 u) (k i : Fin (d+1)) :
    Integrable (faceTerm a p 1 u k 1 i) (boxFace (-1) 1 k 1) := by
  refine Fin.succAboveCases k ?_ (fun j => ?_) i
  · rw [show faceTerm a p 1 u k 1 k = fun x => radial a p k x * u x by ext; simp [faceTerm]]
    exact radial_mul_integrable (integrable_face k hu.continuous) ha hp k
  · rw [tangential_eq]
    exact integrable_face k ((variation_continuous hp hu _).add
      (wall_continuous hp hu.continuous _))

theorem term_nonneg (ha : Positive a) (hp : 1 ≤ p) (hu : ∀ x, 0 ≤ u x)
    (k i : Fin (d+1)) (x : Pt (d+1)) : 0 ≤ faceTerm a p 1 u k 1 i x := by
  unfold faceTerm
  split
  · exact mul_nonneg (radial_nonneg ha hp i x) (hu x)
  · simp only [faceSize, abs_one, Pi.one_apply, div_one, Pi.smul_apply, smul_eq_mul, mul_one]
    exact add_nonneg (variation_nonneg ha p u i x) (div_nonneg (add_nonneg
      (mul_nonneg (weight_nonneg ha.nonneg _ _ _) (hu _))
      (mul_nonneg (weight_nonneg ha.nonneg _ _ _) (hu _))) (by norm_num))

theorem signed_variation (a : Table (d+1)) (hp : 1 ≤ p)
    (hu : ContDiff ℝ 1 u) (k : Fin (d+1)) (i : Fin d) :
    (∫ x, faceTerm a p 1 u k 1 (k.succAbove i) x ∂boxFace (-1) 1 k 1) =
      ∑ e : Sign d, smoothVar (tangentFee a p k i) i (fun y => u (liftPt k e y)) := by
  have hv := integrable_face k (variation_continuous (a := a) hp hu (k.succAbove i))
  have hw := integrable_face k (wall_continuous (a := a) hp hu.continuous (k.succAbove i))
  rw [tangential_eq, integral_add hv hw, sign_sum k hv, sign_sum k hw,
    wall_sum hp hu.continuous k i]
  simp_rw [variation_lift a p hu k i, smoothVar, Finset.sum_add_distrib]

theorem signed_bound (ha : Positive a) (hp : 1 ≤ p)
    (hc : FaceSmooth a p C) (hu : ContDiff ℝ 1 u) (hn : ∀ x, 0 ≤ u x)
    (k : Fin (d+1)) :
    (∫ x, C*u x ∂boxFace (-1) 1 k 1) ≤
      ∑ i, ∫ x, faceTerm a p 1 u k 1 i x ∂boxFace (-1) 1 k 1 := by
  have hi := integrable_face k hu.continuous
  have hr := radial_mul_integrable hi ha hp k
  rw [Fin.sum_univ_succAbove _ k, show faceTerm a p 1 u k 1 k = fun x =>
    radial a p k x * u x by ext; simp [faceTerm], ← sub_le_iff_le_add',
    ← integral_sub (hi.const_mul C) hr]
  have hh := sign_sum k ((hi.const_mul C).sub hr)
  erw [hh]
  simp_rw [signed_variation a hp hu k]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun e _ => ?_
  refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun y => ?_)))
    (hc k _ (lift_contDiff hu k e) (fun _ => hn _))
  change C*u (liftPt k e y) - radial a p k (liftPt k e y)*u (liftPt k e y) = _
  rw [normal_lift, sub_mul]

theorem FaceSmooth.unit (ha : Positive a) (hp : 1 ≤ p) (hc : FaceSmooth a p C) :
    UnitFaces a p C := by
  intro u hu hn k
  rcases le_total C 0 with h|h
  · have hz (x : Pt (d+1)) : ENNReal.ofReal (C*u x) = 0 :=
      ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h (hn x))
    simp_rw [hz]
    simp
  have hi := integrable_face k hu.continuous
  have ht (i : Fin (d+1)) (_ : i ∈ Finset.univ) :
      0 ≤ ∫ x, faceTerm a p 1 u k 1 i x ∂boxFace (-1) 1 k 1 :=
    integral_nonneg (term_nonneg ha hp hn k i)
  have he := ENNReal.ofReal_le_ofReal (signed_bound ha hp hc hu hn k)
  rw [ofReal_integral_eq_lintegral_ofReal (hi.const_mul C)
    (.of_forall (fun x => mul_nonneg h (hn x))), ENNReal.ofReal_sum_of_nonneg ht] at he
  rw [lintegral_finsetSum _ (fun i _ => (faceTerm_measurable ha hp hu 1 k 1 i).ennreal_ofReal)]
  exact he.trans_eq (Finset.sum_congr rfl fun i _ =>
    ofReal_integral_eq_lintegral_ofReal (term_finite ha hp hu k i)
      (.of_forall (term_nonneg ha hp hn k i)))

end JointEntropy.Grid

