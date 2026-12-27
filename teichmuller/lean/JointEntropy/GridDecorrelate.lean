import JointEntropy.GridBackground
import JointEntropy.GridPair
import JointEntropy.GridUpperCharge

/-! Coordinate replacement without any decorrelation hypothesis. At
each step, resample one coordinate conditionally on the rest of the
unit cube. Opposite pairs on the same line pay for the replacement. -/
noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid
variable {d m : ℕ} {E : Set (Cell d m)} {f : Pt d → ℝ}

def mixedValue (E : Set (Cell d m)) (J : Finset (Fin d)) (f : Pt d → ℝ)
    (x : Cell d m) := ∫ u in unit d, f (mixedPt E J x u)

private theorem mixed_fiber (E : Set (Cell d m)) (hf : Continuous f)
    (k : Fin d) (x : Cell d m) (J : Finset (Fin d)) :
    (∑ i : Fin m, E.indicator (mixedValue E J f) (update x k i)) =
      ∫ u in unit d, ∑ i ∈ (line E k x).toFinset,
        ∫ t in Ioo (0:ℝ) 1, f (mixedPt E J (update x k i) (update u k t)) := by
  let A := (line E k x).toFinset
  have hi (i : Fin m) := hf.comp (mixed_continuous E J (update x k i))
  have he (i : Fin m) :
      E.indicator (mixedValue E J f) (update x k i) =
        if i ∈ A then mixedValue E J f (update x k i) else 0 := by
    simp only [indicator_apply, A, Set.mem_toFinset]
    rfl
  simp_rw [he]
  erw [Fintype.sum_ite_mem A (fun i => mixedValue E J f (update x k i)),
    integral_finsetSum _ (fun i _ => unit_integrable (resample_continuous (hi i) k))]
  exact Finset.sum_congr rfl fun i _ => resample (hi i) k

variable [NeZero m]

theorem mixed_step (hE : IsLowerSet E) (hf : Continuous f) (hdr : DR f)
    {J : Finset (Fin d)} {k : Fin d} (hk : k ∉ J) :
    weightSum (mixedValue E (insert k J) f) E ≤ weightSum (mixedValue E J f) E := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos m) : 0 < (m:ℝ))
  rw [weightSum, weightSum, ← sum_update k, ← sum_update k]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mixed_fiber E hf, mixed_fiber E hf]
  have hc (T : Finset (Fin d)) :
      IntegrableOn (fun u => ∑ i ∈ (line E k x).toFinset,
        ∫ t in Ioo (0:ℝ) 1, f (mixedPt E T (update x k i) (update u k t))) (unit d) :=
    integrable_finsetSum _ fun i _ => unit_integrable
      (resample_continuous (hf.comp (mixed_continuous E T (update x k i))) k)
  refine integral_mono_ae (hc _) (hc _) ?_
  filter_upwards [ae_restrict_mem (unit_measurable d)] with u hu
  simp_rw [(mixed_update E x u hk _ _).1, (mixed_update E x u hk _ _).2]
  exact pair_avg hf hdr k (lower_line hE k x) (background_mem E J x (unit_sub d hu) k)
    (background_anti hE J x (unit_sub d hu) k)

theorem decorrelate (hE : IsLowerSet E) (hf : Continuous f) (hdr : DR f) :
    weightSum (mixedValue E Finset.univ f) E ≤ weightSum (fun x => avg x f) E := by
  suffices h : ∀ J, weightSum (mixedValue E J f) E ≤ weightSum (fun x => avg x f) E from h _
  intro J
  induction J using Finset.induction_on with
  | empty =>
    have he : mixedValue E ∅ f = fun x => avg x f := by
      funext x
      have h : mixedPt E ∅ x = point x := by ext; simp [mixedPt]
      rw [mixedValue, h, avg]
    exact le_of_eq (congrArg (fun v => weightSum v E) he)
  | @insert k J hk ih => exact (mixed_step hE hf hdr hk).trans ih

end JointEntropy.Grid

