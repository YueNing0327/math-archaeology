import JointEntropy.GridDecorrelate
import JointEntropy.GridShares
import JointEntropy.GridLoss
import JointEntropy.GridMean
import JointEntropy.GridExtrema
import JointEntropy.GridScore
import JointEntropy.GridFee

/-! From decreasing differences on lower sets to all grid patches. The
extremal adjacent-pair argument replaces PAVA: only one maximizing
indicator of minimal cardinality is needed, not a fractional rounding. -/
noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid
variable {d m : ℕ} {p : ℝ} {c : Pt d}

def surplus (p : ℝ) (c : Pt d) (x : Cell d m) : ℝ :=
  avg x (loss p c) - ∫ u in unit d, loss p c u

theorem surplus_mono (hp : 1 < p) (hc : 0 ≤ c) :
    Monotone (surplus (m := m) p c) := by
  intro x y hxy
  refine sub_le_sub ?_ le_rfl
  have hi (x : Cell d m) : IntegrableOn (fun u => loss p c (point x u)) (unit d) :=
    unit_integrable ((loss_continuous hp hc).comp (show Continuous (point x) by
      unfold point; fun_prop))
  refine integral_mono_ae (hi x) (hi y) ?_
  filter_upwards [ae_restrict_mem (unit_measurable d)] with u hu
  have h := unit_sub d hu
  apply loss_mono hp hc (point_mem x h) (point_mem y h)
  exact fun i => div_le_div_of_nonneg_right
    (add_le_add_left (Nat.cast_le.mpr (hxy i)) _) (Nat.cast_nonneg m)

variable [NeZero m]

theorem surplus_sum (hp : 1 < p) (hc : 0 ≤ c) :
    ∑ x : Cell d m, surplus p c x = 0 := by
  simp only [surplus, Finset.sum_sub_distrib, mean_sum m (loss_continuous hp hc),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp [Cell]

omit [NeZero m] in
private theorem mixed_bound (hp : 1 < p) (hc : 0 ≤ c) (E : Set (Cell d m)) (x : Cell d m) :
    (∫ u in unit d, loss p c u) - mixedValue E Finset.univ (loss p c) x ≤
      ∑ k, qHat p c k * ((1-1/p)*(1-(frac (line E k x))^p)) := by
  let l : Pt d := fun k => frac (line E k x)
  have hl : l ∈ Icc 0 1 := ⟨fun i => (frac_mem _).1, fun i => (frac_mem _).2⟩
  have hi (k : Fin d) (_ : k ∈ Finset.univ) :
      Integrable (fun u => share p c u k * (l k)^p) (volume.restrict (unit d)) :=
    (share_integrable hp hc k).integrable.mul_const _
  have hmix : (∫ u in unit d, ∑ k, share p c u k * (l k)^p) ≤
      mixedValue E Finset.univ (loss p c) x := by
    have hm := (loss_continuous hp hc).comp (mixed_continuous E Finset.univ x)
    refine integral_mono (integrable_finsetSum _ hi) (unit_integrable hm) (fun u => ?_)
    have he : mixedPt E Finset.univ x u = fun k => u k * l k := by
      ext k; simp [mixedPt, l]
    exact (loss_chord hp hc u hl).trans_eq (congrArg (loss p c) he.symm)
  rw [integral_finsetSum _ hi] at hmix
  rw [loss_avg hp hc]
  refine (sub_le_sub le_rfl hmix).trans ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => le_of_eq ?_
  rw [integral_mul_const, qHat, mul_div_cancel₀ _ (gamma_pos hp).ne']
  change _ = _ / gamma p * (gamma p * (1-(l k)^p))
  rw [← mul_assoc, div_mul_cancel₀ _ (gamma_pos hp).ne']
  ring

omit [NeZero m] in
theorem weightSum_eq (w : Cell d m → ℝ) (E : Set (Cell d m)) :
    weightSum w E = ∑ x ∈ E.toFinite.toFinset, w x := by
  have he (x : Cell d m) : E.indicator w x = if x ∈ E.toFinite.toFinset then w x else 0 := by
    simp [indicator_apply]
  simp_rw [weightSum, he]
  exact Fintype.sum_ite_mem _ _

theorem upper_score (hp : 1 < p) (hc : 0 ≤ c) {A : Set (Cell d m)}
    (hu : IsUpperSet A) :
    score (surplus p c) (qHat p c) (premium p) A ≤ 0 := by
  let E := Aᶜ
  have hzero : weightSum (surplus p c) A + weightSum (surplus p c) E = 0 := by
    rw [weightSum, weightSum, ← Finset.sum_add_distrib, ← surplus_sum (m := m) hp hc]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : x ∈ A <;> simp [h,E]
  have hl : IsLowerSet E := hu.compl
  have hdec := decorrelate hl (loss_continuous hp hc) (loss_dr hp hc)
  rw [weightSum_eq, weightSum_eq] at hdec
  rw [weightSum_eq _ E] at hzero
  have hcharge (k : Fin d) : charge (premium p) k A =
      ∑ x ∈ E.toFinite.toFinset, (1-1/p)*(1-(frac (line E k x))^p) :=
    (charge_upper hp hu k).trans (weightSum_eq (fun y => (1-1/p)*(1-(frac (line E k y))^p)) E)
  rw [score, sub_nonpos]
  simp_rw [hcharge, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine le_trans ?_ (Finset.sum_le_sum fun x _ => mixed_bound hp hc E x)
  rw [Finset.sum_sub_distrib]
  simp only [surplus, Finset.sum_sub_distrib] at hzero
  linarith only [hzero, hdec]

theorem normal_score (hp : 1 < p) (hc : 0 ≤ c) (A : Set (Cell d m)) :
    weightSum (surplus p c) A ≤ ∑ k, qHat p c k * charge (premium p) k A :=
  sub_nonpos.mp (upper_reduction
    (score_step (surplus_mono hp hc) (fun i => (qHat_bounds hp hc i).1) (premium_law hp m))
    (fun _ hu => upper_score hp hc hu) A)

end JointEntropy.Grid

