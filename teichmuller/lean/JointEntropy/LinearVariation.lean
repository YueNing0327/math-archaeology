import JointEntropy.Width
import JointEntropy.LinearProject
import JointEntropy.LinearDiagonal
import JointEntropy.LinearWeight
import JointEntropy.BoxFTC

/-! Weighted total variation controls each open superlevel projection.
We use two separate open intervals on the coordinate line, meeting at a
chosen point. The endpoints are taken beyond the actual compact support. -/
noncomputable section
open MeasureTheory Function Set
open scoped ENNReal
namespace Teichmuller
variable {n : ℕ}

private def linePoint (i : Fin (n+1)) (z : Point n) (r : ℝ) : Point (n+1) :=
  i.insertNth r z

private theorem line_continuous (i : Fin (n+1)) (z : Point n) :
    Continuous (linePoint i z) := continuous_iff_continuousAt.mpr fun t =>
  (hasDerivAt_insert i z t).continuousAt

private theorem line_compact {E : Type*} [Zero E] {f : Point (n+1) → E}
    (hc : HasCompactSupport f) (i : Fin (n+1)) (z : Point n) :
    HasCompactSupport (fun r => f (linePoint i z r)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((show IsCompact (tsupport f) from hc).image (continuous_apply i)) ?_
  intro r hr
  exact ⟨linePoint i z r, subset_tsupport f hr, Fin.insertNth_apply_same _ _ _⟩

private def lineSpeed (u : Point (n+1) → ℝ) (i : Fin (n+1)) (z : Point n) (r : ℝ) :=
  fderiv ℝ u (linePoint i z r) (Pi.single i 1)

private theorem speed_integrable {u : Point (n+1) → ℝ}
    (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (i : Fin (n+1)) (z : Point n) :
    Integrable (lineSpeed u i z) volume := by
  have hc' := line_compact (hc.fderiv ℝ) i z
  have hd' := ((hd.continuous_fderiv one_ne_zero).comp (line_continuous i z)).clm_apply
    (continuous_const (y := Pi.single i (1:ℝ)))
  exact hd'.integrable_of_hasCompactSupport (hc'.comp_left
    (g := fun v : Point (n+1) →L[ℝ] ℝ => v (Pi.single i 1)) (by simp))

private theorem line_twice {u : Point (n+1) → ℝ}
    (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (i : Fin (n+1)) (z : Point n) (r : ℝ) :
    2 * u (linePoint i z r) ≤ ∫ s, |lineSpeed u i z s| := by
  let f := fun s => u (linePoint i z s)
  obtain ⟨M, hM⟩ := (show IsCompact (tsupport f) from line_compact hc i z).exists_bound_of_continuousOn
    continuous_id'.continuousOn
  let A := max |r| M + 1
  have hMA : M < A := (le_max_right _ _).trans_lt (lt_add_one _)
  have hrA : |r| < A := (le_max_left _ _).trans_lt (lt_add_one _)
  have h0 : 0 < A := (abs_nonneg _).trans_lt hrA
  have hz (s : ℝ) (hs : A ≤ |s|) : u (linePoint i z s) = 0 := by
    by_contra h
    have hl := hM s (subset_tsupport f h)
    rw [Real.norm_eq_abs] at hl
    exact (not_le.mpr hMA) (hs.trans hl)
  have h1 : (∫ s in Ioo (-A) r, lineSpeed u i z s) = u (linePoint i z r) := by
    have hl : -A ≤ r := (abs_lt.mp hrA).1.le
    change (∫ s in Ioo (-A) r, fderiv ℝ u (i.insertNth s z) (Pi.single i 1)) = _
    rw [integral_insert_deriv hd i z hl]
    exact (show u (linePoint i z r) - u (linePoint i z (-A)) = _ by
      rw [hz (-A) (by simp [abs_of_pos h0]), sub_zero])
  have h2 : (∫ s in Ioo r A, lineSpeed u i z s) = -u (linePoint i z r) := by
    have hl : r ≤ A := (abs_lt.mp hrA).2.le
    change (∫ s in Ioo r A, fderiv ℝ u (i.insertNth s z) (Pi.single i 1)) = _
    rw [integral_insert_deriv hd i z hl]
    exact (show u (linePoint i z A) - u (linePoint i z r) = _ by
      rw [hz A (le_abs_self _), zero_sub])
  have hi := (speed_integrable hd hc i z).abs
  have hdisj : Disjoint (Ioo (-A) r) (Ioo r A) :=
    disjoint_left.mpr fun _ hx hx' => hx.2.not_ge hx'.1.le
  calc
    _ ≤ |∫ s in Ioo (-A) r, lineSpeed u i z s| +
        |∫ s in Ioo r A, lineSpeed u i z s| := by
      rw [h1, h2, abs_neg, two_mul]
      exact add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ _ := by
      refine (add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs).trans ?_
      rw [← setIntegral_union hdisj measurableSet_Ioo hi.integrableOn hi.integrableOn]
      exact setIntegral_le_integral hi (.of_forall fun _ => abs_nonneg _)

private theorem line_fiber (i j : Fin (n+1)) (hij : i ≠ j) (z : Point n) (r : ℝ) :
    linePoint i z r j = linePoint i z 0 j := by
  have hx : update (linePoint i z 0) i r = linePoint i z r :=
    Fin.update_insertNth (α := fun _ => ℝ) i 0 r z
  rw [← hx, update_of_ne hij.symm]

private theorem projected_fiber {u : Point (n+1) → ℝ} (hd : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (i j : Fin (n+1)) (hij : i ≠ j) (z : Point n)
    {t : ℝ} (ht : 0 < t) :
    let v := (∫ s, |lineSpeed u i z s|) / 2
    let m := 2 * |linePoint i z 0 j|
    (∫⁻ r : ℝ, projectedAt u i j t (linePoint i z r)) ≤
      (Ioo 0 v).indicator (fun _ => ENNReal.ofReal m) t := by
  classical
  intro v m
  let A := {r : ℝ | t < u (linePoint i z r)}
  have hA : MeasurableSet A :=
    (isOpen_lt continuous_const (hd.continuous.comp (line_continuous i z))).measurableSet
  by_cases hne : A.Nonempty
  · obtain ⟨r, hr⟩ := hne
    have hr' : t < u (linePoint i z r) := hr
    have hv : t < v := by unfold v; linarith only [hr', line_twice hd hc i z r]
    have fin : volume A ≠ ⊤ := by
      simpa only [A, linePoint, Fin.update_insertNth] using
        widthAt_finite hc i ht.le (linePoint i z r)
    have hw (s : ℝ) : widthAt u i t (linePoint i z s) = volume.real A := by
      simp only [widthAt, A, linePoint, Fin.update_insertNth]
    have hp : 0 < volume.real A := (hw r) ▸ widthAt_pos hd.continuous hc i ht hr'
    have he : (fun r => projectedAt u i j t (linePoint i z r)) =
        A.indicator (fun _ => ENNReal.ofReal (m / volume.real A)) := by
      funext s
      simp only [projectedAt, hw, line_fiber i j hij z s, m, indicator_apply, A, mem_ofPred_eq]
    rw [he, lintegral_indicator hA, indicator_of_mem (show t ∈ Ioo 0 v from ⟨ht,hv⟩)]
    exact (cancel_row_length fin hp (show 0 ≤ m by unfold m; positivity)).le
  · have hnone (r : ℝ) : ¬t < u (linePoint i z r) := fun h => hne ⟨r,h⟩
    simp only [projectedAt, ite_eq_right (hnone _), lintegral_zero]
    exact bot_le

private theorem projected_line {u : Point (n+1) → ℝ}
    (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (i j : Fin (n+1)) (hij : i ≠ j) (z : Point n) :
    (∫⁻ r, ∫⁻ t in Ioi (0:ℝ), projectedAt u i j t (linePoint i z r)) ≤
      ∫⁻ r, ENNReal.ofReal (|linePoint i z r j| * |lineSpeed u i z r|) := by
  let v := (∫ s, |lineSpeed u i z s|) / 2
  let m := 2 * |linePoint i z 0 j|
  have hmf : Measurable (uncurry (fun r t => projectedAt u i j t (linePoint i z r))) :=
    (projectedAt_joint hd.continuous i j).comp
      (measurable_snd.prodMk ((line_continuous i z).measurable.comp measurable_fst))
  have hv : 0 ≤ v := div_nonneg (integral_nonneg (fun _ => abs_nonneg _)) (by norm_num)
  rw [lintegral_lintegral_swap hmf.aemeasurable]
  calc
    _ ≤ ∫⁻ t in Ioi (0:ℝ), (Ioo 0 v).indicator (fun _ => ENNReal.ofReal m) t := by
      exact lintegral_mono_ae (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact projected_fiber hd hc i j hij z ht)
    _ = ENNReal.ofReal (m*v) := by
      rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const,
        Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left Ioo_subset_Ioi_self,
        Real.volume_Ioo, ENNReal.ofReal_mul (show 0 ≤ m by unfold m; positivity), sub_zero]
    _ = _ := by
      have hi := (speed_integrable hd hc i z).abs.const_mul |linePoint i z 0 j|
      simp_rw [line_fiber i j hij z]
      rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall (fun _ =>
        mul_nonneg (abs_nonneg _) (abs_nonneg _))), integral_const_mul]
      unfold v m
      ring_nf

/-- The deleted-coordinate projection cost on every real superlevel is
paid by variation in that coordinate. The two open half-lines about a
point of the fiber account for the factor two. -/
theorem linear_variation {u : Point n → ℝ} (hd : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (_hu : ∀ x, 0 ≤ u x)
    (i j : Fin n) (hij : i ≠ j) :
    (∫⁻ t in Ioi (0:ℝ), ∫⁻ x, projectedAt u i j t x) ≤
      ∫⁻ x, ENNReal.ofReal (|x j| * |fderiv ℝ u x (Pi.single i 1)|) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hm := projectedAt_joint hd.continuous i j
    have hi : Measurable (fun x => ∫⁻ t in Ioi (0:ℝ), projectedAt u i j t x) :=
      hm.lintegral_prod_left
    have hf : Measurable (fun x => ENNReal.ofReal
        (|x j| * |fderiv ℝ u x (Pi.single i 1)|)) :=
      ((continuous_apply j).abs.mul
        ((hd.continuous_fderiv one_ne_zero).clm_apply continuous_const).abs).measurable.ennreal_ofReal
    rw [lintegral_lintegral_swap hm.aemeasurable, (split_nonneg_axis i hi).2,
      (split_nonneg_axis i hf).2]
    exact lintegral_mono (projected_line hd hc i j hij)

/-- Equivalent formulation using the ordinary finite moment. -/
theorem linear_variation_real {u : Point n → ℝ} (hd : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (hu : ∀ x, 0 ≤ u x)
    (i j : Fin n) (hij : i ≠ j) :
    (∫⁻ t in Ioi (0:ℝ), ∫⁻ x, projectedAt u i j t x) ≤
      ENNReal.ofReal (∫ x, |x j| * |fderiv ℝ u x (Pi.single i 1)|) := by
  rw [ofReal_integral_eq_lintegral_ofReal (linear_moment_integrable hd hc i j)
    (.of_forall fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))]
  exact linear_variation hd hc hu i j hij

theorem linear_diagonal_real {u : Point n → ℝ} (hd : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (hu : ∀ x, 0 ≤ u x) (i : Fin n) :
    (∫ x, u x) ≤ ∫ x, |x i| * |fderiv ℝ u x (Pi.single i 1)| := by
  have h := linear_diagonal hd hc hu i
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hd.continuous.integrable_of_hasCompactSupport hc) (.of_forall hu),
    ← ofReal_integral_eq_lintegral_ofReal (linear_moment_integrable hd hc i i)
      (.of_forall fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))] at h
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ =>
    mul_nonneg (abs_nonneg _) (abs_nonneg _))).mp h

end Teichmuller

