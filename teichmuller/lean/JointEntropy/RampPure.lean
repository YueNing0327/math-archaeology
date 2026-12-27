import JointEntropy.RampDefs
import JointEntropy.GridApprox
import JointEntropy.GridInvoiceLimit

/-! Pass the pure projection from equal grids to measurable subsets of
the open cube. The width is integrated on the *occupied* set; the second
copy of the width in the grid formula arises from the occupied density. -/

open MeasureTheory Set Filter
open scoped Topology
namespace JointEntropy.Grid.Ramp

variable {d m : ℕ} {p : ℝ} {c : Pt d} {S : Set (Pt d)}

theorem fiber_bound (hs : S ⊆ unit d) (k : Fin d) (x : Pt d) :
    ‖volume.real (fiber S k x)‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (invoice_fiber_sub hs k x) measure_Ioo_lt_top.ne).trans
    (by norm_num [Real.volume_real_Ioo])

theorem fiber_integrable (hS : MeasurableSet S) (hs : S ⊆ unit d) (k : Fin d) :
    IntegrableOn (fun x => volume.real (fiber S k x)) S :=
  ((unit_integrable (continuous_const (y := (1:ℝ)))).mono_set hs).integrable.mono'
    (invoice_length_measurable hS k).aestronglyMeasurable (.of_forall (fiber_bound hs k))

/-- The square of the discrete line width is exact, without an endpoint
correction. Only open boxes occur in the finite patch. -/
theorem fiber_region [NeZero m] (E : Set (Cell d m)) (k : Fin d) :
    (m:ℝ)^d * (∫ x in region E, volume.real (fiber (region E) k x)) = projMass E k := by
  let f (u : Pt d) := volume.real (fiber (region E) k u)
  have he (x : Cell d m) : avg x f = frac (line E k x) := by
    have h : EqOn f (fun _ => frac (line E k x)) (box x) := by
      intro y hy
      unfold f fiber
      rw [region_line E k hy, strip_volume]
    rw [avg_eq_box, setIntegral_congr_fun (box_measurable x) h, setIntegral_const,
      smul_eq_mul, box_volume, ← mul_assoc]
    have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    rw [mul_div_cancel₀ _ (pow_ne_zero _ hm), one_mul]
  have hi : IntegrableOn f (region E) := fiber_integrable (region_measurable E) (region_sub E) k
  change (m:ℝ)^d * (∫ x in region E, f x) = _
  rw [← region_avg_integrable E hi, weightSum]
  simp_rw [he]
  simpa only [projMass, sq] using sum_line_density E k frac

theorem pure_region [NeZero m] (hp : 1 < p) (hc : 0 ≤ c) (E : Set (Cell d m)) :
    gMean p c * volume.real (region E) +
      (∑ k, qMean p c k * ∫ x in region E, volume.real (fiber (region E) k x)) ≤
      ∫ x in region E, rootCost p c 1 x := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  apply le_of_mul_le_mul_left _ (pow_pos hm d)
  rw [mul_add, mul_left_comm, region_volume, mul_div_cancel₀ _ (pow_pos hm d).ne',
    Finset.mul_sum, ← region_avg E (rootCost_continuous hp c 1)]
  simp_rw [mul_left_comm ((m:ℝ)^d) (qMean p c _), fiber_region E]
  exact pure_projection hp hc E

variable {A : ℕ → Set (Pt d)}

/-- Simultaneous convergence of the domain indicator and its integrand. -/
private theorem cube_limit (hm : ∀ n, MeasurableSet (A n)) (ha : ∀ n, A n ⊆ unit d)
    (hS : MeasurableSet S) (hs : S ⊆ unit d)
    (hc : ∀ᵐ x : Pt d, ∀ᶠ n in atTop, x ∈ A n ↔ x ∈ S)
    {f : ℕ → Pt d → ℝ} {g w : Pt d → ℝ}
    (hf : ∀ n, Measurable (f n)) (hw : IntegrableOn w (unit d))
    (hb : ∀ n x, ‖f n x‖ ≤ ‖w x‖)
    (hl : ∀ᵐ x : Pt d, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x in A n, f n x) atTop (𝓝 (∫ x in S, g x)) := by
  have h := tendsto_integral_of_dominated_convergence
    (F := fun n => (A n).indicator (f n)) (f := S.indicator g)
    (fun x => ‖w x‖) (fun n => ((hf n).indicator (hm n)).aestronglyMeasurable)
    hw.integrable.norm (by
      intro n
      filter_upwards with x
      by_cases hx : x ∈ A n
      · rw [indicator_of_mem hx]; exact hb n x
      · rw [indicator_of_notMem hx, norm_zero]; exact norm_nonneg _) (by
      filter_upwards [ae_restrict_of_ae hc, ae_restrict_of_ae hl] with x hx hx'
      by_cases hy : x ∈ S
      · rw [indicator_of_mem hy]
        refine hx'.congr' ?_
        filter_upwards [hx] with n hn
        exact (indicator_of_mem (hn.mpr hy) _).symm
      · rw [indicator_of_notMem hy]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hx] with n hn
        exact (indicator_of_notMem (mt hn.mp hy) _).symm)
  simp_rw [setIntegral_indicator (hm _), setIntegral_indicator hS,
    fun n => inter_eq_self_of_subset_right (ha n), inter_eq_self_of_subset_right hs] at h
  exact h

theorem fiber_limit (hm : ∀ n, MeasurableSet (A n)) (ha : ∀ n, A n ⊆ unit d)
    (hS : MeasurableSet S) (hs : S ⊆ unit d)
    (hc : ∀ᵐ x : Pt d, ∀ᶠ n in atTop, x ∈ A n ↔ x ∈ S) (k : Fin d) :
    Tendsto (fun n => ∫ x in A n, volume.real (fiber (A n) k x)) atTop
      (𝓝 (∫ x in S, volume.real (fiber S k x))) := by
  refine cube_limit hm ha hS hs hc (fun n => invoice_length_measurable (hm n) k)
    (unit_integrable (continuous_const (y := (1:ℝ)))) ?_ ?_
  · exact fun n x => by simpa using fiber_bound (ha n) k x
  filter_upwards [ae_update hc k] with x hx
  exact Comp.section_length_limit measurableSet_Ioo measure_Ioo_lt_top.ne
    (fun n => invoice_fiber_measurable (hm n) k x) (fun n => invoice_fiber_sub (ha n) k x)
    (invoice_fiber_measurable hS k x) hx

/-- Arbitrary measurable patch of the physical cube, with no regularity
or monotonicity assumption on its boundary. -/
theorem pure_measurable (hp : 1 < p) (hc : 0 ≤ c) (hS : MeasurableSet S)
    (hs : S ⊆ unit d) :
    gMean p c * volume.real S + (∑ k, qMean p c k * ∫ x in S, volume.real (fiber S k x)) ≤
      ∫ x in S, rootCost p c 1 x := by
  obtain ⟨m,E,hm,hconv⟩ := grid_approx hS hs
  have hme (n : ℕ) := region_measurable (E n)
  have hsub (n : ℕ) := region_sub (E n)
  have hfix {g : Pt d → ℝ} (hg : Continuous g) :
      Tendsto (fun n => ∫ x in region (E n), g x) atTop (𝓝 (∫ x in S, g x)) :=
    cube_limit hme hsub hS hs hconv (fun _ => hg.measurable) (unit_integrable hg)
      (fun _ _ => le_rfl) (.of_forall fun _ => tendsto_const_nhds)
  have hl := hfix (continuous_const (y := (1:ℝ)))
  simp only [setIntegral_const, smul_eq_mul, mul_one] at hl
  have hi := tendsto_finsetSum Finset.univ fun k _ =>
    (fiber_limit hme hsub hS hs hconv k).const_mul (qMean p c k)
  refine le_of_tendsto_of_tendsto ((hl.const_mul (gMean p c)).add hi)
    (hfix (rootCost_continuous hp c 1)) (.of_forall fun n => ?_)
  have : NeZero (m n) := ⟨hm n⟩
  exact pure_region hp hc (E n)

end JointEntropy.Grid.Ramp
