import JointEntropy.Joint
import JointEntropy.Restrict

/-! Geometric formulation on the entire real column axis. -/
noncomputable section
open MeasureTheory Set Function
namespace JointEntropy

variable {Y : Type*} [MeasurableSpace Y] {δ : Measure Y} [IsProbabilityMeasure δ]
    {I : Y → Set ℝ} {R b d p : ℝ}

/-- Normalized displacement: both lengths are measured on the *whole* axis. -/
def height (d : ℝ) (A : Set ℝ) :=
  (⨅ s : Ici (0:ℝ), Real.log 2 * volume.real (A \ Ioo 0 s.val) +
    d * volume.real (Ioo 0 s.val \ A)) / (2 * Real.log 2)

def rows (I : Y → Set ℝ) (y : Y) := rowIndicator (I y)

theorem rows_measurable (hI : MeasurableSet {z : Y × ℝ | z.2 ∈ I z.1}) :
    Measurable (uncurry (rows I)) := by
  classical
  have he : uncurry (rows I) = {z : Y × ℝ | z.2 ∈ I z.1}.indicator (fun _ => (1:ℝ)) := by
    ext z
    by_cases hz : z.2 ∈ I z.1 <;> simp [uncurry, rows, rowIndicator, hz]
  rw [he]
  exact measurable_const.indicator hI

omit [IsProbabilityMeasure δ] in
theorem row_section (hI : MeasurableSet {z : Y × ℝ | z.2 ∈ I z.1}) (x : ℝ) :
    occ δ (rows I) x = δ.real {y | x ∈ I y} := by
  classical
  have hm : MeasurableSet {y | x ∈ I y} := measurable_prodMk_right hI
  have he : (fun y => rows I y x) = {y | x ∈ I y}.indicator (fun _ => (1:ℝ)) := by
    ext y
    by_cases hy : x ∈ I y <;> simp [rows, rowIndicator, hy]
  rw [occ, he, integral_indicator hm]
  simp

theorem row_height (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : Y × ℝ | z.2 ∈ I z.1}) (hd : 0 ≤ d) (y : Y) :
    height d (I y) = prefixHeight (volume.restrict (Ioo 0 R)) (rate d) initialRow (rows I y) :=
  bounded_displacement_div (measurable_prodMk_left hI) hR (hs y) (Real.log_pos (by norm_num)) hd

/-- Original geometric joint lemma (1). The row law δ has mass 1.
There are no price certificates, regularity hypotheses on v, conditions on
good rows, or estimates of T₂ among its inputs. -/
theorem joint_bounded
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : Y × ℝ | z.2 ∈ I z.1})
    (hd : d ∈ Icc (1/6:ℝ) 0.173) (hp : p ∈ Ioc (1:ℝ) 6)
    (he : δ.real {y | 0 < height d (I y)} = b) (hb : b ∈ Icc (1/2:ℝ) 1) :
    let v := fun y => height d (I y)
    let V₂ := ∫ y in {y | 0 < v y}, v y ∂δ
    let T₂ := rawT2 b p δ v
    let ℋ := ∫ x : ℝ, H (δ.real {y | x ∈ I y})
    price b * V₂ + keep d b / 0.78 * T₂ ≤ ℋ ∧
      price b * V₂ + (1-d) / 0.78 * T₂ ≤ price b * V₂ + keep d b / 0.78 * T₂ := by
  intro v V₂ T₂ ℋ
  have hd0 : 0 ≤ d := by linarith only [hd.1]
  let ξ := (volume : Measure ℝ).restrict (Ioo 0 R)
  have : IsFiniteMeasure ξ := by
    constructor
    rw [show ξ = (volume : Measure ℝ).restrict (Ioo 0 R) by rfl, Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  have hdef : ∀ y, v y = prefixHeight ξ (rate d) initialRow (rows I y) :=
    row_height hR hs hI hd0
  have hv0 (y : Y) : 0 ≤ v y := by
    rw [hdef]
    exact prefixHeight_nonneg (rate_bounds hd).1 initialRow_mem (rowIndicator_mem _)
  have hV : V₂ = ∫ y, v y ∂δ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => le_antisymm (not_lt.mp hy) (hv0 y)
  have hH : ℋ = entropy ξ (occ δ (rows I)) := by
    have hsupp : ∀ y x, x ∉ Ioo 0 R → rows I y x = 0 :=
      fun y x hx => indicator_of_notMem (mt (@hs y x) hx) (fun _ => (1:ℝ))
    rw [← entropy_restrict (μ := volume) hsupp]
    exact integral_congr_ae (.of_forall fun x => congrArg H (row_section hI x).symm)
  rw [hV, hH]
  exact joint_initial hb hp hd (rows_measurable hI) (fun y => rowIndicator_binary (I y)) hdef he

end JointEntropy
