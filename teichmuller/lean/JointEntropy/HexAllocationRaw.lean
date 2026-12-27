import JointEntropy.HexAllocation
import JointEntropy.SevenRows

/-! The six-dimensional column inequality with the two conditional row
laws. Both the reward and the extra credit are integrated on the genuine
column space. The all-bad case needs no conditional good probability. -/
open MeasureTheory Set Function
namespace JointEntropy.Hex

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {δ : Measure Y} [IsProbabilityMeasure δ]
    {v : Y → ℝ} {f : Y → X → ℝ} {b L P a m md mg J e : ℝ}

private theorem columns_integrated {u s : X → ℝ}
    (ha : Allocation b L P a m md mg J e)
    (hu : Integrable u μ) (hs : Integrable s μ)
    (hu01 : ∀ x, u x ∈ Icc (0:ℝ) 1) (hs01 : ∀ x, s x ∈ Icc (0:ℝ) 1) :
    b*((∫ x, diffCost (J/2) P (u x) (s x) ∂μ) + ∫ x, reward a m (u x) ∂μ) ≤
      L*entropy μ (fun x => (1-b)*s x + b*u x) + ∫ x, bonus b md mg (s x) (u x) ∂μ := by
  have hmix : Integrable (fun x => (1-b)*s x + b*u x) μ :=
    (hs.const_mul _).add (hu.const_mul _)
  have hmix01 (x : X) : (1-b)*s x + b*u x ∈ Icc (0:ℝ) 1 := by
    have h := sub_nonneg.mpr ha.hb.2
    refine ⟨add_nonneg (mul_nonneg h (hs01 x).1) (mul_nonneg ha.hb.1.le (hu01 x).1), ?_⟩
    linarith only [mul_le_mul_of_nonneg_left (hs01 x).2 h,
      mul_le_mul_of_nonneg_left (hu01 x).2 ha.hb.1.le]
  have hi := integrable_entropy hmix hmix01
  have hcost := diffCost_integrable (a := J/2) (d := P) hu hs hu01 hs01
  have hvar := gap_integrable hu hu hu01
  have hr : Integrable (fun x => reward a m (u x)) μ :=
    ((integrable_entropy hu hu01).const_mul a).add (hvar.const_mul m)
  have hx : Integrable (fun x => bonus b md mg (s x) (u x)) μ := by
    have hi' := ((gap_integrable hu hs hs01).const_mul ((1-b)*mg)).add
      (hvar.const_mul (b*md))
    refine (hi'.const_mul b).congr (.of_forall fun x => ?_)
    simp only [bonus, Pi.add_apply]
    ring
  unfold entropy
  rw [← integral_add hcost hr, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi.const_mul _) hx]
  exact integral_mono ((hcost.add hr).const_mul _) ((hi.const_mul _).add hx)
    fun x => column_joint ha (hs01 x) (hu01 x)

/-- The good-only width has coefficient b e, not b e/(1-b).
The underlying comparison prices its conditional expectation at e(1-b). -/
theorem allocation_raw
    (he : δ.real {y | 0 < v y} = b)
    (hf : Measurable (uncurry f)) (hf01 : ∀ y x, f y x = 0 ∨ f y x = 1)
    (hm : Measurable v) (hv : Integrable v δ) (hv0 : ∀ y, 0 ≤ v y)
    (hgeo : ∀ y z, v y - v z ≤
      ∫ x, (f y x * (1-f z x)/2 + ρ * f z x * (1-f y x)) ∂μ)
    (ha : Allocation b L P a m md mg J e) :
    J*(∫ y, v y ∂δ) + b*e*(∫ y in {y | 0 < v y}ᶜ, ∫ x, f y x ∂μ ∂δ) -
      e*(1-b)*(∫ y in {y | 0 < v y}, ((∫ x, f y x ∂μ) - 2*v y) ∂δ) +
      b*(∫ x, reward a m (occ (badLaw δ v) f x) ∂μ) ≤
      L*entropy μ (occ δ f) +
        ∫ x, bonus b md mg (occ (goodLaw δ v) f x) (occ (badLaw δ v) f x) ∂μ := by
  obtain ⟨hbad, hi, hvmean, _⟩ := bad_data hm hv hv0 ha.hb.1 he
  have hmem := fun y x => binary_mem (hf01 y x)
  have hcol (x : X) : Integrable (fun y => f y x) δ :=
    binary_integrable (hf.comp measurable_prodMk_right) (fun y => hf01 y x)
  have hi' (ν : Measure Y) [IsProbabilityMeasure ν] : Integrable (uncurry f) (ν.prod μ) :=
    binary_integrable hf (fun q => hf01 q.1 q.2)
  have hbad_int (w : Y → ℝ) :
      (∫ y in {y | 0 < v y}, w y ∂δ) = b * ∫ y, w y ∂badLaw δ v := by
    rw [← he, badLaw, undo_law]
  have hgood_int (w : Y → ℝ) :
      (∫ y in {y | 0 < v y}ᶜ, w y ∂δ) = (1-b) * ∫ y, w y ∂goodLaw δ v := by
    have hs : MeasurableSet {y | 0 < v y} := measurableSet_lt measurable_const hm
    rw [← he, ← probReal_compl_eq_one_sub hs, goodLaw, undo_law]
  rw [funext (mixture hm hcol he), hvmean, hgood_int, hbad_int]
  have hu := occ_integrable (hi' (badLaw δ v))
  have hu01 := occ_mem_all (ν := badLaw δ v) hmem
  rcases ha.hb.2.eq_or_lt with h|h
  · subst h
    have hs : MeasurableSet {y | 0 < v y} := measurableSet_lt measurable_const hm
    have hnull : δ {y | 0 < v y}ᶜ = 0 := by
      apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
      rw [probReal_compl_eq_one_sub hs, he, sub_self]
    have hz : goodLaw δ v = 0 := by rw [goodLaw, Measure.restrict_eq_zero.mpr hnull, smul_zero]
    have hP : P = 0 := le_antisymm (by simpa using ha.hP.2) ha.hP.1
    have hJ : J = 0 := le_antisymm (by simpa using ha.hJ.2) ha.hJ.1
    have hs' : Integrable (occ (goodLaw δ v) f) μ := by
      rw [hz, show occ (0 : Measure Y) f = (fun _ => 0) by ext; simp [occ]]
      exact integrable_const _
    have hs01 (x : X) : occ (goodLaw δ v) f x ∈ Icc (0:ℝ) 1 := by
      simp [hz, occ]
    simpa [hP, hJ, diffCost] using columns_integrated ha hu hs' hu01 hs01
  obtain ⟨hgood,hz⟩ := good_data hm hv0 h he
  have htest : ∀ᵐ y ∂badLaw δ v, ∀ᵐ z ∂goodLaw δ v, v y ≤
      ∫ x, diffCost (1/2) ρ (f y x) (f z x) ∂μ := by
    filter_upwards with y
    filter_upwards [hz] with z hzero
    have hc (u w : ℝ) : u * (1-w)/2 + ρ*w*(1-u) = diffCost (1/2) ρ u w := by
      unfold diffCost
      ring
    simpa only [hzero, sub_zero, hc] using hgeo y z
  have hg := hi' (goodLaw δ v)
  have ho := seven_overlap (hi' (badLaw δ v)) hg hmem hmem hi htest ha.hJ.1
    (mul_nonneg ha.he (sub_nonneg.mpr ha.hb.2)) ha.fee
  have hc := columns_integrated ha hu (occ_integrable hg) hu01 (occ_mem_all hmem)
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left ho ha.hb.1.le]) hc

end JointEntropy.Hex
