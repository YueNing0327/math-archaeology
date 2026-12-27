import JointEntropy.PentExteriorColumn

noncomputable section
open Set MeasureTheory Real
open scoped Classical
namespace JointEntropy.Grid.PentExterior
open MinAxis PentProjection Cross
variable {m : ℕ} {p x t s L Z : ℝ}

open Quart Teichmuller
open PentProjection (inner)
variable {I D : Set ℝ}
variable {I₀ J : Rows m} {B : Set (Fin m)}

theorem single_row (hx : 0 < x) {i : Fin m} (hi : i ∈ deck I₀) :
    0.36 * ((1/(m:ℝ))*gap (deck I₀) i + gap (deck I₀) i *
      ∑ y ∈ (I₀ i).toFinset, ∫ t in segment y, beamCell (deck I₀) i t) ≤
      x * (1/(m:ℝ)) * outsideAt false x I₀ i := by
  have hb : nz (deck I₀) := by simpa [nz,nlen] using nlen_pos (x := 1) zero_lt_one hi
  have hf := measure_ne_top_of_subset (strip_sub (I₀ i)) (measure_Ioo_lt_top (μ := volume)).ne
  have hp := cell_product hb i (strip_measurable _) hf
  have h : (∫ t in strip (I₀ i), beamCell (deck I₀) i t) =
      ∑ y ∈ (I₀ i).toFinset, ∫ t in segment y, beamCell (deck I₀) i t := by
    rw [show strip (I₀ i) = ⋃ y ∈ (I₀ i).toFinset, segment y by simp [strip]]
    exact integral_biUnion_finset _ (fun _ _ => segment_measurable _)
      (fun _ _ _ _ h => segment_disjoint h) (fun _ _ => cell_int hb _ (segment_measurable _) measure_Ioo_lt_top.ne)
  let d := gap (deck I₀) i
  let f (z : ℝ) := ∫ t in strip (I₀ i), rate (max (frac (deck I₀)) z) t
  have hf₀ : IntegrableOn f (segment i) := hp.integral_prod_left
  have h₁ : IntegrableOn (fun _ => (1:ℝ)) (segment i) := integrableOn_const measure_Ioo_lt_top.ne
  have h₂ : IntegrableOn (fun z => 1 + f z) (segment i) := h₁.add hf₀
  have hw := setIntegral_mono_on (h₂.const_mul (0.36*d))
    (integrableOn_const (C := x * outsideAt false x I₀ i) (s := segment i) measure_Ioo_lt_top.ne)
    (segment_measurable i) (fun z hz => row_payment hx hi hz)
  have he : (∫ z in segment i, f z) = ∫ t in strip (I₀ i), beamCell (deck I₀) i t := integral_integral_swap hp
  rw [integral_const_mul,integral_add h₁ hf₀,he,h,setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul,segment_length] at hw
  unfold d at hw
  linarith only [hw]

theorem transpose_sum (I₀ J : Rows m) (he : ∀ y z, y ∈ I₀ z ↔ z ∈ J y) (g : Fin m → Fin m → ℝ) :
    (∑ y, ∑ z ∈ (J y).toFinset, g z y) = ∑ z ∈ (deck I₀).toFinset, ∑ y ∈ (I₀ z).toFinset, g z y := by
  have h (S : Set (Fin m)) (f : Fin m → ℝ) : (∑ i ∈ S.toFinset, f i) = ∑ i, if i ∈ S then f i else 0 := by
    rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : z ∈ deck I₀
  · simp only [hz,ite_true,he]
  rw [ite_eq_right hz]
  refine Finset.sum_eq_zero fun y _ => ite_eq_right fun hy => hz ?_
  have a := nlen_pos (x := 1) zero_lt_one ((he y z).mpr hy)
  simpa [deck,nlen] using a

theorem low_sum [NeZero m] (hb : nz B) :
    (∑ y : Fin m, ∫ t in segment y, lowFee B t) ≤ (1/(m:ℝ))*∑ i ∈ B.toFinset, gap B i := by
  have hu : strip (univ : Set (Fin m)) =ᵐ[volume] Ioo (0:ℝ) 1 := by
    have hfull : IsUpperSet (univ : Set (Fin m)) := fun _ _ _ _ => mem_univ _
    have hfrac : frac (univ : Set (Fin m)) = 1 := by simp [frac]
    simpa only [hfrac,sub_self] using strip_upper hfull
  have h := (low_data hb).2
  rw [← setIntegral_congr_set hu,show strip (univ : Set (Fin m)) = ⋃ i : Fin m, segment i by simp [strip],
    integral_iUnion_fintype segment_measurable (fun _ _ h => segment_disjoint h)
      (fun _ => (low_data hb).1.integrableOn)] at h
  exact h

end JointEntropy.Grid.PentExterior
