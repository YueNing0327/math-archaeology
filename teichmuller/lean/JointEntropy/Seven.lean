import JointEntropy.Column
import JointEntropy.Overlap

/-!
The distinct prices of seven-next.md §2. The two row laws are conditional
probabilities. Thus the *unconditioned* bad and good integrals carry factors
b and 1-b respectively. The estimate for the height kernel with C = .90
is supplied by second_bound_seven in the geometric application in SevenRows.lean.
-/

noncomputable section
open MeasureTheory Function

namespace JointEntropy

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure ν]
  {η : Measure Z} [IsProbabilityMeasure η]
  {ρ J P E : ℝ}

/-- The difference of the two directed gaps is exactly the difference in
row lengths. After this cancellation the remaining coefficient is nonnegative. -/
theorem seven_pair {f g : X → ℝ} {v : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hf01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hg01 : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1)
    (hgeo : v ≤ ∫ x, diffCost (1/2) ρ (f x) (g x) ∂μ)
    (hJ : 0 ≤ J) (hE : 0 ≤ E) (hcap : E * (1 + 2*ρ) ≤ P - ρ*J) :
    J*v - E*((∫ x, f x ∂μ) - 2*v) - (-E * (∫ x, g x ∂μ)) ≤
      ∫ x, diffCost (J/2) P (f x) (g x) ∂μ := by
  have hdiff : Integrable (fun x => f x - g x) μ := hf.sub hg
  have hi := diffCost_integrable (a := 1/2) (d := ρ) hf hg hf01 hg01
  have hi' := diffCost_integrable (a := J/2) (d := P) hf hg hf01 hg01
  calc
    _ = (J+2*E)*v - E*((∫ x, f x ∂μ) - (∫ x, g x ∂μ)) := by ring
    _ ≤ (J+2*E)*(∫ x, diffCost (1/2) ρ (f x) (g x) ∂μ) -
        E*((∫ x, f x ∂μ) - (∫ x, g x ∂μ)) :=
      sub_le_sub (mul_le_mul_of_nonneg_left hgeo (by positivity)) le_rfl
    _ = ∫ x, ((J+2*E)*diffCost (1/2) ρ (f x) (g x) - E*(f x - g x)) ∂μ := by
      rw [integral_sub (hi.const_mul _) (hdiff.const_mul _),
          integral_const_mul, integral_const_mul, integral_sub hf hg]
    _ ≤ _ := by
      refine integral_mono ((hi.const_mul _).sub (hdiff.const_mul _)) hi' ?_
      intro x
      have hs := mul_nonneg (sub_nonneg.mpr hcap)
        (mul_nonneg (hg01 x).1 (sub_nonneg.mpr (hf01 x).2))
      change (J+2*E)*diffCost (1/2) ρ (f x) (g x) - E*(f x - g x) ≤ _
      unfold diffCost
      linarith only [hs]

variable {f : Y → X → ℝ} {g : Z → X → ℝ} {v : Y → ℝ}

/-- Conditional averaging, retaining the good-only term before using any
entropy or any bound on the height kernel. -/
theorem seven_overlap [SigmaFinite μ]
    (hf : Integrable (uncurry f) (ν.prod μ)) (hg : Integrable (uncurry g) (η.prod μ))
    (hf01 : ∀ y x, f y x ∈ Set.Icc (0 : ℝ) 1)
    (hg01 : ∀ z x, g z x ∈ Set.Icc (0 : ℝ) 1)
    (hv : Integrable v ν)
    (hgeo : ∀ᵐ y ∂ν, ∀ᵐ z ∂η, v y ≤ ∫ x, diffCost (1/2) ρ (f y x) (g z x) ∂μ)
    (hJ : 0 ≤ J) (hE : 0 ≤ E) (hcap : E * (1 + 2*ρ) ≤ P - ρ*J) :
    J*(∫ y, v y ∂ν) - E*(∫ y, ((∫ x, f y x ∂μ) - 2*v y) ∂ν) -
        (-E * (∫ z, ∫ x, g z x ∂μ ∂η)) ≤
      ∫ x, diffCost (J/2) P (occ ν f x) (occ η g x) ∂μ := by
  have hl : Integrable (fun y => ∫ x, f y x ∂μ) ν := hf.integral_prod_left
  have hw : Integrable (fun z => ∫ x, g z x ∂μ) η := hg.integral_prod_left
  have hbad : Integrable (fun y => (∫ x, f y x ∂μ) - 2*v y) ν := hl.sub (hv.const_mul 2)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hv.const_mul J) (hbad.const_mul E)]
  refine overlap_pair hf hg hf01 hg01 ((hv.const_mul J).sub (hbad.const_mul E))
    (hw.const_mul (-E)) ?_
  filter_upwards [hf.prod_right_ae, hgeo] with y hy hrow
  filter_upwards [hg.prod_right_ae, hrow] with z hz hpair
  exact seven_pair (f := f y) (g := g z) hy hz (hf01 y) (hg01 z) hpair hJ hE hcap

private theorem seven_entropy_integrable [IsFiniteMeasure μ] {u : X → ℝ}
    (hu : Integrable u μ) (hu01 : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x => H (u x)) μ := by
  refine Integrable.of_bound (continuous_H.comp_aestronglyMeasurable hu.aestronglyMeasurable) 1 ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (H_nonneg (hu01 x))]
  exact (H_le (hu01 x).1).trans (sub_le_self _ (hu01 x).1)

variable {b L Lstar h₂ T₂ Hstar N : ℝ}

private theorem seven_integrate [IsFiniteMeasure μ] {u s : X → ℝ}
    (hu : Integrable u μ) (hs : Integrable s μ)
    (hu01 : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (hs01 : ∀ x, s x ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hL : 0 ≤ L) (hLstar : L ≤ Lstar)
    (hcol : ∀ x, b*((1-s x)*u x*J/2 + s x*(1-u x)*P + (0.90*h₂)*H (u x)) ≤
      L*H ((1-b)*s x + b*u x))
    (hstar : (∫ x, H ((1-b)*s x + b*u x) ∂μ) ≤ Hstar) :
    b*((∫ x, diffCost (J/2) P (u x) (s x) ∂μ) +
      (0.90*h₂)*(∫ x, H (u x) ∂μ)) ≤ Lstar * Hstar := by
  have hmix : Integrable (fun x => (1-b)*s x + b*u x) μ :=
    (hs.const_mul _).add (hu.const_mul _)
  have hmix01 (x : X) : (1-b)*s x + b*u x ∈ Set.Icc (0 : ℝ) 1 := by
    have h := sub_nonneg.mpr hb.2
    refine ⟨add_nonneg (mul_nonneg h (hs01 x).1) (mul_nonneg hb.1 (hu01 x).1), ?_⟩
    linarith only [mul_le_mul_of_nonneg_left (hs01 x).2 h,
      mul_le_mul_of_nonneg_left (hu01 x).2 hb.1]
  have hi := seven_entropy_integrable hmix hmix01
  have hiu := seven_entropy_integrable hu hu01
  have hic := diffCost_integrable (a := J/2) (d := P) hu hs hu01 hs01
  calc
    _ ≤ L*(∫ x, H ((1-b)*s x + b*u x) ∂μ) := by
      rw [← integral_const_mul (0.90*h₂), ← integral_add hic (hiu.const_mul _),
          ← integral_const_mul, ← integral_const_mul]
      refine integral_mono ((hic.add (hiu.const_mul _)).const_mul _) (hi.const_mul _) ?_
      intro x
      change b*(diffCost (J/2) P (u x) (s x) + (0.90*h₂)*H (u x)) ≤ _
      unfold diffCost
      linarith only [hcol x]
    _ ≤ _ := mul_le_mul hLstar hstar (integral_nonneg (fun x => H_nonneg (hmix01 x)))
      (hL.trans hLstar)

/-- The all-bad branch requires neither a conditional good-row law nor a
value for a ratio whose denominator would vanish. The right side of (3) is
zero by convention, since P, J and E all vanish in this case. -/
theorem seven_next_all_bad {u : X → ℝ}
    (hu01 : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) (hh : 0 ≤ h₂) (hL : 0.90*h₂ ≤ Lstar)
    (hT : T₂ ≤ 0.90*(∫ x, H (u x) ∂μ)) (hstar : (∫ x, H (u x) ∂μ) ≤ Hstar) :
    0 ≤ Lstar * Hstar - h₂*T₂ := by
  apply sub_nonneg.mpr
  calc
    _ ≤ h₂*(0.90*(∫ x, H (u x) ∂μ)) := mul_le_mul_of_nonneg_left hT hh
    _ = 0.90*h₂*(∫ x, H (u x) ∂μ) := by ring
    _ ≤ _ := mul_le_mul hL hstar (integral_nonneg (fun x => H_nonneg (hu01 x)))
      (le_trans (by positivity) hL)

/-- seven-next.md §2 (3), with b strictly between zero and one.
The probability laws ν and η are conditional on bad and good rows, respectively.
The two original masses b and 1-b are displayed explicitly in the conclusion.
Inputs external to the entropy allocation are the per-pair displacement
inequality, the corrected entropy comparison and the normalized height bound. -/
theorem seven_next [IsFiniteMeasure μ]
    (hf : Integrable (uncurry f) (ν.prod μ)) (hg : Integrable (uncurry g) (η.prod μ))
    (hf01 : ∀ y x, f y x ∈ Set.Icc (0 : ℝ) 1)
    (hg01 : ∀ z x, g z x ∈ Set.Icc (0 : ℝ) 1)
    (hv : Integrable v ν)
    (hgeo : ∀ᵐ y ∂ν, ∀ᵐ z ∂η, v y ≤ ∫ x, diffCost (1/2) ρ (f y x) (g z x) ∂μ)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hρ : 0 < ρ)
    (hL : 0 < L) (hLstar : L ≤ Lstar) (hh : 0 ≤ h₂)
    (hN : 0 < N) (hN' : N ≤ L - 0.90*h₂)
    (hP : P = min (L*(1-b)) N) (hJ : J = min (-2*L*Real.log b) (P/ρ))
    (hE : 0 ≤ E) (hE' : E ≤ (P-ρ*J)/(1+2*ρ))
    (hT : T₂ / b ≤ 0.90*(∫ x, H (occ ν f x) ∂μ))
    (hstar : (∫ x, H ((1-b)*occ η g x + b*occ ν f x) ∂μ) ≤ Hstar) :
    J * (b * ∫ y, v y ∂ν)
      + b*E/(1-b) * ((1-b) * ∫ z, ∫ x, g z x ∂μ ∂η)
      - E * (b * ∫ y, ((∫ x, f y x ∂μ) - 2*v y) ∂ν)
      ≤ Lstar * Hstar - h₂*T₂ := by
  have hb' : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb.1.le, hb.2.le⟩
  have hP0 : 0 ≤ P := hP.symm ▸ le_min
    (mul_nonneg hL.le (sub_nonneg.mpr hb'.2)) hN.le
  have hP1 : P ≤ L*(1-b) := hP.le.trans (min_le_left _ _)
  have hP2 : P ≤ N := hP.le.trans (min_le_right _ _)
  have hJ0 : 0 ≤ J := by
    rw [hJ]
    exact le_min (mul_nonneg_of_nonpos_of_nonpos (by nlinarith only [hL])
      (Real.log_nonpos hb'.1 hb'.2)) (div_nonneg hP0 hρ.le)
  have hJ1 : J ≤ -2*L*Real.log b := hJ.le.trans (min_le_left _ _)
  have hc := seven_integrate (J := J) (P := P) (h₂ := h₂)
    (occ_integrable hf) (occ_integrable hg) (occ_mem_all hf01) (occ_mem_all hg01)
    hb' hL.le hLstar (fun x => column_weighted hb'
      (occ_mem_all hf01 x) (occ_mem_all hg01 x) hL.le hJ1 hP1
      (by linarith only [hP2, hN']) hP0) hstar
  have hp := seven_overlap hf hg hf01 hg01 hv hgeo hJ0 hE
    ((le_div_iff₀ (by positivity : 0 < 1+2*ρ)).mp hE')
  have hpay := mul_le_mul_of_nonneg_left ((div_le_iff₀ hb.1).mp hT) hh
  rw [← mul_assoc (b*E/(1-b)) (1-b), div_mul_cancel₀ _ (sub_pos.mpr hb.2).ne']
  linarith only [hc, mul_le_mul_of_nonneg_left hp hb'.1, hpay]

end JointEntropy
end
