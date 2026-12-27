import JointEntropy.SeptSmallChordFee

/-! seven-next-small.md §4. Correct the curvature on the two segments
by half the stated upper bound times a square. On segment two center
the square at 1/4: translating it adds only an affine term, and now
the reserves at the knee and half endpoints pay the correction directly. -/

noncomputable section
open Set
namespace JointEntropy.Sept

variable {p z b l v x y w δ : ℝ}

/-- The quadratic correction expressed in the retained fraction u=1-x.
Affine terms in u are restored in logCost_eq. -/
private def retained (δ u : ℝ) :=
  1.776*(u*Real.log u) - (2*Real.log 2*0.776-δ)*u^2

private def marginalCost (δ u : ℝ) :=
  1.776*(Real.log u + 1) - 2*(2*Real.log 2*0.776-δ)*u

private theorem retained_diff (δ u : ℝ) (hu : 0 < u) :
    HasDerivAt (retained δ) (marginalCost δ u) u := by
  unfold retained marginalCost
  convert ((Real.hasDerivAt_mul_log hu.ne').const_mul 1.776).sub
    (((hasDerivAt_id' u).pow 2).const_mul (2*Real.log 2*0.776-δ)) using 1
  ring

private theorem marginal_diff (δ u : ℝ) (hu : 0 < u) :
    HasDerivAt (marginalCost δ) (1.776/u - 2*(2*Real.log 2*0.776-δ)) u := by
  unfold marginalCost
  convert (((Real.hasDerivAt_log hu.ne').add_const 1).const_mul 1.776).sub
    ((hasDerivAt_id' u).const_mul (2*(2*Real.log 2*0.776-δ))) using 1
  ring

private theorem retained_convex (hx : 0 ≤ x) (hδ : δ = 0.19 ∨ δ = 0.085 ∧ 0.107 ≤ x) :
    ConvexOn ℝ (Icc (1/2:ℝ) (1-x)) (retained δ) := by
  have hp {u : ℝ} (hu : u ∈ Icc (1/2:ℝ) (1-x)) : 0 < u :=
    lt_of_lt_of_le (by norm_num) hu.1
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (fun u hu => (retained_diff δ u (hp hu)).continuousAt.continuousWithinAt)
    (fun u hu => (retained_diff δ u (hp (interior_subset hu))).hasDerivWithinAt)
    (fun u hu => (marginal_diff δ u (hp (interior_subset hu))).hasDerivWithinAt)
  intro u hu
  have hu' := interior_subset hu
  rcases hδ with h | ⟨h,hx'⟩
  · have h₁ : 1.776 ≤ (1.776:ℝ)/u := by
      rw [le_div_iff₀ (hp hu')]
      linarith only [hu'.2, hx]
    linarith only [h₁, h, Real.log_two_lt_d9]
  · have h₁ : 1.988 ≤ (1.776:ℝ)/u := by
      rw [le_div_iff₀ (hp hu')]
      linarith only [hu'.2, hx']
    linarith only [h₁, h, Real.log_two_lt_d9]

private def logCost (l x : ℝ) :=
  psi (l-x*l) + 0.776*(l-x*l)*(Real.log (1-x)+2*Real.log 2*x)

private theorem logCost_eq (δ : ℝ) (hl : 0 < l) (hx : x ∈ Icc (0:ℝ) (1/2)) :
    logCost l x + l*δ*x^2 =
      1 + l*(retained δ (1-x) + (Real.log l - 1 + 2*Real.log 2*0.776-2*δ)*(1-x) + δ) := by
  have hu : 0 < 1-x := by linarith only [hx.2]
  rw [logCost, psi, show l-x*l = l*(1-x) by ring, Real.log_mul hl.ne' hu.ne', retained]
  ring

private theorem logCost_chord (hl : 0 < l) (hx : x ∈ Icc (0:ℝ) (1/2))
    (hy : y ∈ Icc (0:ℝ) (1/2)) (hxy : x ≤ y) (hw : w ∈ Icc (0:ℝ) 1)
    (hδ : δ = 0.19 ∨ δ = 0.085 ∧ 0.107 ≤ x) :
    logCost l ((1-w)*x+w*y) + l*δ*((1-w)*x+w*y)^2 ≤
      (1-w)*(logCost l x + l*δ*x^2) + w*(logCost l y + l*δ*y^2) := by
  have hm (a : ℝ) (ha : a ∈ Icc (0:ℝ) (1/2)) (hxa : x ≤ a) :
      1-a ∈ Icc (1/2:ℝ) (1-x) :=
    ⟨by linarith only [ha.2], sub_le_sub_left hxa _⟩
  have hu : (1-w)*x+w*y ∈ Icc (0:ℝ) (1/2) :=
    (convex_Icc _ _) hx hy (sub_nonneg.mpr hw.2) hw.1 (by ring)
  have hc := (retained_convex hx.1 hδ).2 (hm x hx le_rfl) (hm y hy hxy)
    (sub_nonneg.mpr hw.2) hw.1 (by ring)
  simp only [smul_eq_mul] at hc
  rw [show (1-w)*(1-x)+w*(1-y) = 1-((1-w)*x+w*y) by ring] at hc
  rw [logCost_eq δ hl hu, logCost_eq δ hl hx, logCost_eq δ hl hy]
  linarith only [mul_le_mul_of_nonneg_left hc hl.le]

private def weightedPrice (a b c x : ℝ) :=
  (a+b*x)*positivePrice 1.776 (c+2*Real.log 2*x)

/-- Both premiums are convex, even though the second uses the shifted argument. -/
private theorem weightedPrice_chord {a B c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ B)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hw : w ∈ Icc (0:ℝ) 1) :
    weightedPrice a B c ((1-w)*x+w*y) ≤
      (1-w)*weightedPrice a B c x + w*weightedPrice a B c y := by
  let A := fun u => a+B*u
  let V := fun u => c+2*Real.log 2*u
  let G := fun u => positivePrice 1.776 (V u)
  let t := (1-w)*x+w*y
  have hw' := sub_nonneg.mpr hw.2
  have hF : (1:ℝ) ≤ 1.776 := by norm_num
  have hc : G t ≤ (1-w)*G x + w*G y := by
    have hc := (positivePrice_convex hF).2 (mem_univ (V x)) (mem_univ (V y))
      hw' hw.1 (by ring)
    simp only [smul_eq_mul] at hc
    rw [show (1-w)*V x + w*V y = V t by unfold V t; ring] at hc
    exact hc
  have hg : G x ≤ G y := positivePrice_mono hF (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hxy (mul_nonneg (by norm_num)
      (Real.log_pos (by norm_num : (1:ℝ) < 2)).le)))
  have hm : A x ≤ A y := add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy hb)
  have ht : 0 ≤ t := add_nonneg (mul_nonneg hw' hx) (mul_nonneg hw.1 (hx.trans hxy))
  have hp : 0 ≤ A t := add_nonneg ha (mul_nonneg hb ht)
  have h₁ := mul_le_mul_of_nonneg_left hc hp
  have h₂ := mul_nonneg (mul_nonneg hw' hw.1)
    (mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hg))
  change A t * G t ≤ (1-w)*(A x*G x) + w*(A y*G y)
  unfold A at h₁ h₂ ⊢
  unfold t at h₁ ⊢
  linarith only [h₁, h₂]

private theorem row_fraction (hl : 0 < l) (p z b x : ℝ) :
    rowCost p z b l (x*l) =
      psi l - h p z*logCost l x -
      weightedPrice ((1-h p z)*l) 0 (-Real.log l) x -
      weightedPrice 0 (h p z*l) (-Real.log l-Real.log 2) x +
      (s p z-2*Real.log 2-h p z*(1+1/6+1.86*0.776)+(1-h p z)*cap (1/A₀) b)*(x*l) -
      h p z*moveFee l (x*l) := by
  simp only [rowCost, mul_div_cancel_right₀ _ hl.ne', logCost, weightedPrice,
    show -Real.log l+2*Real.log 2*x-Real.log 2 = -Real.log l-Real.log 2+2*Real.log 2*x by ring]
  ring

private theorem row_zero (hl : 0 < l) (ha : 0 < 1-h p z) :
    0 ≤ rowCost p z b l 0 := by
  have he : rowCost p z b l 0 = (1-h p z) * cutPsi 1.776 l := by
    simp [rowCost, cutPsi, chord_fee_zero hl]
    ring
  rw [he]
  exact mul_nonneg ha.le (cutPsi_nonneg (by norm_num) hl.le)

private theorem piece (hh : 0 ≤ h p z) (ha : 0 < 1-h p z) (hl : 0 < l)
    (hx : x ∈ Icc (0:ℝ) (1/2)) (hy : y ∈ Icc (0:ℝ) (1/2)) (hside : y ≤ knee ∨ knee ≤ x)
    (hδ : δ = 0.19 ∨ δ = 0.085 ∧ 0.107 ≤ x) (r : ℝ)
    {u : ℝ} (hu : u ∈ Icc x y)
    (h₁ : δ*h p z*l*(x-r)^2 ≤ D p z*b + rowCost p z b l (x*l))
    (h₂ : δ*h p z*l*(y-r)^2 ≤ D p z*b + rowCost p z b l (y*l)) :
    0 ≤ D p z*b + rowCost p z b l (u*l) := by
  obtain ⟨a,w,ha',hw,hs,he⟩ := Icc_subset_segment hu
  have hw' : w ∈ Icc (0:ℝ) 1 := ⟨hw, by linarith only [ha', hs]⟩
  simp only [smul_eq_mul, show a = 1-w by linarith only [hs]] at he
  have hxy := hu.1.trans hu.2
  have hlog := mul_le_mul_of_nonneg_left (logCost_chord hl hx hy hxy hw' hδ) hh
  have hleft := weightedPrice_chord (c := -Real.log l) (mul_nonneg ha.le hl.le)
    le_rfl hx.1 hxy hw'
  have hright := weightedPrice_chord (c := -Real.log l-Real.log 2) le_rfl
    (mul_nonneg hh hl.le) hx.1 hxy hw'
  have hδ' : 0 ≤ δ := by rcases hδ with h'|⟨h',_⟩ <;> linarith only [h']
  have h₃ : 0 ≤ δ*h p z*l*(((1-w)*x+w*y)-r)^2 := by positivity
  rw [row_fraction hl] at h₁ h₂
  rw [row_fraction hl, chord_fee hl hu hside he, ← he]
  linarith only [hlog, hleft, hright, h₃, mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hw'.2),
    mul_le_mul_of_nonneg_left h₂ hw]

private theorem reserve {r : ℝ} (hh : 0 ≤ h p z) (hl : 0 < l)
    (hr : δ*(x-r)^2 ≤ 0.025*x)
    (he : 0.025*h p z*(x*l) ≤ D p z*b + rowCost p z b l (x*l)) :
    δ*h p z*l*(x-r)^2 ≤ D p z*b + rowCost p z b l (x*l) := by
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left hr (mul_nonneg hh hl.le)]) he

/-- Direct matching at the two nonzero endpoints. No interpolation across
the breakpoint of moveFee, and neither segment is assumed concave. -/
theorem small_chord (hp : 1 < p) (hz : 0 < z) (ha : 0 < 1-h p z) (hD : 0 ≤ D p z)
    (hb : 0 < b) (hl : 0 < l) (hv : v ∈ Icc (0:ℝ) (l/2))
    (h₁ : 0.025*h p z*(knee*l) ≤ D p z*b + rowCost p z b l (knee*l))
    (h₂ : 0.025*h p z*((1/2)*l) ≤ D p z*b + rowCost p z b l ((1/2)*l)) :
    0 ≤ D p z*b + rowCost p z b l v := by
  have hh : 0 ≤ h p z := by
    rw [h, (mid_coefficients_eq hp hz).1]
    exact (mid_physical_signs hp hz).1
  have h₀ : 0 ≤ D p z*b + rowCost p z b l 0 :=
    add_nonneg (mul_nonneg hD hb.le) (row_zero hl ha)
  have hu : v/l ∈ Icc (0:ℝ) (1/2) := ⟨div_nonneg hv.1 hl.le,
    (div_le_iff₀ hl).mpr (by linarith only [hv.2])⟩
  have hk : knee ∈ Icc (0.107:ℝ) 0.108 := by
    have hc : 0 < 1+12*Real.log 2 := by linarith only [Real.log_two_gt_d9]
    rw [knee, A₀, mem_Icc, le_div_iff₀ hc, div_le_iff₀ hc]
    constructor
    · linarith only [Real.log_two_lt_d9]
    · linarith only [Real.log_two_gt_d9]
  have hr : knee ∈ Icc (0:ℝ) (1/2) :=
    ⟨by linarith only [hk.1], by linarith only [hk.2]⟩
  rw [← div_mul_cancel₀ v hl.ne']
  rcases le_total (v/l) knee with ht | ht
  · refine piece hh ha hl (by norm_num) hr (Or.inl le_rfl) (Or.inl rfl) 0 ⟨hu.1,ht⟩ ?_ ?_
    · simpa using h₀
    · apply reserve hh hl _ h₁
      linarith only [hr.1, mul_le_mul_of_nonneg_right hk.2 hr.1]
  · refine piece hh ha hl hr (by norm_num) (Or.inr le_rfl) (Or.inr ⟨rfl,hk.1⟩)
      (1/4) ⟨ht,hu.2⟩ ?_ ?_
    · apply reserve hh hl _ h₁
      linarith only [hk.1, mul_le_mul_of_nonneg_right hk.2 hr.1]
    · exact reserve hh hl (by norm_num) h₂

end JointEntropy.Sept
