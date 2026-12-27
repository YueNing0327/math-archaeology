import JointEntropy.NineBudgetDefs

/-! nine-small.md §1. With x = v/l, the retained logarithmic term is
convex and so is the increasing premium times its increasing coefficient.
The pairing fee is affine only on each side of the geometric knee ρ. -/

noncomputable section
open Set
namespace JointEntropy.Nine

variable {p z b l v h x y w : ℝ}

/-- Up to an affine term and the factor l, this is the cost of the
retained part, expressed in its remaining fraction u = 1 - v/l. -/
private def retained (u : ℝ) :=
  1.506*(u*Real.log u) - 2*Real.log 2*0.506*u^2

private def marginalCost (u : ℝ) :=
  1.506*(Real.log u + 1) - 4*Real.log 2*0.506*u

private theorem retained_diff (u : ℝ) (hu : 0 < u) :
    HasDerivAt retained (marginalCost u) u := by
  unfold retained marginalCost
  convert ((Real.hasDerivAt_mul_log hu.ne').const_mul 1.506).sub
    (((hasDerivAt_id' u).pow 2).const_mul (2*Real.log 2*0.506)) using 1
  ring

private theorem marginal_diff (u : ℝ) (hu : 0 < u) :
    HasDerivAt marginalCost (1.506/u - 4*Real.log 2*0.506) u := by
  unfold marginalCost
  convert (((Real.hasDerivAt_log hu.ne').add_const 1).const_mul 1.506).sub
    ((hasDerivAt_id' u).const_mul (4*Real.log 2*0.506)) using 1
  ring

private theorem retained_convex : ConvexOn ℝ (Icc (1/2:ℝ) 1) retained := by
  have hp {u : ℝ} (hu : u ∈ Icc (1/2:ℝ) 1) : 0 < u :=
    lt_of_lt_of_le (by norm_num) hu.1
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (fun u hu => (retained_diff u (hp hu)).continuousAt.continuousWithinAt)
    (fun u hu => (retained_diff u (hp (interior_subset hu))).hasDerivWithinAt)
    (fun u hu => (marginal_diff u (hp (interior_subset hu))).hasDerivWithinAt)
  intro u hu
  have hu' := interior_subset hu
  have h1 : 1.506 ≤ (1.506:ℝ)/u :=
    (le_div_iff₀ (hp hu')).mpr (mul_le_of_le_one_right (by norm_num) hu'.2)
  linarith only [h1, Real.log_two_lt_d9]

private def logCost (l x : ℝ) :=
  psi (l-x*l) + 0.506*(l-x*l)*(Real.log (1-x)+2*Real.log 2*x)

private theorem logCost_eq (hl : 0 < l) (hx : x ∈ Icc (0:ℝ) (1/2)) :
    logCost l x = 1 + l*(retained (1-x) + (Real.log l - 1 + 2*Real.log 2*0.506)*(1-x)) := by
  have hu : 0 < 1-x := by linarith only [hx.2]
  rw [logCost, psi, show l-x*l = l*(1-x) by ring, Real.log_mul hl.ne' hu.ne', retained]
  ring

private theorem logCost_chord (hl : 0 < l) (hx : x ∈ Icc (0:ℝ) (1/2))
    (hy : y ∈ Icc (0:ℝ) (1/2)) (hw : w ∈ Icc (0:ℝ) 1) :
    logCost l ((1-w)*x+w*y) ≤ (1-w)*logCost l x + w*logCost l y := by
  have hm (a : ℝ) (ha : a ∈ Icc (0:ℝ) (1/2)) : 1-a ∈ Icc (1/2:ℝ) 1 :=
    ⟨by linarith only [ha.2], sub_le_self _ ha.1⟩
  have hu : (1-w)*x+w*y ∈ Icc (0:ℝ) (1/2) :=
    (convex_Icc _ _) hx hy (sub_nonneg.mpr hw.2) hw.1 (by ring)
  have hc := retained_convex.2 (hm x hx) (hm y hy) (sub_nonneg.mpr hw.2) hw.1 (by ring)
  simp only [smul_eq_mul] at hc
  rw [show (1-w)*(1-x)+w*(1-y) = 1-((1-w)*x+w*y) by ring] at hc
  rw [logCost_eq hl hu, logCost_eq hl hx, logCost_eq hl hy]
  linarith only [mul_le_mul_of_nonneg_left hc hl.le]

private def premium (h l x : ℝ) :=
  ((1-h)*l+h*(x*l))*positivePrice (1+0.506) (2*Real.log 2*x-Real.log l)

private theorem premium_chord (hh : 0 ≤ h) (ha : 0 < 1-h) (hl : 0 < l)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hw : w ∈ Icc (0:ℝ) 1) :
    premium h l ((1-w)*x+w*y) ≤ (1-w)*premium h l x + w*premium h l y := by
  let A := fun u => (1-h)*l + h*(u*l)
  let V := fun u => 2*Real.log 2*u - Real.log l
  let G := fun u => positivePrice (1+0.506) (V u)
  let t := (1-w)*x+w*y
  have hw' := sub_nonneg.mpr hw.2
  have hF : (1:ℝ) ≤ 1+0.506 := by norm_num
  have hc : G t ≤ (1-w)*G x + w*G y := by
    have hc := (positivePrice_convex hF).2 (mem_univ (V x)) (mem_univ (V y))
      hw' hw.1 (by ring)
    simp only [smul_eq_mul] at hc
    rw [show (1-w)*V x + w*V y = V t by unfold V t; ring] at hc
    exact hc
  have hg : G x ≤ G y := positivePrice_mono hF (sub_le_sub
    (mul_le_mul_of_nonneg_left hxy (mul_nonneg (by norm_num)
      (Real.log_pos (by norm_num : (1:ℝ) < 2)).le)) le_rfl)
  have hm : A x ≤ A y := add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hxy hl.le) hh)
  have ht : 0 ≤ t := add_nonneg (mul_nonneg hw' hx) (mul_nonneg hw.1 (hx.trans hxy))
  have hp : 0 ≤ A t := add_nonneg (mul_nonneg ha.le hl.le)
    (mul_nonneg hh (mul_nonneg ht hl.le))
  have h₁ := mul_le_mul_of_nonneg_left hc hp
  have h₂ := mul_nonneg (mul_nonneg hw' hw.1)
    (mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hg))
  change A t * G t ≤ (1-w)*(A x*G x) + w*(A y*G y)
  unfold A at h₁ h₂ ⊢
  unfold t at h₁ ⊢
  linarith only [h₁, h₂]

private theorem delete_fraction (hl : 0 < l) (h R x : ℝ) :
    deleteRow 0.506 h R l (x*l) = psi l - h*logCost l x - premium h l x +
      (R-2*Real.log 2)*(x*l) := by
  rw [deleteRow, mul_div_cancel_right₀ _ hl.ne',
    show 2*Real.log 2*(x*l)/l = 2*Real.log 2*x by field_simp, logCost, premium]
  ring

theorem delete_fraction_chord (hh : 0 ≤ h) (ha : 0 < 1-h) (hl : 0 < l)
    (hx : x ∈ Icc (0:ℝ) (1/2)) (hy : y ∈ Icc (0:ℝ) (1/2)) (hxy : x ≤ y)
    (hw : w ∈ Icc (0:ℝ) 1) (R : ℝ) :
    (1-w)*deleteRow 0.506 h R l (x*l) + w*deleteRow 0.506 h R l (y*l) ≤
      deleteRow 0.506 h R l (((1-w)*x+w*y)*l) := by
  simp only [delete_fraction hl]
  linarith only [mul_le_mul_of_nonneg_left (logCost_chord hl hx hy hw) hh,
    premium_chord hh ha hl hx.1 hxy hw]

private theorem knee_relation : 0 < A₀ ∧ A₀*rho = 1 ∧ rho ∈ Icc (0:ℝ) (1/2) := by
  have hm : 2 < A₀ := by unfold A₀; linarith only [Real.log_two_gt_d9]
  have hp : 0 < A₀ := by linarith
  change 0 < A₀ ∧ A₀*(1/A₀) = 1 ∧ 1/A₀ ∈ Icc (0:ℝ) (1/2)
  exact ⟨hp, mul_div_cancel₀ _ hp.ne', div_nonneg zero_le_one hp.le,
    (div_le_iff₀ hp).mpr (by linarith only [hm])⟩

private theorem min_affine (hl : 0 < l) {u : ℝ} (hu : u ∈ Icc x y)
    (hside : y ≤ rho ∨ rho ≤ x) (hw : (1-w)*x+w*y = u) :
    min l (A₀*(u*l)) = (1-w)*min l (A₀*(x*l)) + w*min l (A₀*(y*l)) := by
  obtain ⟨hA,hρ,_⟩ := knee_relation
  have hxy := hu.1.trans hu.2
  rcases hside with h | h
  · have hmin (t : ℝ) (ht : t ≤ rho) : min l (A₀*(t*l)) = A₀*(t*l) := by
      rw [← mul_assoc]
      exact min_eq_right (mul_le_of_le_one_left hl.le
        ((mul_le_mul_of_nonneg_left ht hA.le).trans_eq hρ))
    rw [hmin u (hu.2.trans h), hmin x (hxy.trans h), hmin y h, ← hw]
    ring
  · have hmin (t : ℝ) (ht : rho ≤ t) : min l (A₀*(t*l)) = l := by
      rw [← mul_assoc]
      exact min_eq_left (le_mul_of_one_le_left hl.le
        (hρ.ge.trans (mul_le_mul_of_nonneg_left ht hA.le)))
    rw [hmin u (h.trans hu.1), hmin x h, hmin y (h.trans hxy)]
    ring

private theorem piece (hh : 0 ≤ H₁ p z) (ha : 0 < 1-H₁ p z) (hl : 0 < l)
    (hx : x ∈ Icc (0:ℝ) (1/2)) (hy : y ∈ Icc (0:ℝ) (1/2)) (hside : y ≤ rho ∨ rho ≤ x)
    {u : ℝ} (hu : u ∈ Icc x y)
    (h₁ : 0 ≤ D p z*b + rowCost p z b l (x*l)) (h₂ : 0 ≤ D p z*b + rowCost p z b l (y*l)) :
    0 ≤ D p z*b + rowCost p z b l (u*l) := by
  obtain ⟨a,w,ha',hw,hs,he⟩ := Icc_subset_segment hu
  have hw' : w ∈ Icc (0:ℝ) 1 := ⟨hw, by linarith only [ha', hs]⟩
  simp only [smul_eq_mul, show a = 1-w by linarith only [hs]] at he
  have hc := delete_fraction_chord hh ha hl hx hy (hu.1.trans hu.2) hw'
    (S p z-J p z+(1-H₁ p z)*cap rho b)
  rw [he] at hc
  rw [rowCost, min_affine hl hu hside he]
  unfold rowCost at h₁ h₂
  linarith only [hc, mul_nonneg (sub_nonneg.mpr hw'.2) h₁, mul_nonneg hw h₂]

/-- Test the two nontrivial endpoints separately. The zero endpoint is
paid by the good-row bound; the fee is not interpolated across its knee. -/
theorem small_chord (hp : 1 < p) (hz : 0 < z) (ha : 0 < 1-H₁ p z) (hD : 0 ≤ D p z)
    (hb : 0 < b) (hl : 0 < l) (hv : v ∈ Icc (0:ℝ) (l/2))
    (h₁ : 0 ≤ D p z*b + rowCost p z b l (rho*l))
    (h₂ : 0 ≤ D p z*b + rowCost p z b l ((1/2)*l)) :
    0 ≤ D p z*b + rowCost p z b l v := by
  have hh : 0 ≤ H₁ p z := by
    rw [H₁, (mid_coefficients_eq hp hz).1]
    exact (mid_physical_signs hp hz).1
  have h₀ : 0 ≤ D p z*b + rowCost p z b l (0*l) := by
    simp only [rowCost, zero_mul, mul_zero, min_eq_right hl.le, sub_zero]
    exact add_nonneg (mul_nonneg hD hb.le) (delete_good_row (by norm_num) ha hl.le)
  have hu : v/l ∈ Icc (0:ℝ) (1/2) := ⟨div_nonneg hv.1 hl.le,
    (div_le_iff₀ hl).mpr (by linarith only [hv.2])⟩
  have hr := knee_relation.2.2
  rw [← div_mul_cancel₀ v hl.ne']
  rcases le_total (v/l) rho with h | h
  · exact piece hh ha hl (by norm_num) hr (Or.inl le_rfl) ⟨hu.1,h⟩ h₀ h₁
  · exact piece hh ha hl hr (by norm_num) (Or.inr le_rfl) ⟨h,hu.2⟩ h₁ h₂

end JointEntropy.Nine

