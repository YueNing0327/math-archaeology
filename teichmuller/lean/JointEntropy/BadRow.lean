import JointEntropy.BudgetDefs
import JointEntropy.PositivePrice
import JointEntropy.CutPsi

/-! Seven-next §3, single bad row. All estimates use the same price schedule
and affine adjustment on the whole interval [0,l/2]. -/
namespace JointEntropy

variable {F h s a D b l v J E g q r w : ℝ}

/-- The positive price and the clipped potential enter with negative
coefficients; the remaining dependence on v is affine. -/
private theorem rowTerm_chord
    (hp : ConvexOn ℝ Set.univ (positivePrice F))
    (hc : ConvexOn ℝ (Set.Ici 0) (cutPsi F))
    (hF : 1 ≤ F) (hh : 0 ≤ h) (hl : 0 < l) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    (1-w)*rowTerm F h s l 0 + w*rowTerm F h s l (l/2) ≤ rowTerm F h s l (w*(l/2)) := by
  let u (x : ℝ) := 2 * Real.log 2 * x / l - Real.log l
  have hw' := sub_nonneg.mpr hw.2
  have hp' := hp.2 (Set.mem_univ (u 0)) (Set.mem_univ (u (l/2))) hw' hw.1 (by ring)
  have hc' := hc.2 (show l - 0 ∈ Set.Ici (0 : ℝ) by simp [hl.le])
    (show l - l/2 ∈ Set.Ici (0 : ℝ) by rw [Set.mem_Ici]; linarith)
    hw' hw.1 (by ring)
  simp only [smul_eq_mul] at hp' hc'
  rw [show (1-w)*u 0 + w*u (l/2) = u (w*(l/2)) by unfold u; ring] at hp'
  rw [show (1-w)*(l-0) + w*(l-l/2) = l-w*(l/2) by ring] at hc'
  unfold rowTerm
  unfold u at hp'
  linarith only [mul_le_mul_of_nonneg_left hp' hl.le,
    mul_le_mul_of_nonneg_left hc' (mul_nonneg (zero_le_one.trans hF) hh)]

/-- At v = l/2 the first price is evaluated at -log(l/2); its log 2
contribution cancels the displacement charge exactly. -/
theorem rowTerm_half (hl : 0 < l) (ha' : a = 1-F*h) :
    rowTerm F h s l (l/2) = a + (1+a)*(cutPsi F (l/2) - 1) + s*(l/2) := by
  have he : 2*Real.log 2*(l/2)/l - Real.log l = -Real.log (l/2) := by
    rw [Real.log_div hl.ne' (by norm_num)]
    field_simp
    ring
  rw [rowTerm, he, show l-l/2 = l/2 by ring, ha']
  unfold cutPsi psi
  rw [Real.log_div hl.ne' (by norm_num)]
  ring

private theorem refund_exp (ha : 0 < a) (hq : 0 ≤ q) (hz : E ≤ a * Real.log (1+q/a)) :
    0 ≤ q + a * (1 - Real.exp (E/a)) := by
  have he : Real.exp (E/a) ≤ 1+q/a := by
    rw [← Real.le_log_iff_exp_le (by positivity), div_le_iff₀ ha, mul_comm]
    exact hz
  have hu := mul_le_mul_of_nonneg_left he ha.le
  rw [mul_add, mul_div_cancel₀ _ ha.ne'] at hu
  linarith only [hu]

private theorem demand_exp (hF : 1 ≤ F) (ha : 0 < a) (hq : 0 ≤ q)
    (hd : demand F a q ≤ s+J) :
    (1+a)*Real.exp (-(s+J)/(F*(1+a))) ≤ a+q := by
  have hF0 := zero_lt_one.trans_le hF
  have hu : 0 < 1+a := by positivity
  have hv : 0 < a+q := by positivity
  rw [mul_comm, ← le_div_iff₀ hu, ← Real.le_log_iff_exp_le (div_pos hv hu),
      Real.log_div hv.ne' hu.ne', div_le_iff₀ (mul_pos hF0 hu)]
  rw [demand, Real.log_div hu.ne' hv.ne'] at hd
  linarith only [hd]

/-- Interpolation restores the affine charges exactly, including the
E*(l-2*v) correction which vanishes at the right endpoint. -/
private theorem bad_row_interp
    (hp : ConvexOn ℝ Set.univ (positivePrice F))
    (hc : ConvexOn ℝ (Set.Ici 0) (cutPsi F))
    (hF : 1 ≤ F) (hh : 0 ≤ h) (hl : 0 < l) (hv : v ∈ Set.Icc (0:ℝ) (l/2))
    (h0 : 0 ≤ q + rowTerm F h s l 0 + J*0 - E*(l-2*0))
    (h1 : 0 ≤ q + rowTerm F h s l (l/2) + J*(l/2) - E*(l-2*(l/2))) :
    0 ≤ q + rowTerm F h s l v + J*v - E*(l-2*v) := by
  have hseg (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      0 ≤ q + rowTerm F h s l (t*(l/2)) + J*(t*(l/2)) - E*(l-2*(t*(l/2))) := by
    linarith only [rowTerm_chord (s := s) hp hc hF hh hl ht,
      mul_nonneg (sub_nonneg.mpr ht.2) h0, mul_nonneg ht.1 h1]
  have hhalf : 0 < l/2 := by positivity
  have ht : v/(l/2) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hv.1 hhalf.le, (div_le_iff₀ hhalf).mpr (by simpa using hv.2)⟩
  simpa only [div_mul_cancel₀ v hhalf.ne'] using hseg _ ht

/-- Left endpoint. The estimate for E only uses q = D*b; the good-row
contribution r can be discarded here. -/
theorem bad_row_zero (hF : 1 ≤ F) (ha : 0 < a) (ha' : a = 1-F*h)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hl : 0 < l) (hE : 0 ≤ E)
    (hz : E ≤ a * Real.log (1+q/a)) :
    0 ≤ q+r + rowTerm F h s l 0 + J*0 - E*(l-2*0) := by
  have he : rowTerm F h s l 0 = a * cutPsi F l := by
    rw [rowTerm, ha']
    simp only [mul_zero, zero_div, zero_sub, sub_zero, add_zero, cutPsi]
    ring
  rw [he]
  linarith only [cutPsi_upper hF ha hE hl.le, refund_exp ha hq hz, hr]

/-- Right endpoint. Here q includes the good-row contribution. The
demand bound controls the exponential term from minimizing the clipped
potential, with s+J = 0 allowed. -/
theorem bad_row_half (hF : 1 ≤ F) (ha : 0 < a) (ha' : a = 1-F*h)
    (hq : 0 ≤ q) (hl : 0 < l) (hj : 0 ≤ s+J) (hd : demand F a q ≤ s+J) :
    0 ≤ q + rowTerm F h s l (l/2) + J*(l/2) - E*(l-2*(l/2)) := by
  have hu : 0 < 1+a := by positivity
  have hx : 0 ≤ l/2 := by positivity
  rw [rowTerm_half hl ha']
  linarith only [cutPsi_lower hF hu hj hx, demand_exp hF ha hq hd]

/-- Seven-next §3: the bad-row inequality for every displacement from
zero up to half the row length. No optimization over v is assumed. -/
theorem bad_row (hF : 1 ≤ F) (hh : 0 ≤ h) (ha : 0 < a) (ha' : a = 1-F*h) (hD : 0 ≤ D)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hl : 0 < l) (hv : v ∈ Set.Icc (0:ℝ) (l/2))
    (hj : 0 ≤ s+J) (hE : 0 ≤ E) (hg : 0 ≤ g)
    (hz : E ≤ a * Real.log (1+D*b/a)) (hd : demand F a (D*b+(1-b)*g) ≤ s+J) :
    0 ≤ D*b+(1-b)*g+rowTerm F h s l v+J*v-E*(l-2*v) := by
  have hq := mul_nonneg hD hb.1
  have hr := mul_nonneg (sub_nonneg.mpr hb.2) hg
  exact bad_row_interp (positivePrice_convex hF) (cutPsi_convex hF) hF hh hl hv
    (bad_row_zero hF ha ha' hq hr hl hE hz)
    (bad_row_half hF ha ha' (add_nonneg hq hr) hl hj hd)

end JointEntropy
