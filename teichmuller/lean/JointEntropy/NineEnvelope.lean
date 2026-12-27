import JointEntropy.NineBudgetDefs
import JointEntropy.Peak

/-!
# Continuous price envelope for dimension nine

The numerator u and coefficient w are independent of the lower width a.
To reuse the two branch estimates, scale the comparison price by (1+a)/w.
After multiplication by w the change of numerator is an additive constant
independent of the column. The stationary point is unchanged.
-/

noncomputable section
open Set
namespace JointEntropy.Nine

def env (u w a d r B : ℝ) : ℝ :=
  let y := min B (2*r*a/((w-2*r)*d))
  max 0 (max (max (w*Real.log (u/a)-A₀*r)
                  (w*Real.log (u/(a+d*B))-A₀*r*(1-B)))
             (w*Real.log (u/(a+d*y))+2*r*Real.log y))

variable {u w a d r B b u₀ w₀ a₀ d₀ r₀ : ℝ}

private lemma rescale {x y s t L : ℝ} (hu : 0 < u) (ha : 0 < a)
    (hd : 0 < d) (hw : 0 < w) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hL : w*L = (1+a)*r)
    (h : demand 1 a (d*x) - L*s ≤ demand 1 a (d*y) - L*t) :
    w*Real.log (u/(a+d*x)) - r*s ≤ w*Real.log (u/(a+d*y)) - r*t := by
  have hu' : 0 < 1+a := by positivity
  have hdx : 0 < a+d*x := by positivity
  have hdy : 0 < a+d*y := by positivity
  rw [demand, demand, Real.log_div hu'.ne' hdx.ne', Real.log_div hu'.ne' hdy.ne'] at h
  rw [Real.log_div hu.ne' hdx.ne', Real.log_div hu.ne' hdy.ne']
  apply le_of_mul_le_mul_left _ hu'
  linarith only [mul_le_mul_of_nonneg_left h hw.le,
    congrArg (fun z => z*s) hL, congrArg (fun z => z*t) hL]

private lemma affine_entry (hu : 0 < u) (ha : 0 < a) (hd : 0 < d)
    (hw : 0 < w) (r : ℝ) (hb : b ∈ Icc (0:ℝ) B) :
    w*Real.log (u/(a+d*b)) - r*(A₀*(1-b)) ≤ env u w a d r B := by
  let L := (1+a)*r/w
  have hL : w*L = (1+a)*r := mul_div_cancel₀ _ hw.ne'
  have h := affine_branch (K := L*A₀) (F := 1) (a := a) le_rfl ha hd.le le_rfl hb
  simp only [mul_assoc L] at h
  unfold env
  dsimp only
  refine le_max_of_le_right (le_max_of_le_left ?_)
  rcases le_max_iff.mp h with h | h
  · apply le_max_of_le_left
    simpa only [mul_zero, add_zero, sub_zero, mul_one, mul_comm r A₀] using
      rescale hu ha hd hw hb.1 le_rfl hL h
  · apply le_max_of_le_right
    exact (rescale hu ha hd hw hb.1 (hb.1.trans hb.2) hL h).trans_eq (by ring)

private lemma log_entry (hu : 0 < u) (ha : 0 < a) (hd : 0 < d) (hr : 0 < r)
    (hw : 2*r < w) (hb : b ∈ Ioc (0:ℝ) B) (hB : B ≤ 1) :
    w*Real.log (u/(a+d*b)) - r*(-2*Real.log b) ≤ env u w a d r B := by
  let L := (1+a)*r/w
  let y := min B (2*r*a/((w-2*r)*d))
  have hw' : 0 < w := by linarith only [hw, hr]
  have hL : w*L = (1+a)*r := mul_div_cancel₀ _ hw'.ne'
  have hLp : 0 < L := by unfold L; positivity
  have hs : 2*L < 1*(1+a) := by
    apply lt_of_mul_lt_mul_left _ hw'.le
    linarith only [hL, mul_lt_mul_of_pos_right hw (by positivity : 0 < 1+a)]
  have hy : 0 < y := lt_min (hb.1.trans_le hb.2)
    (div_pos (by positivity) (mul_pos (sub_pos.mpr hw) hd))
  have hp : peak 1 a d 0 L 0 B = y := by
    have he : 2*L*a / ((1*(1+a)-2*L)*d) = 2*r*a / ((w-2*r)*d) := by
      rw [div_eq_div_iff (mul_pos (sub_pos.mpr hs) hd).ne'
        (mul_pos (sub_pos.mpr hw) hd).ne']
      linarith only [congrArg (fun z => z*a*d) hL]
    rw [peak, ite_eq_right hd.not_ge, add_zero, sub_zero, he]
    exact max_eq_right hy.le
  have h := logBranch_peak le_rfl ha hd.le le_rfl hLp hs le_rfl
    (show b ∈ Icc (0:ℝ) B from ⟨hb.1.le,hb.2⟩) hb.1 hB
  rw [hp] at h
  simp only [logBranch, mul_zero, add_zero] at h
  have h' : demand 1 a (d*b) - L*(-2*Real.log b) ≤
      demand 1 a (d*y) - L*(-2*Real.log y) := by linarith only [h]
  apply le_max_of_le_right
  apply le_max_of_le_right
  change _ ≤ w*Real.log (u/(a+d*y)) + 2*r*Real.log y
  exact (rescale hu ha hd hw' hb.1.le hy.le hL h').trans_eq (by ring)

private lemma cap_eq (b : ℝ) : cap rho b = min (A₀*(1-b)) (-2*Real.log b) := by
  simp only [cap, rho, JointEntropy.price, A₀, one_div, inv_inv]

private lemma cap_nonneg_here (hb : b ∈ Icc (0:ℝ) 1) : 0 ≤ cap rho b := by
  rw [cap_eq]
  exact le_min (mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
    (sub_nonneg.mpr hb.2)) (price_nonneg hb)

/-- The affine term is controlled on [0,B]. Only the logarithmic term
needs b>0, and its maximizer is the clipped stationary point. -/
theorem env_bound (hu : 0 < u) (ha : 0 < a) (hd : 0 < d) (hr : 0 < r)
    (hw : 2*r < w) (hb : b ∈ Ioc (0:ℝ) B) (hB : B ≤ 1) :
    max 0 (w*Real.log (u/(a+d*b))-r*cap rho b) ≤ env u w a d r B := by
  refine max_le (le_max_left _ _) ?_
  rw [cap_eq]
  rcases le_total (A₀*(1-b)) (-2*Real.log b) with h | h
  · rw [min_eq_left h]
    exact affine_entry hu ha hd (by linarith only [hr, hw]) r ⟨hb.1.le, hb.2⟩
  · rw [min_eq_right h]
    exact log_entry hu ha hd hr hw hb hB

/-- A relaxed denominator and numerator increase the logarithm, but an
increased weight does not help when the logarithm is negative. In that
case the unrelaxed entry is already at most zero. -/
private lemma relax_entry {s K : ℝ}
    (hu : 0 < u) (hw : 0 < w) (ha₀ : 0 < a₀) (hd₀ : 0 < d₀) (hr₀ : 0 < r₀)
    (hU : u ≤ u₀) (hW : w ≤ w₀) (hA : a₀ ≤ a) (hD : d₀ ≤ d) (hR : r₀ ≤ r)
    (hb : 0 ≤ b) (hs : 0 ≤ s) (hK : 0 ≤ K)
    (h : w₀*Real.log (u₀/(a₀+d₀*b))-r₀*s ≤ K) :
    w*Real.log (u/(a+d*b))-r*s ≤ K := by
  rcases le_total (Real.log (u/(a+d*b))) 0 with hlog | hlog
  · exact (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hw.le hlog).trans
      (mul_nonneg (hr₀.le.trans hR) hs))).trans hK
  have ha := ha₀.trans_le hA
  have hd := hd₀.trans_le hD
  have hdiv : u/(a+d*b) ≤ u₀/(a₀+d₀*b) :=
    div_le_div₀ (hu.le.trans hU) hU (by positivity)
      (add_le_add hA (mul_le_mul_of_nonneg_right hD hb))
  exact le_trans (sub_le_sub
    (mul_le_mul hW (Real.log_le_log (by positivity) hdiv) hlog (hw.le.trans hW))
    (mul_le_mul_of_nonneg_right hR hs)) h

/-- A certificate with independent upper bounds on u and w and lower bounds
on a, d, and r. Only the relaxed envelope needs the slope condition. -/
theorem env_mono (hu : 0 < u) (hw : 0 < w) (ha₀ : 0 < a₀) (hd₀ : 0 < d₀)
    (hr₀ : 0 < r₀) (hw₀ : 2*r₀ < w₀) (hU : u ≤ u₀) (hW : w ≤ w₀)
    (hA : a₀ ≤ a) (hD : d₀ ≤ d) (hR : r₀ ≤ r)
    (hb : b ∈ Ioc (0:ℝ) B) (hB : B ≤ 1) :
    max 0 (w*Real.log (u/(a+d*b))-r*cap rho b) ≤ env u₀ w₀ a₀ d₀ r₀ B := by
  have h := env_bound (hu.trans_le hU) ha₀ hd₀ hr₀ hw₀ hb hB
  exact max_le ((le_max_left _ _).trans h)
    (relax_entry hu hw ha₀ hd₀ hr₀ hU hW hA hD hR hb.1.le
      (cap_nonneg_here ⟨hb.1.le, hb.2.trans hB⟩)
      ((le_max_left _ _).trans h) ((le_max_right _ _).trans h))

/-- The complete three-entry envelope is monotone under the same relaxation.
The old clipped stationary point is tested against the new bounds rather
than assumed to coincide with the new stationary point. -/
theorem env_le_env (hu : 0 < u) (hw : 2*r < w) (ha₀ : 0 < a₀) (hd₀ : 0 < d₀)
    (hr₀ : 0 < r₀) (hU : u ≤ u₀) (hW : w ≤ w₀)
    (hA : a₀ ≤ a) (hD : d₀ ≤ d) (hR : r₀ ≤ r) (hB : B ∈ Ioc (0:ℝ) 1) :
    env u w a d r B ≤ env u₀ w₀ a₀ d₀ r₀ B := by
  have hw' : 0 < w := by linarith only [hw, hR, hr₀]
  have hw₀ : 2*r₀ < w₀ := by linarith only [hw, hR, hW]
  have h0 : 0 ≤ env u₀ w₀ a₀ d₀ r₀ B := le_max_left _ _
  have hline (x : ℝ) (hx : x ∈ Icc (0:ℝ) B) :
      w*Real.log (u/(a+d*x))-r*(A₀*(1-x)) ≤ env u₀ w₀ a₀ d₀ r₀ B := by
    have hA₀ : 0 ≤ A₀ := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
    exact relax_entry hu hw' ha₀ hd₀ hr₀ hU hW hA hD hR hx.1
      (mul_nonneg hA₀ (sub_nonneg.mpr (hx.2.trans hB.2))) h0
      (affine_entry (hu.trans_le hU) ha₀ hd₀ (hw'.trans_le hW) r₀ hx)
  let y := min B (2*r*a/((w-2*r)*d))
  have hy : y ∈ Ioc (0:ℝ) B := by
    have hr := hr₀.trans_le hR
    have ha := ha₀.trans_le hA
    exact ⟨lt_min hB.1 (div_pos (by positivity)
      (mul_pos (sub_pos.mpr hw) (hd₀.trans_le hD))), min_le_left _ _⟩
  have hlog := relax_entry hu hw' ha₀ hd₀ hr₀ hU hW hA hD hR hy.1.le
    (price_nonneg (show y ∈ Icc (0:ℝ) 1 from ⟨hy.1.le, hy.2.trans hB.2⟩)) h0
    (log_entry (hu.trans_le hU) ha₀ hd₀ hr₀ hw₀ hy hB.2)
  refine max_le h0 (max_le (max_le ?_ ?_) ?_)
  · simpa only [mul_zero, add_zero, sub_zero, mul_one, mul_comm r A₀] using
      hline 0 (left_mem_Icc.mpr hB.1.le)
  · exact le_trans (by ring_nf; exact le_rfl) (hline B (right_mem_Icc.mpr hB.1.le))
  · change w*Real.log (u/(a+d*y))+2*r*Real.log y ≤ _
    unfold JointEntropy.price at hlog
    linarith only [hlog]

end JointEntropy.Nine
end
