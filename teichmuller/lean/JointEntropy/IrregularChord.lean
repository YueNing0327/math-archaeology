import JointEntropy.MidPrice

/-!
# The irregular-line chord (actual.md §3 and lower-normal.md §5)

No differentiability of the correction B is needed. At the barycentre t
write q=t/x. The Jensen surplus of the logarithm is q-1-log q. For q ≥ 1
this pays for the squared difference of the arguments of B. For q ≤ 1
we first raise the smaller argument to its tangent approximation, using
monotonicity of B. The same surplus then pays for the *modified* square.
-/

noncomputable section
namespace JointEntropy
open Set

def irregularXi (a b x : ℝ) := -Real.log x + a + b/x

def irregularCost (B : ℝ → ℝ) (a b x : ℝ) :=
  x * (irregularXi a b x + B (irregularXi a b x))

variable {a b K q x y t u w : ℝ} {B : ℝ → ℝ}

private theorem log_gap_large (h : 1 ≤ q) :
    (Real.log q)^2/2 ≤ q - 1 - Real.log q := by
  let f (r : ℝ) := r - 1 - Real.log r - (Real.log r)^2/2
  have hd (r : ℝ) (hr : 0 < r) :
      HasDerivAt f ((r - 1 - Real.log r)/r) r := by
    have hl := Real.hasDerivAt_log hr.ne'
    convert (((hasDerivAt_id' r).sub_const 1).sub hl).sub ((hl.pow 2).div_const 2) using 1
    field_simp
    ring
  have hm : MonotoneOn f (Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun r => (r-1-Real.log r)/r)
      (convex_Ioi _) (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hd r (interior_subset hr)).hasDerivWithinAt) ?_
    intro r hr
    have hr' : 0 < r := interior_subset hr
    exact div_nonneg (sub_nonneg.mpr (Real.log_le_sub_one_of_pos hr')) hr'.le
  have he := hm (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr (zero_lt_one.trans_le h)) h
  rw [show f 1 = 0 by simp [f]] at he
  exact sub_nonneg.mp he

private theorem log_gap_small (hq : 0 < q) (h : q ≤ 1) :
    (q-1)^2/2 ≤ q - 1 - Real.log q := by
  let f (r : ℝ) := r - 1 - Real.log r - (r-1)^2/2
  have hd (r : ℝ) (hr : 0 < r) :
      HasDerivAt f (-((r-1)^2)/r) r := by
    have hl := Real.hasDerivAt_log hr.ne'
    have hi := (hasDerivAt_id' r).sub_const 1
    convert (hi.sub hl).sub ((hi.pow 2).div_const 2) using 1
    field_simp
    ring
  have hm : AntitoneOn f (Ioi 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun r => -((r-1)^2)/r)
      (convex_Ioi _) (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hd r (interior_subset hr)).hasDerivWithinAt) ?_
    intro r hr
    have hr' : 0 < r := interior_subset hr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hr'.le
  have he := hm (mem_Ioi.mpr hq) (mem_Ioi.mpr zero_lt_one) h
  rw [show f 1 = 0 by simp [f]] at he
  exact sub_nonneg.mp he

/-- λ = b/t, so λ q = b/x. These are the only two ratios needed. -/
private theorem lifted_step {ℓ : ℝ} (hK : K ≤ 1/4) (hq : 0 < q)
    (hℓ : ℓ ∈ Icc (0:ℝ) 1) (hℓq : ℓ*q ≤ 1) :
    ∃ g, Real.log q + ℓ*(q-1) ≤ g ∧ g ≤ (1+ℓ)*(q-1) ∧
      K*g^2/2 ≤ q-1-Real.log q := by
  have ht := Real.log_le_sub_one_of_pos hq
  rcases le_total q 1 with h | h
  · let g := (1+ℓ)*(q-1)
    have hl : 2*(q-1) ≤ g :=
      mul_le_mul_of_nonpos_right (by linarith only [hℓ.2]) (sub_nonpos.mpr h)
    have hu : g ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (by linarith only [hℓ.1]) (sub_nonpos.mpr h)
    refine ⟨g, by unfold g; linarith only [ht], le_rfl, ?_⟩
    linarith only [log_gap_small hq h,
      mul_le_mul_of_nonneg_right hK (sq_nonneg g),
      mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ -g-2*(q-1) by linarith only [hu, h])]
  · let g := Real.log q + ℓ*(q-1)
    have hlo := Real.log_nonneg h
    have hl : 0 ≤ g := add_nonneg hlo (mul_nonneg hℓ.1 (sub_nonneg.mpr h))
    have hlog : 1 - 1/q ≤ Real.log q := by
      have h' := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
      rw [Real.log_inv] at h'
      rw [one_div]
      linarith only [h']
    have hcomp : ℓ*(q-1) ≤ 1 - 1/q := by
      calc
        _ ≤ (1/q)*(q-1) := mul_le_mul_of_nonneg_right ((le_div_iff₀ hq).mpr hℓq)
          (sub_nonneg.mpr h)
        _ = _ := by field_simp
    have hu : g ≤ 2*Real.log q := by unfold g; linarith only [hcomp, hlog]
    refine ⟨g, le_rfl, by unfold g; linarith only [ht], ?_⟩
    linarith only [log_gap_large h, mul_le_mul_of_nonneg_right hK (sq_nonneg g),
      mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 2*Real.log q+g by linarith only [hlo, hl])]

private def remainder (B : ℝ → ℝ) (K θ g : ℝ) := B (θ+g) - K*g^2/2

private theorem lifted_point (hm : Monotone B) (hK : K ≤ 1/4) (a : ℝ)
    (hb : 0 ≤ b) (ht : 0 < t) (hbt : b ≤ t) (hx : 0 < x) (hbx : b ≤ x) :
    ∃ g : ℝ, x*g ≤ (1+b/t)*(t-x) ∧
      irregularCost B a b x ≤ x*irregularXi a b t + (1+b/t)*(t-x) +
        x*remainder B K (irregularXi a b t) g := by
  have hid : b/t*(t/x) = b/x := by field_simp
  have hℓ : b/t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hb ht.le, (div_le_one ht).mpr hbt⟩
  obtain ⟨g, hlo, hhi, hquad⟩ := lifted_step hK (div_pos ht hx) hℓ
    (hid.le.trans ((div_le_one hx).mpr hbx))
  have hxi : irregularXi a b x = irregularXi a b t + (Real.log (t/x) + b/t*(t/x-1)) := by
    rw [Real.log_div ht.ne' hx.ne', irregularXi, irregularXi]
    linarith only [hid]
  have hB := hm (hxi.le.trans (add_le_add_right hlo (irregularXi a b t)))
  have he : x*((1+b/t)*(t/x-1)) = (1+b/t)*(t-x) := by field_simp
  refine ⟨g, (mul_le_mul_of_nonneg_left hhi hx.le).trans_eq he, ?_⟩
  have hp : irregularXi a b x + B (irregularXi a b x) ≤
      irregularXi a b t + (1+b/t)*(t/x-1) + remainder B K (irregularXi a b t) g := by
    unfold remainder
    linarith only [hxi, hB, hquad]
  unfold irregularCost
  linarith only [mul_le_mul_of_nonneg_left hp hx.le, he]

/-- Centering the quadratic does not change concavity. The weighted
displacements need only have nonpositive mean, not exactly zero. -/
private theorem shifted_jensen {i j g h θ : ℝ} (hm : Monotone B)
    (hc : ConcaveOn ℝ univ (fun r => B r - K*r^2/2)) (hK : 0 ≤ K)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hij : i+j = 1) (hmean : i*g+j*h ≤ 0) :
    i*remainder B K θ g + j*remainder B K θ h ≤ B θ := by
  have hs := hc.2 (mem_univ (θ+g)) (mem_univ (θ+h)) hi hj hij
  simp only [smul_eq_mul] at hs
  have he : i*(θ+g) + j*(θ+h) = θ+(i*g+j*h) := by
    linarith only [congrArg (· * θ) hij]
  rw [he] at hs
  have hB := hm (add_le_of_nonpos_right hmean : θ+(i*g+j*h) ≤ θ)
  unfold remainder
  linarith only [hs, hB, congrArg (· * (K*θ^2)) hij, mul_nonneg hK (sq_nonneg (i*g+j*h))]

/-- Arbitrary positive interval. No one-sided derivative, smooth branch
decomposition, or continuity of B is required as an input. -/
theorem irregular_concave_on {S : Set ℝ} (hS : Convex ℝ S)
    (hpos : ∀ x ∈ S, 0 < x ∧ b ≤ x) (hb : 0 ≤ b) (a : ℝ)
    (hm : Monotone B) (hc : ConcaveOn ℝ univ (fun r => B r - K*r^2/2))
    (hK : K ∈ Icc (0:ℝ) (1/4)) :
    ConcaveOn ℝ S (irregularCost B a b) := by
  refine ⟨hS, ?_⟩
  intro x hx y hy i j hi hj hij
  let t := i*x + j*y
  have hte : i*x + j*y = t := rfl
  have hinside : t ∈ S := hS hx hy hi hj hij
  obtain ⟨ht, hbt⟩ := hpos _ hinside
  obtain ⟨hx0, hbx⟩ := hpos _ hx
  obtain ⟨hy0, hby⟩ := hpos _ hy
  obtain ⟨g, hg, hfg⟩ := lifted_point hm hK.2 a hb ht hbt hx0 hbx
  obtain ⟨h, hh, hfh⟩ := lifted_point hm hK.2 a hb ht hbt hy0 hby
  have hzero : i*((1+b/t)*(t-x)) + j*((1+b/t)*(t-y)) = 0 := by
    rw [show i*((1+b/t)*(t-x)) + j*((1+b/t)*(t-y)) =
        (1+b/t)*((i+j)*t-(i*x+j*y)) by ring, hij, one_mul, hte, sub_self, mul_zero]
  have hsum : i*x/t + j*y/t = 1 := by rw [← add_div, hte, div_self ht.ne']
  have hmean : i*x/t*g + j*y/t*h ≤ 0 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    exact div_nonpos_of_nonpos_of_nonneg
      (by linarith only [hzero, mul_le_mul_of_nonneg_left hg hi, mul_le_mul_of_nonneg_left hh hj])
      ht.le
  have hJ := shifted_jensen (θ := irregularXi a b t) hm hc hK.1
    (div_nonneg (mul_nonneg hi hx0.le) ht.le)
    (div_nonneg (mul_nonneg hj hy0.le) ht.le) hsum hmean
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ ht] at hJ
  change i*irregularCost B a b x + j*irregularCost B a b y ≤
    t*(irregularXi a b t + B (irregularXi a b t))
  linarith only [hJ, hzero, congrArg (· * irregularXi a b t) hte,
    mul_le_mul_of_nonneg_left hfg hi, mul_le_mul_of_nonneg_left hfh hj]

/-- The positive-endpoint case in lower-normal §5. -/
theorem irregular_concave (hu : 0 < u) (hb : 0 ≤ b) (hbu : b/u ≤ 1)
    (a w : ℝ) (hm : Monotone B)
    (hc : ConcaveOn ℝ univ (fun r => B r - K*r^2/2)) (hK : K ∈ Icc (0:ℝ) (1/4)) :
    ConcaveOn ℝ (Icc u w) (irregularCost B a b) :=
  irregular_concave_on (convex_Icc _ _) (fun _ hx =>
    ⟨hu.trans_le hx.1, ((div_le_one hu).mp hbu).trans hx.1⟩) hb a hm hc hK

@[simp] theorem irregularCost_zero (B : ℝ → ℝ) (a b : ℝ) :
    irregularCost B a b 0 = 0 := by simp [irregularCost]

/-- Direct zero-to-w chord. The factor x annihilates the empty-line value;
there is no division by an endpoint in this argument. -/
theorem irregular_chord_zero (hm : Monotone B) (a : ℝ)
    (hw : 0 ≤ w) (ht : t ∈ Icc (0:ℝ) 1) :
    t * irregularCost B a 0 w ≤ irregularCost B a 0 (t*w) := by
  rcases (mul_nonneg ht.1 hw).eq_or_lt with h | h
  · rw [← h, irregularCost_zero]
    unfold irregularCost
    rw [← mul_assoc, ← h, zero_mul]
  have hw' := mul_le_of_le_one_left hw ht.2
  have harg : irregularXi a 0 w ≤ irregularXi a 0 (t*w) := by
    simp only [irregularXi, zero_div, add_zero]
    exact add_le_add_left (neg_le_neg (Real.log_le_log h hw')) _
  rw [irregularCost, irregularCost, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add harg (hm harg)) h.le

/-- Includes u=0 (then b=0), coincident endpoints and both extreme weights. -/
theorem irregular_chord (hm : Monotone B)
    (hc : ConcaveOn ℝ univ (fun r => B r - K*r^2/2)) (hK : K ∈ Icc (0:ℝ) (1/4))
    (a : ℝ) (hu : 0 ≤ u) (huw : u ≤ w) (hb : 0 ≤ b) (hbu : b ≤ u)
    (ht : t ∈ Icc (0:ℝ) 1) :
    (1-t)*irregularCost B a b u + t*irregularCost B a b w ≤
      irregularCost B a b ((1-t)*u+t*w) := by
  rcases hu.eq_or_lt with rfl | hu'
  · have hb0 : b = 0 := le_antisymm hbu hb
    simpa [hb0] using irregular_chord_zero hm a huw ht
  exact (irregular_concave hu' hb ((div_le_one hu').mpr hbu) a w hm hc hK).2
    (left_mem_Icc.mpr huw) (right_mem_Icc.mpr huw)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- Actual nonsmooth minimum of the two middle-dimensional prices. -/
theorem midB_irregular_chord {r : ℝ} (hr : 9 ≤ r)
    (a : ℝ) (hu : 0 ≤ u) (huw : u ≤ w) (hb : 0 ≤ b) (hbu : b ≤ u)
    (ht : t ∈ Icc (0:ℝ) 1) :
    (1-t)*irregularCost (midB r) a b u + t*irregularCost (midB r) a b w ≤
      irregularCost (midB r) a b ((1-t)*u+t*w) :=
  irregular_chord (midB_mono hr) (midB_semiconcave hr) (by norm_num) a hu huw hb hbu ht

/-- Corrected line price in the original displacement units. -/
def irregularLine (B : ℝ → ℝ) (v δ : ℝ) :=
  let ξ := -Real.log (v * Real.exp (-δ/v))
  v*(ξ + B ξ)

private theorem line_affine (B : ℝ → ℝ) (a b x : ℝ) :
    irregularLine B x (a*x+b) = irregularCost B a b x := by
  by_cases hx : x = 0
  · simp [hx, irregularLine]
  have he : -Real.log (x * Real.exp (-(a*x+b)/x)) = irregularXi a b x := by
    rw [Real.log_mul hx (Real.exp_pos _).ne', Real.log_exp, irregularXi, neg_div,
      add_div, mul_div_cancel_right₀ _ hx]
    ring
  simp only [irregularLine, he, irregularCost]

/-- The conditions on u and w are exactly the comparisons with the full and
empty prefixes. They imply 0 ≤ b ≤ u, also when u=0. -/
private theorem affine_endpoints {c d : ℝ} (hcd : c+d ≤ 1) (hu : 0 ≤ u) (huw : u ≤ w)
    (hu' : c*u ≤ d*(1-u)) (hw' : d*(1-w) ≤ c*w) :
    ∃ a b : ℝ, 0 ≤ b ∧ b ≤ u ∧ a*u+b = c*u ∧ a*w+b = d*(1-w) := by
  rcases huw.eq_or_lt with rfl | h
  · exact ⟨c, 0, le_rfl, hu, add_zero _, (add_zero _).trans (le_antisymm hu' hw')⟩
  let a := (d*(1-w)-c*u)/(w-u)
  have hv := sub_pos.mpr h
  have he : a * (w-u) = d*(1-w)-c*u := div_mul_cancel₀ _ hv.ne'
  have hhi : a ≤ c := (div_le_iff₀ hv).mpr (by linarith only [hw'])
  have hlo : c-1 ≤ a := (le_div_iff₀ hv).mpr
    (by linarith only [hu', mul_le_mul_of_nonneg_right hcd hv.le])
  exact ⟨a, c*u-a*u, sub_nonneg.mpr (mul_le_mul_of_nonneg_right hhi hu),
    by linarith only [mul_le_mul_of_nonneg_right hlo hu], by ring, by linarith only [he]⟩

/-- actual §3, final scalar reduction. The only remaining geometric input
here is the comparison of P with the two endpoint kernel values. -/
theorem irregular_line {c d P φu φw : ℝ}
    (hm : Monotone B) (hc : ConcaveOn ℝ univ (fun r => B r - K*r^2/2))
    (hK : K ∈ Icc (0:ℝ) (1/4)) (hcd : c+d ≤ 1)
    (hu : 0 ≤ u) (huw : u ≤ w) (hu' : c*u ≤ d*(1-u)) (hw' : d*(1-w) ≤ c*w)
    (ht : t ∈ Icc (0:ℝ) 1) (hp : P ≤ (1-t)*φu+t*φw)
    (h₁ : φu ≤ irregularLine B u (c*u)) (h₂ : φw ≤ irregularLine B w (d*(1-w))) :
    P ≤ irregularLine B ((1-t)*u+t*w) ((1-t)*(c*u)+t*(d*(1-w))) := by
  obtain ⟨a, b, hb, hbu, hu₀, hw₀⟩ := affine_endpoints hcd hu huw hu' hw'
  rw [← hu₀, line_affine] at h₁
  rw [← hw₀, line_affine] at h₂
  rw [← hu₀, ← hw₀,
    show (1-t)*(a*u+b)+t*(a*w+b) = a*((1-t)*u+t*w)+b by ring, line_affine]
  exact hp.trans ((add_le_add
    (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left h₂ ht.1)).trans
      (irregular_chord hm hc hK a hu huw hb hbu ht))

end JointEntropy
