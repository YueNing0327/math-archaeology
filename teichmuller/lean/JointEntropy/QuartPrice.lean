import JointEntropy.QuartPlaneDefs
import JointEntropy.RectOpt

/-! Rank-chain §§6.2–6.3. The second price is the exact lower envelope of
the one-step affine costs. At zero the paid quantity x D₁(x) is zero,
not its right limit, so the supporting-line argument treats it separately. -/
open Set Teichmuller
namespace JointEntropy.Grid.Quart

variable {v L p : ℝ}

private theorem two_mean {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2*Real.sqrt (a*b) ≤ a+b := by
  apply le_of_sq_le_sq _ (add_nonneg ha hb)
  rw [mul_pow, Real.sq_sqrt (mul_nonneg ha hb)]
  linarith only [sq_nonneg (a-b)]

private theorem D₂_le (hv : v ∈ Ioc (0:ℝ) 1) (hL : L ∈ Ioc (0:ℝ) 1) :
    D₂ v ≤ L/v+2/L-3 := by
  have hv0 := hv.1
  have hL0 := hL.1
  rw [D₂]
  split
  · have he := two_mean (by positivity : 0 ≤ L/v) (by positivity : 0 ≤ 2/L)
    rw [show L/v*(2/L) = 2/v by field_simp] at he
    exact sub_le_sub he le_rfl
  · rename_i h
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hL.2)
      (by linarith only [h,hL.2] : 0 ≤ 2*v-L)]

theorem step (hv : v ∈ Ioc (0:ℝ) 1) (hL : L ∈ Ioc (0:ℝ) 1) :
    v*D₂ v ≤ L + v*(D₁ L-1) := by
  refine (mul_le_mul_of_nonneg_left (D₂_le hv hL) hv.1.le).trans_eq ?_
  rw [D₁, mul_sub, mul_add, mul_div_cancel₀ _ hv.1.ne']
  ring

/-- A constrained minimizer: v sqrt(2/v) below the transition and 1
above it. The width returned here is used again for the rectangle test. -/
theorem D₂_min (hv : v ∈ Ioc (0:ℝ) 1) :
    ∃ b ∈ Ioc (0:ℝ) 1, D₂ v = b/v+2/b-3 := by
  have hv0 := hv.1
  rw [D₂]
  split
  · rename_i hv'
    have hs := Real.sq_sqrt (by positivity : 0 ≤ 2/v)
    have h : 0 < Real.sqrt (2/v) := by positivity
    refine ⟨v*Real.sqrt (2/v), ⟨by positivity, ?_⟩, ?_⟩
    · apply le_of_sq_le_sq _ zero_le_one
      rw [mul_pow, hs, sq v, mul_assoc, mul_div_cancel₀ _ hv0.ne']
      linarith only [hv']
    · have he : 2/(v*Real.sqrt (2/v)) = Real.sqrt (2/v) := by
        rw [div_eq_iff (by positivity), mul_left_comm, ← sq, hs, mul_div_cancel₀ _ hv0.ne']
      rw [he, mul_div_cancel_left₀ _ hv0.ne']
      ring
  · exact ⟨1,right_mem_Ioc.mpr zero_lt_one, by ring⟩

private theorem support_concave (f : ℝ → ℝ)
    (hs : ∀ y ∈ Ioc (0:ℝ) 1, ∃ A B : ℝ, y*f y = A+B*y ∧
      ∀ x ∈ Icc (0:ℝ) 1, x*f x ≤ A+B*x) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (fun x => x*f x) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz := (convex_Icc (𝕜 := ℝ) (0:ℝ) 1) hx hy ha hb hab
  simp only [smul_eq_mul] at hz ⊢
  rcases hz.1.eq_or_lt with h | h
  · have hx' : a*x = 0 := by linarith only [h,mul_nonneg ha hx.1,mul_nonneg hb hy.1]
    have hy' : b*y = 0 := by linarith only [h,hx']
    rw [← mul_assoc, ← mul_assoc b, hx', hy']
    simp
  · obtain ⟨A,B,he,hc⟩ := hs _ ⟨h,hz.2⟩
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left (hc x hx) ha,
      mul_le_mul_of_nonneg_left (hc y hy) hb, congrArg (fun t => t*A) hab]

theorem concave_one : ConcaveOn ℝ (Icc (0:ℝ) 1) (fun x => x*D₁ x) := by
  apply support_concave
  have he (x : ℝ) (hx : 0 < x) : x*D₁ x = 2+(-2)*x := by
    rw [D₁, mul_sub, mul_div_cancel₀ _ hx.ne']
    ring
  intro y hy
  refine ⟨2,-2,he y hy.1,?_⟩
  intro x hx
  rcases hx.1.eq_or_lt with h|h
  · rw [← h]; norm_num
  · exact (he x h).le

theorem concave_two : ConcaveOn ℝ (Icc (0:ℝ) 1) (fun x => x*D₂ x) := by
  apply support_concave
  intro y hy
  obtain ⟨b,hb,he⟩ := D₂_min hy
  refine ⟨b,D₁ b-1,?_,?_⟩
  · rw [he, D₁, mul_sub, mul_add, mul_div_cancel₀ _ hy.1.ne']
    ring
  · intro x hx
    rcases hx.1.eq_or_lt with h|h
    · simpa [← h] using hb.1.le
    · rw [mul_comm (D₁ b-1)]
      exact step ⟨h,hx.2⟩ hb

theorem rect_step (hr : RectTest 4 p) (hv : v ∈ Ioc (0:ℝ) 1) (hL : L ∈ Ioc (0:ℝ) 1) :
    kernel p v ≤ 2*L+v*(D₂ L-1) := by
  obtain ⟨b,hb,he⟩ := D₂_min hL
  have hv0 := hv.1
  have hL0 := hL.1
  have hb0 := hb.1
  have hc := (hr.2 v hv).trans (rectCap_le_cost (by decide) hv hb)
  have hm := two_mean (by positivity : 0 ≤ 2*L/v) (by positivity : 0 ≤ b/L)
  rw [show 2*L/v*(b/L) = 2*b/v by field_simp, Real.sqrt_eq_rpow] at hm
  have hcost : rectCost 4 v b = 2*(2*b/v)^(1/(2:ℝ))+2/b-4 := by
    norm_num [rectCost]
  rw [hcost] at hc
  have hprice : heightFactor p v ≤ 2*L/v+(D₂ L-1) := by
    rw [he]
    linarith only [hc,hm]
  have hk : kernel p v = v*heightFactor p v := by
    rw [kernel, heightFactor, ← mul_assoc v, mul_div_cancel₀ _ hv0.ne']
  rw [hk]
  refine (mul_le_mul_of_nonneg_left hprice hv0.le).trans_eq ?_
  rw [mul_add, mul_div_cancel₀ _ hv0.ne']

end JointEntropy.Grid.Quart
