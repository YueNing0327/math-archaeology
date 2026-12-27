import JointEntropy.QuartTransition
import JointEntropy.QuartLift
import JointEntropy.QuartLast
import JointEntropy.QuartNormal
noncomputable section
open Set Real Teichmuller
namespace JointEntropy.Grid.Pent
open Quart
variable {p v L q : ℝ}
def D₃ (v : ℝ) := if v ≤ 1/4 then 3*(2/v)^(1/(3:ℝ))-4 else 2*√(1/v)-2
def pi₃ {d m : ℕ} := @pi₀ d m D₃

theorem cube {x : ℝ} (hx : 0 < x) : (x ^ (1/(3:ℝ)))^3 = x := by
  rw [← Real.rpow_mul_natCast hx.le]; norm_num

private theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y*(log x-log y) ≤ x-y := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  exact (mul_le_mul_of_nonneg_left h hy.le).trans_eq (by rw [mul_sub,mul_div_cancel₀ _ hy.ne',mul_one])

theorem mean3 {a b c x : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x)
    (he : a*b*c=x^3) : 3*x ≤ a+b+c := by
  have h := congrArg log he
  rw [log_mul (by positivity) hc.ne',log_mul ha.ne' hb.ne',log_pow] at h
  norm_num at h
  linarith only [congrArg (fun z => x*z) h,tangent ha hx,tangent hb hx,tangent hc hx]

theorem step3 (hv : v ∈ Ioc (0:ℝ) 1) (hL : L ∈ Ioc (0:ℝ) 1) :
    v*D₃ v ≤ L + v*(D₂ L-1) := by
  have hv0 := hv.1
  have hL0 := hL.1
  obtain ⟨b,hb,he⟩ := D₂_min hL
  have hb0 := hb.1
  suffices h : D₃ v ≤ L/v + (D₂ L-1) by
    exact (mul_le_mul_of_nonneg_left h hv0.le).trans_eq (by rw [mul_add,mul_div_cancel₀ _ hv0.ne'])
  rw [he,D₃]
  split
  · have h := mean3 (show 0 < L/v by positivity) (show 0 < b/L by positivity)
      (show 0 < 2/b by positivity) (show 0 < (2/v)^(1/(3:ℝ)) by positivity)
      (by rw [cube (by positivity)]; field_simp)
    linarith only [h]
  · rename_i h
    let x := √(1/v)
    have hx : 0 < x := by unfold x; positivity
    have hx2 : x ≤ 2 := by
      rw [show x = √(1/v) from rfl, Real.sqrt_le_iff]; exact ⟨by norm_num,
        (div_le_iff₀ hv0).mpr (by linarith only [h])⟩
    have ht : log (L/v)+log (b/L) = log b + 2*log x := by
      rw [← log_mul (by positivity) (by positivity), show L/v*(b/L) = b*(1/v) by field_simp,
        log_mul hb0.ne' (by positivity),show x = √(1/v) from rfl,log_sqrt (by positivity)]
      ring
    have ht' := tangent hb0 zero_lt_one
    rw [log_one] at ht'
    have hu := tangent (show 0 < 2/b by positivity) (by norm_num : (0:ℝ)<2)
    rw [log_div (by norm_num) hb0.ne'] at hu
    change 2*x-2 ≤ _
    linarith only [congrArg (fun z => x*z) ht,tangent (show 0 < L/v by positivity) hx,
      tangent (show 0 < b/L by positivity) hx,hu,mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr hx2) (show log b ≤ 0 by linarith only [ht',hb.2])]

theorem min3 (hv : v ∈ Ioc (0:ℝ) 1) :
    ∃ t ∈ Ioc (0:ℝ) 1, D₃ v = t/v + D₂ t - 1 := by
  have hv0 := hv.1
  have claim {x b : ℝ} (hx : 0 < x) (hb : b ∈ Ioc (0:ℝ) 1)
      (he : v*x*x=b) (ht : v*x ≤ 1) (hc : D₃ v = 2*x+2/b-4) :
      ∃ t ∈ Ioc (0:ℝ) 1, D₃ v = t/v + D₂ t - 1 := by
    have h : v*x ∈ Ioc (0:ℝ) 1 := ⟨by positivity,ht⟩
    refine ⟨v*x,h,?_⟩
    rw [mul_div_cancel_left₀ _ hv0.ne']
    apply le_antisymm
    · apply le_of_mul_le_mul_left _ hv0
      linarith only [step3 hv h]
    · have hh := step h hb
      rw [D₁,← he] at hh
      apply le_of_mul_le_mul_left _ h.1
      rw [hc,← he]
      linarith only [hh]
  by_cases h : v ≤ 1/4
  · let x := (2/v)^(1/(3:ℝ))
    have hx : 0 < x := by unfold x; positivity
    have he : x^3 = 2/v := cube (by positivity)
    have ht : 2 ≤ x := by
      apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) hx.le
      rw [he,le_div_iff₀ hv0]; linarith only [h]
    have hb : v*x*x = 2/x := by rw [eq_div_iff hx.ne']; linarith only [(eq_div_iff hv0.ne').mp he]
    refine claim hx ⟨by positivity,(div_le_one hx).mpr ht⟩ hb ?_ ?_
    · linarith only [mul_le_mul_of_nonneg_left ht (mul_pos hv0 hx).le,hb,
        (show 2/x ≤ 1 from (div_le_one hx).mpr ht)]
    · rw [D₃,ite_eq_left h,show 2/(2/x)=x by field_simp]
      unfold x; ring
  · let x := √(1/v)
    have hx : 0 < x := by unfold x; positivity
    have he : v*x*x = 1 := by
      rw [mul_assoc,← sq,show x^2=1/v from sq_sqrt (by positivity),mul_div_cancel₀ _ hv0.ne']
    refine claim hx ⟨zero_lt_one,le_rfl⟩ he ?_ ?_
    · have hx1 : 1 ≤ x := by
        unfold x; rw [le_sqrt' zero_lt_one,one_pow]; exact (one_le_div hv0).mpr hv.2
      linarith only [mul_le_mul_of_nonneg_left hx1 (mul_pos hv0 hx).le,he]
    · rw [D₃,ite_eq_right h]; unfold x; ring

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


theorem concave_three : ConcaveOn ℝ (Icc (0:ℝ) 1) (fun x => x*D₃ x) := by
  apply support_concave
  intro y hy
  obtain ⟨b,hb,he⟩ := min3 hy
  refine ⟨b,D₂ b-1,?_,?_⟩
  · rw [he,mul_sub,mul_add,mul_div_cancel₀ _ hy.1.ne']; ring
  · intro x hx
    rcases hx.1.eq_or_lt with h|h
    · simpa [← h] using hb.1.le
    · rw [mul_comm (D₂ b-1)]
      exact step3 ⟨h,hx.2⟩ hb

theorem rect3 (hr : RectTest 5 p) (hv : v ∈ Ioc (0:ℝ) 1) (hL : L ∈ Ioc (0:ℝ) 1) :
    kernel p v ≤ 2*L+v*(D₃ L-1) := by
  obtain ⟨t,ht,he⟩ := min3 hL
  obtain ⟨b,hb,he'⟩ := D₂_min ht
  have hv0 := hv.1
  have hL0 := hL.1
  have ht0 := ht.1
  have hb0 := hb.1
  have hc := (hr.2 v hv).trans (rectCap_le_cost (by decide) hv hb)
  have hm := mean3 (show 0 < 2*L/v by positivity) (show 0 < t/L by positivity)
    (show 0 < b/t by positivity) (show 0 < (2*b/v)^(1/(3:ℝ)) by positivity)
    (by rw [cube (by positivity)]; field_simp)
  have hcost : rectCost 5 v b = 3*(2*b/v)^(1/(3:ℝ))+2/b-5 := by norm_num [rectCost]
  rw [hcost] at hc
  have hprice : heightFactor p v ≤ 2*L/v+(D₃ L-1) := by
    rw [he,he']; linarith only [hc,hm]
  have hk : kernel p v = v*heightFactor p v := by
    rw [kernel,heightFactor,← mul_assoc v,mul_div_cancel₀ _ hv0.ne']
  rw [hk]
  exact (mul_le_mul_of_nonneg_left hprice hv0.le).trans_eq (by rw [mul_add,mul_div_cancel₀ _ hv0.ne'])

end JointEntropy.Grid.Pent
