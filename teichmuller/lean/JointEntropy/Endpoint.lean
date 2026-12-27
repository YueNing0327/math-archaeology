import JointEntropy.Share
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp

/-! Strengthened endpoint increment at the end of ten.md. -/
noncomputable section
open Set
namespace JointEntropy

/-- Bring two numbers inward without changing their sum. -/
theorem convex_pair {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici 0) f)
    {x y u v : ℝ} (hx : 0 ≤ x) (hu : x ≤ u) (hv : x ≤ v) (hs : u+v = x+y) :
    f u + f v ≤ f x + f y := by
  have hxy : x ≤ y := by linarith
  rcases hxy.eq_or_lt with h | h
  · have h₁ : u = x := by linarith
    have h₂ : v = y := by linarith
    rw [h₁, h₂]
  let a := (v-x)/(y-x)
  let b := (u-x)/(y-x)
  have hp := sub_pos.mpr h
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hv) hp.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hu) hp.le
  have hab : a+b = 1 := by
    unfold a b
    rw [← add_div, div_eq_iff hp.ne']
    linarith
  have hbu : b*(y-x) = u-x := div_mul_cancel₀ _ hp.ne'
  have hau : a*x+b*y = u := by linarith only [hbu, congrArg (· * x) hab]
  have hav : b*x+a*y = v := by linarith only [hau, hs, congrArg (· * (x+y)) hab]
  have h₁ := hf.2 (mem_Ici.mpr hx) (mem_Ici.mpr (hx.trans hxy)) ha hb hab
  have h₂ := hf.2 (mem_Ici.mpr hx) (mem_Ici.mpr (hx.trans hxy)) hb ha
    (by linarith only [hab])
  simp only [smul_eq_mul, hau, hav] at h₁ h₂
  linarith only [h₁, h₂, congrArg (· * (f x + f y)) hab]

/-- The power budget x+y-1 suffices for the share α of z. -/
theorem concave_share {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f)
    (hm : MonotoneOn f (Ici 0)) {x y z α : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 0 ≤ z) (hα : α ∈ Icc (0:ℝ) 1) (hshare : α*z ≤ x+y-1) :
    f 1 + (α*f z + (1-α)*f 0) ≤ f x + f y := by
  have h := convex_pair hf.neg zero_le_one hx hy (y := x+y-1) (by ring)
  simp only [Pi.neg_apply] at h
  have hcz := hf.2 (mem_Ici.mpr hz) (mem_Ici.mpr le_rfl) hα.1
    (sub_nonneg.mpr hα.2) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero] at hcz
  have haz := mul_nonneg hα.1 hz
  linarith only [h, hcz, hm haz (haz.trans hshare) hshare]

/-- Strengthened ten.md (1). Here A ≥ 0 suffices; the comparison
with A₀+2 matters only in certifying hshare. -/
theorem endpoint_increment {w : ℝ → ℝ} {p A₀ A α l g v : ℝ}
    (hp : 1 ≤ p) (hA₀ : 1 ≤ A₀) (hA : 0 ≤ A) (hα : α ∈ Icc (0:ℝ) 1)
    (hshare : α*A^p ≤ (A₀+2)^p + A₀^p - 1)
    (hv : 0 ≤ v) (hl : v ≤ l/2) (hg : A₀*v ≤ g)
    (hmono : MonotoneOn w (Ici 0)) (hconv : ConvexOn ℝ (Ici 0) w)
    (hconc : ConcaveOn ℝ (Ici 0) (fun t : ℝ => w (v*t^(1/p)))) :
    w (l-v) + α*w (A*v) + (1-α)*w 0 ≤ w (l+g) + w g := by
  have hp0 := zero_lt_one.trans_le hp
  have hr : 0 < 1/p := by positivity
  have hA₀' := zero_le_one.trans hA₀
  have hv₀ := mul_nonneg hA₀' hv
  have h₁ := convex_pair hconv hv (show v ≤ l-v by linarith)
    (show v ≤ (A₀+2)*v by linarith only [hv₀, hv]) (y := l+A₀*v) (by ring)
  have hm : MonotoneOn (fun t : ℝ => w (v*t^(1/p))) (Ici 0) := by
    intro x hx y hy h
    exact hmono (mul_nonneg hv (Real.rpow_nonneg hx _)) (mul_nonneg hv (Real.rpow_nonneg hy _))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx h hr.le) hv)
  have h₂ := concave_share hconc hm
    (Real.one_le_rpow (by linarith : 1 ≤ A₀+2) hp0.le)
    (Real.one_le_rpow hA₀ hp0.le) (Real.rpow_nonneg hA _) hα hshare
  have hs {x : ℝ} (hx : 0 ≤ x) : v*(x^p)^(1/p) = x*v := by
    rw [one_div, Real.rpow_rpow_inv hx hp0.ne', mul_comm]
  simp only [Real.one_rpow, Real.zero_rpow hr.ne', mul_one, mul_zero, hs hA, hs hA₀',
    hs (show 0 ≤ A₀+2 by linarith)] at h₂
  have h₃ := hmono hv₀ (hv₀.trans hg) hg
  have h₄ := hmono (show l + A₀*v ∈ Ici (0:ℝ) from add_nonneg (by linarith) hv₀)
    (show l + g ∈ Ici (0:ℝ) from add_nonneg (by linarith) (hv₀.trans hg))
    (by linarith)
  linarith only [h₁, h₂, h₃, h₄]

/-- Root-sum price with the other coordinates fixed. -/
def endpointWeight (p c Y x : ℝ) := (c*x^p + Y)^(1/p)

variable {p c Y : ℝ}

theorem endpointWeight_mono (hp : 1 ≤ p) (hc : 0 ≤ c) (hY : 0 ≤ Y) :
    MonotoneOn (endpointWeight p c Y) (Ici 0) := by
  intro x hx y _ hxy
  have hp₀ := zero_le_one.trans hp
  exact Real.rpow_le_rpow (add_nonneg (mul_nonneg hc (Real.rpow_nonneg hx _)) hY)
    (add_le_add_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy hp₀) hc) _)
    (div_nonneg zero_le_one hp₀)

/-- Two-coordinate Minkowski; this covers c=0, Y=0 without derivatives. -/
theorem endpointWeight_convex (hp : 1 ≤ p) (hc : 0 ≤ c) (hY : 0 ≤ Y) :
    ConvexOn ℝ (Ici 0) (endpointWeight p c Y) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have hp₀ := zero_lt_one.trans_le hp
  let F := fun (d z : ℝ) (i : Bool) => if i then d * (c^(1/p) * z) else d * Y^(1/p)
  have hpos (d z : ℝ) (hd : 0 ≤ d) (hz : 0 ≤ z) (i : Bool) (_ : i ∈ Finset.univ) :
      0 ≤ F d z i := by
    unfold F
    split <;> positivity
  have heval (d z : ℝ) (hd : 0 ≤ d) (hz : 0 ≤ z) :
      (∑ i : Bool, F d z i ^ p) ^ (1/p) = d * endpointWeight p c Y z := by
    simp only [Fintype.sum_bool, F, Bool.false_eq_true, ite_false, ite_true]
    have hz' : 0 ≤ c^(1/p)*z := by positivity
    rw [Real.mul_rpow hd hz', Real.mul_rpow hd (Real.rpow_nonneg hY _),
      ← mul_add, Real.mul_rpow (Real.rpow_nonneg hd _) (by positivity),
      Real.mul_rpow (Real.rpow_nonneg hc _) hz, one_div, Real.rpow_inv_rpow hc hp₀.ne',
      Real.rpow_inv_rpow hY hp₀.ne', Real.rpow_rpow_inv hd hp₀.ne']
    simp only [endpointWeight, one_div]
  have h := Real.Lp_add_le_of_nonneg Finset.univ hp (hpos _ _ ha hx) (hpos _ _ hb hy)
  have heq (i : Bool) : F a x i + F b y i = F 1 (a*x+b*y) i := by
    cases i
    · simp [F, ← add_mul, hab]
    · simp [F]; ring
  simp_rw [heq, heval a x ha hx, heval b y hb hy, heval 1 _ zero_le_one
    (show 0 ≤ a*x+b*y by positivity), one_mul] at h
  exact h

theorem endpointWeight_concave_power (hp : 1 ≤ p) (hc : 0 ≤ c) (hY : 0 ≤ Y)
    {v : ℝ} (hv : 0 ≤ v) :
    ConcaveOn ℝ (Ici 0) (fun t : ℝ => endpointWeight p c Y (v*t^(1/p))) := by
  have hp₀ := zero_lt_one.trans_le hp
  have heq (t : ℝ) (ht : 0 ≤ t) :
      endpointWeight p c Y (v*t^(1/p)) = (c*(v^p*t)+Y)^(1/p) := by
    rw [endpointWeight, Real.mul_rpow hv (Real.rpow_nonneg ht _), one_div,
      Real.rpow_inv_rpow ht hp₀.ne']
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  simp only [smul_eq_mul]
  rw [heq x hx, heq y hy, heq _ (by positivity)]
  have h := (Real.concaveOn_rpow (by positivity : 0 ≤ 1/p)
    ((div_le_iff₀ hp₀).mpr (by simpa using hp))).2
    (show c*(v^p*x)+Y ∈ Ici (0:ℝ) from by apply mem_Ici.mpr; positivity)
    (show c*(v^p*y)+Y ∈ Ici (0:ℝ) from by apply mem_Ici.mpr; positivity)
    ha hb hab
  simp only [smul_eq_mul] at h
  rw [show c*(v^p*(a*x+b*y))+Y = a*(c*(v^p*x)+Y)+b*(c*(v^p*y)+Y) by
    linarith only [congrArg (· * Y) hab]]
  exact h

/-- The physical payment from ten.md, including the sharpened share. -/
theorem endpoint_payment {A₀ A α l g v : ℝ}
    (hp : 1 ≤ p) (hc : 0 ≤ c) (hY : 0 ≤ Y)
    (hA₀ : 1 ≤ A₀) (hA : 0 ≤ A) (hα : α ∈ Icc (0:ℝ) 1)
    (hshare : α*A^p ≤ (A₀+2)^p + A₀^p - 1)
    (hv : 0 ≤ v) (hl : v ≤ l/2) (hg : A₀*v ≤ g) :
    let w := endpointWeight p c Y
    w (l-v) + α*w (A*v) + (1-α)*w 0 ≤ w (l+g) + w g :=
  endpoint_increment hp hA₀ hA hα hshare hv hl hg (endpointWeight_mono hp hc hY)
    (endpointWeight_convex hp hc hY) (endpointWeight_concave_power hp hc hY hv)

/-- seven-next §1: A = 11.14 and α = 0.70. The share is proved for the
whole real exponent interval, not just the endpoint of a rational mesh. -/
theorem seven_endpoint_payment {l g v : ℝ}
    (hp : p ∈ Icc (7.140:ℝ) 7.141) (hc : 0 ≤ c) (hY : 0 ≤ Y)
    (hv : 0 ≤ v) (hl : v ≤ l/2) (hg : 12 * Real.log 2 * v ≤ g) :
    let w := endpointWeight p c Y
    w (l-v) + 0.70*w (11.14*v) + (1-0.70)*w 0 ≤ w (l+g) + w g := by
  obtain ⟨hA₀, _, hshare⟩ := seven_share hp
  exact endpoint_payment (by linarith only [hp.1]) hc hY hA₀ (by norm_num) (by norm_num)
    hshare hv hl hg

end JointEntropy

