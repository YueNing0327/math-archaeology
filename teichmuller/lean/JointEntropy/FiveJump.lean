import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FieldSimp

/-!
# The jump credit on one fixed four-cycle (packing/five.md §§2–3)

The four free vertices are cyclically ordered. Each jump has already been
assigned its own triangle by the fixed-normal decomposition. No uniqueness
claim about arbitrary forced cycles is needed or used here.
-/

noncomputable section
namespace JointEntropy.Five
open Set

/-- Residual angle demand per unit of the required cycle, formula (3). -/
def forwardNeed (Q U qhat : ℝ) : ℝ := max 0 (qhat - (Q-U)) / U

theorem forwardNeed_bounds {Q U qhat : ℝ} (hU : 0 < U) (hQ : U ≤ Q)
    (hhat : qhat ∈ Icc 0 Q) :
    0 ≤ forwardNeed Q U qhat ∧ forwardNeed Q U qhat ≤ qhat / Q ∧ qhat / Q ≤ 1 := by
  have hQ0 := hU.trans_le hQ
  unfold forwardNeed
  refine ⟨div_nonneg (le_max_left _ _) hU.le, ?_, (div_le_one hQ0).mpr hhat.2⟩
  rw [div_le_iff₀ hU, max_le_iff]
  refine ⟨mul_nonneg (div_nonneg hhat.1 hQ0.le) hU.le, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hQ0]
  linarith only [mul_nonneg (sub_nonneg.mpr hhat.2) (sub_nonneg.mpr hQ)]

/-- The exact split before replacing the non-cycle deduction by its upper bound. -/
theorem forwardNeed_split {Q U qhat : ℝ} (hU : 0 < U) :
    min qhat (Q-U) + U * forwardNeed Q U qhat = qhat := by
  rw [forwardNeed, mul_div_cancel₀ _ hU.ne']
  rcases le_total qhat (Q-U) with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), add_zero]
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    ring

theorem forwardNeed_charge {Q U qhat M T : ℝ} (hU : 0 < U) (hT : 0 ≤ T) :
    (Q-U)*(M-T) + U*(M-forwardNeed Q U qhat*T) ≤ Q*M - qhat*T := by
  have h := mul_le_mul_of_nonneg_right (min_le_right qhat (Q-U)) hT
  linarith only [h, congrArg (· * T) (forwardNeed_split (Q := Q) (qhat := qhat) hU)]

/-- Undiscounted price paid at an empty point, at occupancy fraction v. -/
def angle (p v : ℝ) := (1-1/p)*(1-(1-v)^p)

theorem triangle_multiplier : (1:ℝ)-1/13.1 = 121/131 ∧
    (1.032:ℝ)*0.894 < 121/131 := by norm_num

/-- The auxiliary exponent changes the angle comparison, not the row price. -/
theorem triangle_angle {p v : ℝ} (hp : p ∈ Ioc (1:ℝ) 9.411)
    (hv : v ∈ Icc (0:ℝ) 1) : 1.032 * angle p v ≤ angle 13.1 v := by
  have hp0 := zero_lt_one.trans hp.1
  have hγ : 1 - 1/p ≤ 0.894 := by
    linarith only [one_div_le_one_div_of_le hp0 hp.2]
  have h₁ : 1.032 * (1 - 1/p) ≤ 1 - 1/13.1 := by
    linarith only [hγ, triangle_multiplier.1, triangle_multiplier.2]
  have h₀ := sub_nonneg.mpr hv.2
  have hle := sub_le_self (1:ℝ) hv.1
  unfold angle
  rw [← mul_assoc]
  exact mul_le_mul h₁ (sub_le_sub_left
    (Real.rpow_le_rpow_of_exponent_ge' h₀ hle hp0.le (by linarith only [hp.2] : p ≤ 13.1)) 1)
    (sub_nonneg.mpr (Real.rpow_le_one h₀ hle hp0.le)) (by norm_num)

/-- The same price comparison for a discounted integrand below the raw one. -/
theorem triangle_discount {p v D : ℝ} (hp : p ∈ Ioc (1:ℝ) 9.411)
    (hv : v ∈ Icc (0:ℝ) 1) (hD : D ≤ angle p v) : 1.032 * D ≤ angle 13.1 v :=
  (mul_le_mul_of_nonneg_left hD (by norm_num : (0:ℝ) ≤ 1.032)).trans (triangle_angle hp hv)

/-- Each triangle i → i+2 → i-1 → i assigns only its final edge a surplus.
T is indexed by the source of a forward edge; D is the jump angle. -/
theorem triangle_transfer {J W D T : Fin 4 → ℝ} {V : ℝ}
    (hJ : ∀ i, 0 ≤ J i) (hD : ∀ i, 0 ≤ D i) (hT : ∀ i, 0 ≤ T i)
    (htri : ∀ i, 3*V + 1.032 * (D i + T (i+2) + T (i-1)) ≤ W i) :
    (∑ i, J i * (3*V + D i + T (i+2) + T (i-1))) +
      (∑ i, 0.032 * J (i+1) * T i) ≤ ∑ i, J i * W i := by
  have hre : (∑ i, 0.032 * J (i+1) * T i) = ∑ i, 0.032 * J i * T (i-1) := by
    simpa only [Equiv.coe_addRight, add_sub_cancel_right] using
      Equiv.sum_comp (Equiv.addRight (1 : Fin 4)) (fun i => 0.032 * J i * T (i-1))
  rw [hre, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_right_comm (0.032:ℝ), mul_comm _ (J i), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hJ i)
  linarith only [htri i, hD i, hT (i+2)]

/-- Target-indexed version used in the four-point packing. Here D i still
denotes the jump from i, but T i denotes the **incoming** angle at i. -/
theorem triangle_transfer_target {J W D T : Fin 4 → ℝ} {V : ℝ}
    (hJ : ∀ i, 0 ≤ J i) (hD : ∀ i, 0 ≤ D i) (hT : ∀ i, 0 ≤ T i)
    (htri : ∀ i, 3*V + 1.032 * (D i + T (i+3) + T i) ≤ W i) :
    (∑ i, J i * (3*V + D i + T (i+3) + T i)) +
      (∑ i, 0.032 * J i * T i) ≤ ∑ i, J i * W i := by
  have hsum : (∑ i, 0.032 * J (i+1) * T (i+1)) = ∑ i, 0.032 * J i * T i :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin 4)) (fun i => 0.032 * J i * T i)
  have he (i : Fin 4) : i+2+1 = i+3 := by rw [add_assoc]; rfl
  simpa only [hsum, he, sub_add_cancel] using
    triangle_transfer (T := fun i => T (i+1)) (V := V) (W := W) hJ hD
      (fun i => hT (i+1)) (by simpa only [he, sub_add_cancel] using htri)

/-- In (5), C and D are respectively the forward and jump wall functionals;
Z is the integrated virtual-base price. The index ranges over all test sets. -/
structure Walls (α : Type*) where
  Q : ℝ
  U : ℝ
  J : ℝ
  C : α → ℝ
  D : α → ℝ
  Z : α → ℝ
  Upos : 0 < U
  Ule : U ≤ Q
  Jnonneg : 0 ≤ J
  Cnonneg : ∀ e, 0 ≤ C e
  Dnonneg : ∀ e, 0 ≤ D e
  full : ∀ e, Q * C e + J * D e ≤ Z e

namespace Walls
variable {α : Type*} (w : Walls α)

/-- The set of all simultaneous prices avoids dividing by Z(e) when it is zero. -/
def prices (β : ℝ) : Set ℝ := {m | 0 ≤ m ∧ ∀ e,
  (w.Q - (1-β)*w.U) * w.C e + w.J * w.D e ≤ m * w.Z e}

def actual (β : ℝ) : ℝ := sInf (w.prices β)

theorem full_price {β : ℝ} (hβ : β ∈ Icc (0:ℝ) 1) : 1 ∈ w.prices β := by
  refine ⟨zero_le_one, fun e => ?_⟩
  linarith only [w.full e,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hβ.2) w.Upos.le) (w.Cnonneg e)]

theorem actual_least {β : ℝ} (hβ : β ∈ Icc (0:ℝ) 1) : IsLeast (w.prices β) (w.actual β) := by
  have hclosed : IsClosed (w.prices β) := by
    have he : w.prices β = Ici 0 ∩ ⋂ e, {m : ℝ |
        (w.Q - (1-β)*w.U) * w.C e + w.J * w.D e ≤ m * w.Z e} := by
      ext m
      simp only [prices, mem_ofPred_eq, mem_inter_iff, mem_Ici, mem_iInter]
    rw [he]
    exact isClosed_Ici.inter (isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id'.mul continuous_const))
  exact hclosed.isLeast_csInf ⟨1, w.full_price hβ⟩ ⟨0, fun _ hm => hm.1⟩

theorem actual_mem {β : ℝ} (hβ : β ∈ Icc (0:ℝ) 1) : w.actual β ∈ Icc (0:ℝ) 1 :=
  ⟨(w.actual_least hβ).1.1, (w.actual_least hβ).2 (w.full_price hβ)⟩

theorem actual_convex : ConvexOn ℝ (Icc (0:ℝ) 1) w.actual := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  apply (w.actual_least ((convex_Icc (0:ℝ) 1) hx hy ha hb hab)).2
  simp only [smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha (w.actual_mem hx).1)
    (mul_nonneg hb (w.actual_mem hy).1), fun e => ?_⟩
  linarith only [mul_le_mul_of_nonneg_left ((w.actual_least hx).1.2 e) ha,
    mul_le_mul_of_nonneg_left ((w.actual_least hy).1.2 e) hb,
    congrArg (· * ((w.Q-w.U)*w.C e + w.J*w.D e)) hab]

private theorem actual_sub {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    w.actual x - w.actual y ≤ |x-y| := by
  rw [sub_le_iff_le_add]
  refine (w.actual_least hx).2 ⟨add_nonneg (abs_nonneg _) (w.actual_mem hy).1, fun e => ?_⟩
  have hcap : w.U * w.C e ≤ w.Z e := by
    linarith only [w.full e, mul_nonneg w.Jnonneg (w.Dnonneg e),
      mul_le_mul_of_nonneg_right w.Ule (w.Cnonneg e)]
  have hs := mul_le_mul (le_abs_self (x-y)) hcap
    (mul_nonneg w.Upos.le (w.Cnonneg e)) (abs_nonneg _)
  linarith only [hs, (w.actual_least hy).1.2 e]

theorem actual_lipschitz : LipschitzOnWith 1 w.actual (Icc (0:ℝ) 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  have h := w.actual_sub hy hx
  rw [abs_sub_comm] at h
  exact abs_le.mpr ⟨by linarith only [h], w.actual_sub hx hy⟩

/-- Mixing the whole-price estimate with the β-price estimate changes only
the forward wall's coefficient. In particular the term J * D is kept in full. -/
theorem actual_le_mix {β M : ℝ} (hβ : β ∈ Icc (0:ℝ) 1) (hM : 0 ≤ M)
    (hcap : ∀ e, β*w.Q*w.C e + w.J*w.D e ≤ M*w.Z e) :
    w.actual β ≤ 1 - w.U/w.Q + (w.U/w.Q)*M := by
  have hQ := w.Upos.trans_le w.Ule
  have ht := div_nonneg w.Upos.le hQ.le
  have ht' := sub_nonneg.mpr ((div_le_one hQ).mpr w.Ule)
  refine (w.actual_least hβ).2 ⟨add_nonneg ht' (mul_nonneg ht hM), fun e => ?_⟩
  have he := congrArg (· * ((1-β)*w.C e)) (div_mul_cancel₀ w.U hQ.ne')
  linarith only [he, mul_le_mul_of_nonneg_left (w.full e) ht',
    mul_le_mul_of_nonneg_left (hcap e) ht]

end Walls

/-- L_p(m) in (6); γ = 1 - 1/p. -/
def dualGain (γ m : ℝ) : ℝ := 2 * (1-((1+m)/2)^(1/γ))^γ

/-- One row of the incoming credit, including the predecessor triangle. -/
def rowCredit (γ c U J m : ℝ) : ℝ := c / (γ*U) * dualGain γ m + 0.032 * J / U

variable {γ : ℝ}

private theorem dual_base_nonneg (hγ : γ ∈ Ioc (0:ℝ) 1)
    {m : ℝ} (hm : m ∈ Icc (0:ℝ) 1) : 0 ≤ 1-((1+m)/2)^(1/γ) :=
  sub_nonneg.mpr (Real.rpow_le_one (by linarith only [hm.1])
    (by linarith only [hm.2]) (one_div_nonneg.mpr hγ.1.le))

theorem dualGain_nonneg (hγ : γ ∈ Ioc (0:ℝ) 1)
    {m : ℝ} (hm : m ∈ Icc (0:ℝ) 1) : 0 ≤ dualGain γ m :=
  mul_nonneg (by norm_num) (Real.rpow_nonneg (dual_base_nonneg hγ hm) _)

theorem dualGain_one (hγ : γ ∈ Ioc (0:ℝ) 1) : dualGain γ 1 = 0 := by
  simp only [dualGain, show (1+1:ℝ)/2 = 1 by norm_num, Real.one_rpow, sub_self,
    Real.zero_rpow hγ.1.ne', mul_zero]

theorem dualGain_antitone (hγ : γ ∈ Ioc (0:ℝ) 1) :
    AntitoneOn (dualGain γ) (Icc (0:ℝ) 1) := by
  intro x hx y hy hxy
  have hp := Real.rpow_le_rpow (by linarith only [hx.1] : (0:ℝ) ≤ (1+x)/2)
    (by linarith only [hxy] : (1+x)/2 ≤ (1+y)/2) (one_div_nonneg.mpr hγ.1.le)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (dual_base_nonneg hγ hy) (sub_le_sub_left hp 1) hγ.1.le)
    (by norm_num)

theorem dualGain_concave (hγ : γ ∈ Ioc (0:ℝ) 1) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (dualGain γ) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have h₀ := dual_base_nonneg hγ hx
  have h₁ := dual_base_nonneg hγ hy
  have hi := (convexOn_rpow ((one_le_div hγ.1).mpr hγ.2)).2
    (mem_Ici.mpr (show (0:ℝ) ≤ (1+x)/2 by linarith only [hx.1]))
    (mem_Ici.mpr (show (0:ℝ) ≤ (1+y)/2 by linarith only [hy.1])) ha hb hab
  have ho := (Real.concaveOn_rpow hγ.1.le hγ.2).2
    (mem_Ici.mpr h₀) (mem_Ici.mpr h₁) ha hb hab
  simp only [smul_eq_mul] at hi ho
  rw [show a*((1+x)/2) + b*((1+y)/2) = (1+(a*x+b*y))/2 by linarith only [hab]] at hi
  have hs := Real.rpow_le_rpow
    (add_nonneg (mul_nonneg ha h₀) (mul_nonneg hb h₁))
    (show _ ≤ 1 - ((1+(a*x+b*y))/2)^(1/γ) by linarith only [hi, hab]) hγ.1.le
  simp only [dualGain, smul_eq_mul]
  linarith only [ho, hs]

namespace Walls
variable {α : Type*} (w : Walls α) {c β M T k B : ℝ}

/-- Formula (6), as a function of the retained fraction of the forward wall. -/
def credit (γ c β : ℝ) := rowCredit γ c w.U w.J (w.actual β)

theorem credit_nonneg (hγ : γ ∈ Ioc (0:ℝ) 1) (hc : 0 ≤ c)
    (β : ℝ) (hβ : β ∈ Icc (0:ℝ) 1) : 0 ≤ w.credit γ c β :=
  add_nonneg (mul_nonneg (div_nonneg hc (mul_pos hγ.1 w.Upos).le)
    (dualGain_nonneg hγ (w.actual_mem hβ)))
    (div_nonneg (mul_nonneg (by norm_num) w.Jnonneg) w.Upos.le)

theorem credit_concave (hγ : γ ∈ Ioc (0:ℝ) 1) (hc : 0 ≤ c) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (w.credit γ c) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := (dualGain_concave hγ).2 (w.actual_mem hx) (w.actual_mem hy) ha hb hab
  have hm := dualGain_antitone hγ
    (w.actual_mem ((convex_Icc (0:ℝ) 1) hx hy ha hb hab))
    ((convex_Icc (0:ℝ) 1) (w.actual_mem hx) (w.actual_mem hy) ha hb hab)
    (w.actual_convex.2 hx hy ha hb hab)
  have ht := mul_le_mul_of_nonneg_left (h.trans hm) (div_nonneg hc (mul_pos hγ.1 w.Upos).le)
  simp only [credit, rowCredit, smul_eq_mul] at ht ⊢
  linarith only [ht, congrArg (· * (0.032*w.J/w.U)) hab]

theorem credit_continuous (hγ : γ ∈ Ioc (0:ℝ) 1) (c : ℝ) :
    ContinuousOn (w.credit γ c) (Icc (0:ℝ) 1) := by
  have hm := w.actual_lipschitz.continuousOn
  have hp := hγ.1
  unfold credit rowCredit dualGain
  fun_prop (disch := intros; positivity)

/-- The triangle branch is independent of any upper bound on M. -/
theorem triangle_only (hγ : γ ∈ Ioc (0:ℝ) 1) (hc : 0 ≤ c) (hβ : β ∈ Icc (0:ℝ) 1) :
    0.032 * w.J / w.Q ≤ w.credit γ c β := by
  have ht := div_le_div_of_nonneg_left
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.032) w.Jnonneg) w.Upos w.Ule
  exact ht.trans (le_add_of_nonneg_left
    (mul_nonneg (div_nonneg hc (mul_pos hγ.1 w.Upos).le)
      (dualGain_nonneg hγ (w.actual_mem hβ))))

/-- Only this second branch uses M ≤ 1. The forward wall is interpolated at
U/Q, whereas the full jump wall remains in the price in both tests. -/
theorem mixed_credit (hγ : γ ∈ Ioc (0:ℝ) 1) (hc : 0 ≤ c) (hβ : β ∈ Icc (0:ℝ) 1)
    (hM : M ∈ Icc (0:ℝ) 1)
    (hcap : ∀ e, β*w.Q*w.C e + w.J*w.D e ≤ M*w.Z e) :
    c / (γ*w.Q) * dualGain γ M + 0.032*w.J/w.Q ≤ w.credit γ c β := by
  have hu := w.Upos
  have hq := hu.trans_le w.Ule
  have ht := div_nonneg hu.le hq.le
  have ht' := sub_nonneg.mpr ((div_le_one hq).mpr w.Ule)
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hm := (convex_Icc (0:ℝ) 1) h1 hM ht' ht (sub_add_cancel _ _)
  have hl := (dualGain_concave hγ).2 h1 hM ht' ht (sub_add_cancel _ _)
  simp only [smul_eq_mul, mul_one, dualGain_one hγ, mul_zero, zero_add] at hm hl
  have he := hl.trans (dualGain_antitone hγ (w.actual_mem hβ) hm
    (w.actual_le_mix hβ hM.1 hcap))
  have hγ' := hγ.1
  have hs : c / (γ*w.Q) * dualGain γ M =
      c / (γ*w.U) * (w.U/w.Q * dualGain γ M) := by field_simp
  rw [hs]
  exact add_le_add (mul_le_mul_of_nonneg_left he (div_nonneg hc (mul_pos hγ' hu).le))
    (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) w.Jnonneg) hu w.Ule)

/-- The two tests of five-credit §1 in the original units of (7).
Here k is the positive relative jump price denoted w in the manuscript. -/
theorem credit_of_test (hγ : γ ∈ Ioc (0:ℝ) 1) (hc : 0 ≤ c)
    (hT : 0 < T) (hk : 0 < k) (hβ : β ∈ Icc (0:ℝ) 1)
    (htest :
      let q := w.Q / T
      let j := w.J / (k*T)
      let x := (c/T) / γ
      q*B ≤ 0.032*k*j ∨
        (M ∈ Icc (0:ℝ) 1 ∧ (∀ e, β*w.Q*w.C e + w.J*w.D e ≤ M*w.Z e) ∧
          q*B ≤ x*dualGain γ M + 0.032*k*j)) :
    B ≤ w.credit γ c β := by
  have hq := w.Upos.trans_le w.Ule
  have hγ' := hγ.1
  have hqT := div_pos hq hT
  dsimp only at htest
  rcases htest with h | ⟨hm, hcap, h⟩
  · refine le_trans ?_ (w.triangle_only hγ hc hβ)
    apply (mul_le_mul_iff_right₀ hqT).mp
    refine h.trans_eq ?_
    field_simp
  · refine le_trans ?_ (w.mixed_credit hγ hc hβ hm hcap)
    apply (mul_le_mul_iff_right₀ hqT).mp
    refine h.trans_eq ?_
    field_simp

end Walls

end JointEntropy.Five
