/-
SPDX-License-Identifier: Apache-2.0
Uniform bounded-remainder theorem for rational quadratic centers. The count
of contributing classes is an integer even without a coprimality condition.
-/
import RadiusDisjoint

open Finset Filter
noncomputable section
namespace RadiusPhase

variable {β L : ℝ} {P Q : ℕ} {R : ℕ → ℝ} {keep : Prop}

def slack (β L : ℝ) := ⌈√(L/β)⌉₊

theorem slack_spec (bp : 0 < β) (lp : 0 < L) : L ≤ β*(slack β L:ℝ)^2 := by
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.le_ceil (√(L/β))) 2
  rw [Real.sq_sqrt (div_pos lp bp).le] at h
  exact (div_le_iff₀' bp).mp h

theorem per_class (bp : 0 < β) (lp : 0 < L) (q : 0 < Q) (rat : β*Q = P)
    {X Y : ℝ} (hx : 0 ≤ X) (xy : X ≤ Y)
    {c : ℕ × ℕ} (hc : c ∈ classes β L Q keep) :
    |amount (trace P Q c) X Y - (√Y-√X)/(Q*√β)| ≤ ((c.1+slack β L : ℕ):ℝ) + 2 := by
  obtain ⟨_,p,k⟩ := (class_iff bp lp).mp hc
  have a : 0 < (Q:ℝ)*√β := by positivity
  have sp : Spaced (valAt P Q c) (Q*√β) (c.1+slack β L) := by
    refine quadratic_spacing bp q p.le (k.le.trans (slack_spec bp lp)) ?_
    intro t
    rw [formula rat,idx]
    push_cast
    rfl
  have h := count_lower (good:=fun _ => True) (T:=0) a hx xy
    (strict_valAt bp q rat c).injective sp (fun _ _ => trivial)
  rw [Nat.cast_zero,zero_add] at h
  have u := count_upper a hx xy sp (fun _ => True)
  unfold trace
  rw [abs_le]
  constructor <;> linarith only [h,u]

def coefficient (β L : ℝ) (Q : ℕ) (keep : Prop) :=
  (#(classes β L Q keep):ℝ) / (Q*√β)

/-- All sufficiently far windows at once. The remainder bound is independent
    of X,Y. No restriction L < 1 and no reduced-fraction premise. -/
theorem exact_count (bp : 0 < β) (lp : 0 < L) (q : 0 < Q) (rat : β*Q = P)
    (ex : Expansion β L R) (endpt : Settles β L R keep) :
    ∃ X₀ C : ℝ, 0 ≤ X₀ ∧ 0 ≤ C ∧ ∀ X Y : ℝ, X₀ ≤ X → X ≤ Y →
      |amount (HitClosed β R) X Y - coefficient β L Q keep * (√Y-√X)| ≤ C := by
  obtain ⟨X₀,p,s⟩ := sum_classes bp lp q rat ex endpt
  let A := classes β L Q keep
  let w := fun c : ℕ × ℕ => ((c.1+slack β L:ℕ):ℝ)+2
  refine ⟨X₀,∑ c ∈ A, w c,p,sum_nonneg (fun _ _ => by unfold w; positivity),?_⟩
  intro X Y hx xy
  have e : coefficient β L Q keep * (√Y-√X) = ∑ _ ∈ A, (√Y-√X)/(Q*√β) := by
    rw [sum_const,nsmul_eq_mul,coefficient]
    unfold A
    ring
  rw [s X Y hx xy,e,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun c hc => per_class bp lp q rat (p.trans hx) xy hc)

/-- On the radius interval the coefficient is a positive rational multiple
    of 1/√β, with an explicit lower bound from a single class. -/
theorem rate (q : 0 < Q) (rat : β * Q = P)
    (l : 1/10 < β) (h : β < 1/8) (above : envelope β < L) (keep : Prop) :
    1 / (Q*√β) ≤ coefficient β L Q keep ∧
    ∃ r : ℚ, 0 < r ∧ coefficient β L Q keep = (r:ℝ) / √β := by
  have bp : 0 < β := by linarith only [l]
  have c := classes_positive q rat l h above keep
  refine ⟨div_le_div_of_nonneg_right (Nat.one_le_cast.mpr c) (by positivity),
    (#(classes β L Q keep):ℚ)/Q,div_pos (Nat.cast_pos.mpr c) (Nat.cast_pos.mpr q),?_⟩
  push_cast
  rw [div_div]
  rfl

/-- Direct β=κ⁻² specialization for the two integer thresholds.
    The tie convention is determined only by the eventual side of the remainder. -/
theorem kappa_count {κ : ℝ} (kp : 0 < κ) (bk : β = 1/κ^2)
    (q : 0 < Q) (rat : β*Q = P) (l : 1/10 < β) (h : β < 1/8)
    (above : 11/8-10*β < L) (ex : Expansion β L R) (endpt : Settles β L R keep) :
    ∃ r : ℚ, 0 < r ∧ ∃ X₀ C : ℝ, 0 ≤ X₀ ∧ 0 ≤ C ∧
      ∀ X Y : ℝ, X₀ ≤ X → X ≤ Y →
      |amount (HitClosed β R) X Y - κ*(r:ℝ)*(√Y-√X)| ≤ C := by
  have e := (below_original β).trans above
  have bw := seed_window l h e
  obtain ⟨r,pr,eq⟩ := (rate q rat l h e keep).2
  have u : √β = κ⁻¹ := by rw [bk,one_div,← inv_pow,Real.sqrt_sq (inv_pos.mpr kp).le]
  have v : coefficient β L Q keep = κ*(r:ℝ) := by rw [eq,u,div_inv_eq_mul,mul_comm]
  have w := exact_count (by linarith only [l] : 0 < β) (bw.1.trans bw.2) q rat ex endpt
  rw [v] at w
  exact ⟨r,pr,w⟩

end RadiusPhase
