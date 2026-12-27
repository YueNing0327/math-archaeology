import JointEntropy.PentProjectionRowBill
import JointEntropy.PentProjectionPlane

noncomputable section
open Set MeasureTheory
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} {p x : ℝ}


open Real
open scoped Classical

def outside (opp badRow : Bool) (L s h : ℝ) : ℝ :=
  if opp then 0 else
    let Z := max L h
    0.36*h * (1 + if badRow then min (1.33+1.28*(s/Z)) (4+0.07*(s/Z))
      else if s ≤ Z then 0 else 1.33+1.28*(s/Z-1))

def inside (p : ℝ) (opp : Bool) (L r : ℝ) :=
  if opp then 0 else 0.36*((L-r)/r)*ω p (r/L)

def liquid (p : ℝ) (opp : Bool) (L r : ℝ) :=
  (if opp then 0.6 else 1)*log (L/r) - inside p opp L r

def core (opp : Bool) (L s h : ℝ) :=
  ξ ((L+h)/s) + lift 1 L + (if opp then 0 else log ((L+h)/L))

def base (opp : Bool) (L b s h : ℝ) :=
  b+h+s*core opp L s h - outside opp true L s h

/-- Scalar input only. T is the length threshold, a the rate per
missing bad row on an early column and c the occupied late rate. -/
structure Rates (p : ℝ) (opp : Bool) (L b T a c : ℝ) : Prop where
  early_nn : 0 ≤ a
  late_nn : 0 ≤ c
  liquid_nn : ∀ r ∈ Ioc (0:ℝ) L, 0 ≤ liquid p opp L r
  early : ∀ r ∈ Ioc (0:ℝ) L, T ≤ r → min b (L-r)*a ≤ r*(liquid p opp L r + (if opp then 0 else lift 1 r - lift 1 L))
  late : ∀ r ∈ Ioc (0:ℝ) L, r ≤ b+T → c ≤ liquid p opp L r + lift 1 r - lift 1 L
  good : ∀ s h, 0 < s → 0 ≤ h → outside opp false L s h ≤ s*core opp L s h
  bad : 0 < b → ∀ s h, 0 < s → 0 ≤ h → 0 ≤ base opp L b s h ∧ RowTest p s (base opp L b s h) a c

def ScalarTest (p : ℝ) (opp : Bool) : Prop :=
  ∀ L b : ℝ, 0 < L → b ∈ Icc (0:ℝ) L → ∃ T a c, Rates p opp L b T a c

def gapLen (x : ℝ) (I : Rows m) (z : Fin m) := rank (deck I) z/x - nlen x (deck I)
def outsideAt (opp : Bool) (x : ℝ) (I : Rows m) (z : Fin m) :=
  if z ∈ deck I then outside opp (decide (bad (I z))) (nlen x (deck I)) (nlen x (I z)) (gapLen x I z) else 0
def insideAt (p : ℝ) (opp : Bool) (x : ℝ) (I J : Rows m) (y : Fin m) :=
  inside p opp (nlen x (deck I)) (nlen x (J y))

def ExternalTest (p : ℝ) (opp : Bool) : Prop :=
  ∀ {m : ℕ}, [NeZero m] → ∀ {x : ℝ} (I J : Rows m), x ∈ Ioc (0:ℝ) 1 →
    (∀ y z, y ∈ I z ↔ z ∈ J y) →
    (if opp then 0 else 0.36 * second p J) ≤
      x * (1/(m:ℝ)) * ((∑ z, outsideAt opp x I z) + ∑ y, nlen x (J y) * insideAt p opp x I J y)

theorem external_opposite (p : ℝ) : ExternalTest p true := by
  intro m hm x I J _ _
  simp [outsideAt,outside,insideAt,inside]

theorem nlen_mono (hx : 0 < x) {A B : Set (Fin m)} (h : A ⊆ B) : nlen x A ≤ nlen x B :=
  div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr (ncard_le_ncard h))
    (Nat.cast_nonneg _)) hx.le

theorem nlen_nn (hx : 0 < x) (A : Set (Fin m)) : 0 ≤ nlen x A := div_nonneg (frac_mem A).1 hx.le

theorem nlen_pos (hx : 0 < x) {A : Set (Fin m)} {i : Fin m} (hi : i ∈ A) : 0 < nlen x A :=
  div_pos (div_pos (Nat.cast_pos.mpr ((ncard_pos A.toFinite).mpr ⟨_,hi⟩))
    (Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt))) hx

theorem lift_scale (_hx : 0 < x) (A : Set (Fin m)) : lift x (frac A) = lift 1 (nlen x A) := by
  rw [lift,lift,nlen,one_div,inv_div]

theorem lift_anti {r L : ℝ} (hr : 0 < r) (hle : r ≤ L) : lift 1 L ≤ lift 1 r := by
  let u := max 1 (√(1/L))
  let v := max 1 (√(1/r))
  have hu : 1 ≤ u := le_max_left _ _
  have h : u ≤ v := max_le_max le_rfl (sqrt_le_sqrt (one_div_le_one_div_of_le hr hle))
  have hu₀ := zero_lt_one.trans_le hu
  have hv₀ := hu₀.trans_le h
  have he := log_le_sub_one_of_pos (div_pos hv₀ hu₀)
  rw [log_div hv₀.ne' hu₀.ne',div_sub_one hu₀.ne'] at he
  change 2*ξ u ≤ 2*ξ v
  unfold ξ
  linarith only [he,div_le_self (sub_nonneg.mpr h) hu]

end JointEntropy.Grid.PentProjection
