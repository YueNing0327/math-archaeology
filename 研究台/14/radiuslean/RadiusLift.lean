/-
SPDX-License-Identifier: Apache-2.0
Transfer all integer radii to the contributing residue/height classes,
including the converse. The n-th inverse endpoint is included.
-/
import RadiusClasses

open Finset Filter
open scoped Classical
noncomputable section
namespace RadiusPhase

def idx (Q : ℕ) (c : ℕ × ℕ) (t : ℕ) := c.1 + Q*t
def offset (P Q j t : ℕ) := P*t*(2*j+Q*t)
def valAt (P Q : ℕ) (c : ℕ × ℕ) (t : ℕ) := c.2 + offset P Q c.1 t
def trace (P Q : ℕ) (c : ℕ × ℕ) := selected (fun _ => True) (valAt P Q c)

variable {β L : ℝ} {P Q : ℕ} {R : ℕ → ℝ} {keep : Prop} {c : ℕ × ℕ}

theorem formula (rat : β * Q = P) (c : ℕ × ℕ) (t : ℕ) :
    (valAt P Q c t:ℝ) = β*(idx Q c t:ℝ)^2 + gap β c.1 c.2 := by
  have h := repeat_gap rat c.1 c.2 t
  unfold gap at h
  exact sub_eq_iff_eq_add'.mp h

theorem strict_valAt (bp : 0 < β) (q : 0 < Q) (rat : β * Q = P)
    (c : ℕ × ℕ) : StrictMono (valAt P Q c) := by
  intro t u h
  have e : idx Q c t < idx Q c u := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h q) _
  apply (Nat.cast_lt (α:=ℝ)).mp
  rw [formula rat,formula rat]
  exact add_lt_add_left (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ (Nat.cast_lt.mpr e) (Nat.cast_nonneg _) (by norm_num : (2:ℕ) ≠ 0)) bp) _

/-- Reconstruct a nonnegative height by Euclidean division of the index.
    Positivity of the gap makes the natural subtraction exact. -/
theorem lift_integer (bp : 0 < β) (q : 0 < Q) (rat : β * Q = P)
    {n N : ℕ} (positive : β*(n:ℝ)^2 < N) :
    ∃ (c : ℕ × ℕ) (t : ℕ), c.1 < Q ∧ n = idx Q c t ∧ N = valAt P Q c t := by
  let j := n % Q
  let t := n / Q
  have de : n = j + Q*t := (Nat.mod_add_div n Q).symm
  have f := formula rat (j,0) t
  simp only [valAt,zero_add,idx,gap,Nat.cast_zero,zero_sub,← de] at f
  have b : offset P Q j t ≤ N := by
    apply (Nat.cast_le (α:=ℝ)).mp
    linarith only [positive,f,mul_nonneg bp.le (sq_nonneg (j:ℝ))]
  exact ⟨(j,N-offset P Q j t),t,Nat.mod_lt n q,de,(Nat.sub_add_cancel b).symm⟩

theorem tail_classes (bp : 0 < β) (lp : 0 < L) (q : 0 < Q) (rat : β * Q = P)
    (ex : Expansion β L R) (endpt : Settles β L R keep) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ N : ℕ,
      (β*(n:ℝ)^2 < N ∧ (N:ℝ) ≤ R n) ↔
      ∃ c ∈ classes β L Q keep, ∃ t, n = idx Q c t ∧ N = valAt P Q c t := by
  filter_upwards [simultaneous ex endpt Q,eventually_ge_atTop 1] with n hh hn
  refine ⟨hn,fun N => ?_⟩
  constructor
  · rintro ⟨lower,upper⟩
    obtain ⟨c,t,r,ei,ev⟩ := lift_integer bp q rat lower
    have h : (N:ℝ) = β*(n:ℝ)^2 + gap β c.1 c.2 := by rw [ei,ev,formula rat]
    have b : gap β c.1 c.2 ≤ L+1 := by linarith only [h,upper,hh.1]
    have a := (hh.2 c (candidate_mem bp lp r b)).mp (h.ge.trans upper)
    exact ⟨c,(class_iff bp lp).mpr ⟨r,by linarith only [h,lower],a⟩,t,ei,ev⟩
  · rintro ⟨c,hc,t,ei,ev⟩
    have h : (N:ℝ) = β*(n:ℝ)^2 + gap β c.1 c.2 := by rw [ei,ev,formula rat]
    obtain ⟨_,positive,a⟩ := (class_iff bp lp).mp hc
    rw [h]
    exact ⟨lt_add_of_pos_right _ positive,(hh.2 c (mem_filter.mp hc).1).mpr a⟩

theorem bounded_prefix (F : ℕ → ℝ) (T : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, n < T → F n ≤ B := by
  induction T with
  | zero => exact ⟨0,le_rfl,by intros; omega⟩
  | succ T ih =>
    obtain ⟨B,b,u⟩ := ih
    refine ⟨max B (F T),b.trans (le_max_left _ _),fun n hn => ?_⟩
    rcases (Nat.le_of_lt_succ hn).eq_or_lt with eq|lt
    · rw [eq]; exact le_max_right _ _
    · exact (u n lt).trans (le_max_left _ _)

theorem tail_equiv (bp : 0 < β) (lp : 0 < L) (q : 0 < Q) (rat : β * Q = P)
    (ex : Expansion β L R) (endpt : Settles β L R keep) :
    ∃ X₀ : ℝ, 0 ≤ X₀ ∧ ∀ N : ℕ, X₀ < N →
      (HitClosed β R N ↔ ∃ c ∈ classes β L Q keep, trace P Q c N) := by
  obtain ⟨T,dec⟩ := eventually_atTop.mp (tail_classes bp lp q rat ex endpt)
  obtain ⟨B,b,lo⟩ := bounded_prefix (fun n => max (R n) (β*(n:ℝ)^2+L)) T
  refine ⟨B,b,fun N large => ?_⟩
  constructor
  · rintro ⟨n,_,pos,up⟩
    have nt : T ≤ n := le_of_not_gt fun h =>
      large.not_ge (up.trans ((le_max_left _ _).trans (lo n h)))
    obtain ⟨c,hc,t,_,e⟩ := (dec n nt).2 N |>.mp ⟨pos,up⟩
    exact ⟨c,hc,trivial,t,e.symm⟩
  · rintro ⟨c,hc,_,t,rfl⟩
    have a := ((class_iff bp lp).mp hc).2.2.le
    have nt : T ≤ idx Q c t := by
      by_contra! h
      apply large.not_ge
      rw [formula rat]
      exact (add_le_add le_rfl a).trans ((le_max_right _ _).trans (lo _ h))
    have e := dec _ nt
    exact ⟨_,e.1,(e.2 _).mpr ⟨c,hc,t,rfl,rfl⟩⟩

end RadiusPhase
