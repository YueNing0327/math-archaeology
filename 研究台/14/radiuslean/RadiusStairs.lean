/-
SPDX-License-Identifier: Apache-2.0
Invert a real threshold at integer indices. No smoothness hypothesis is
needed here: only the stated asymptotic expansion and the exact tail inverse.
-/
import RadiusRounding

open Filter Finset
open scoped Topology
noncomputable section
namespace RadiusPhase

/-- Read a leading square-root approximation by rounding upward. -/
def predicted (κ : ℝ) (N : ℕ) := ⌈κ*√(N:ℝ)⌉₊

def Drops (κ : ℝ) (D : ℕ → ℕ) (N : ℕ) : Prop := D N < predicted κ N

/-- For high enough indices and radii, R n is the inclusive real cut for D ≤ n.
    The cutoff can be different for the two variables. -/
def Inverts (D : ℕ → ℕ) (R : ℕ → ℝ) : Prop :=
  ∃ T B : ℕ, ∀ n : ℕ, T ≤ n → ∀ N : ℕ, B ≤ N → (D N ≤ n ↔ (N:ℝ) ≤ R n)

variable {β L κ : ℝ} {R : ℕ → ℝ} {D : ℕ → ℕ}

theorem predicted_le (kp : 0 < κ) (bk : β = 1/κ^2) (N n : ℕ) :
    predicted κ N ≤ n ↔ (N:ℝ) ≤ β*(n:ℝ)^2 := by
  rw [predicted,Nat.ceil_le,← le_div_iff₀' kp,Real.sqrt_le_left (by positivity),
    div_pow,bk,one_div,div_eq_inv_mul]

theorem threshold_escapes (inv : Inverts D R) (T : ℕ) : ∀ᶠ N in atTop, T < D N := by
  obtain ⟨n,b,h⟩ := inv
  let k := max T n
  filter_upwards [eventually_ge_atTop b,eventually_ge_atTop (⌊R k⌋₊+1)] with N hn he
  have p : R k < N := by
    have a := Nat.lt_floor_add_one (R k)
    have v : ((⌊R k⌋₊+1:ℕ):ℝ) ≤ N := Nat.cast_le.mpr he
    push_cast at v
    exact a.trans_le v
  exact (le_max_left T n).trans_lt (lt_of_not_ge (fun x =>
    p.not_ge ((h k (le_max_right _ _) N hn).mp x)))

/-- The real cut keeps the tie. A hit is precisely a strict drop for
    sufficiently large integer N, with no sign condition on the remainder. -/
theorem drop_iff (kp : 0 < κ) (bk : β = 1/κ^2) (inv : Inverts D R) :
    ∀ᶠ N in atTop, Drops κ D N ↔ HitClosed β R N := by
  obtain ⟨T,B,h⟩ := inv
  obtain ⟨A,_,lo⟩ := bounded_prefix R T
  filter_upwards [threshold_escapes (D:=D) (R:=R) ⟨T,B,h⟩ T,
    eventually_ge_atTop B,eventually_ge_atTop (⌊A⌋₊+1)] with N hd hn he
  constructor
  · intro x
    exact ⟨D N,lt_of_le_of_lt (Nat.zero_le _) hd,lt_of_not_ge fun p =>
      (not_le_of_gt x) ((predicted_le kp bk _ _).mpr p),(h _ hd.le N hn).mp le_rfl⟩
  · rintro ⟨n,_,pos,up⟩
    have e : A < N := by
      have v := (Nat.cast_le (α:=ℝ)).mpr he
      push_cast at v
      exact (Nat.lt_floor_add_one _).trans_le v
    have k : T ≤ n := le_of_not_gt fun g => e.not_ge (up.trans (lo _ g))
    exact ((h n k N hn).mpr up).trans_lt
      (lt_of_not_ge fun z => pos.not_ge ((predicted_le kp bk N n).mp z))

theorem actual_drop_infinite (kp : 0 < κ) (bk : β = 1/κ^2)
    (rational : ∃ r : ℚ, (r:ℝ) = β) (l : 1/10 < β) (h : β < 1/8)
    (above : envelope β < L) (ex : Expansion β L R) (inv : Inverts D R) :
    Set.Infinite {N | Drops κ D N} := by
  obtain ⟨P,Q,q,rat⟩ := ratio_data (by linarith only [l]) rational
  have grow := radius_grows (by linarith only [l] : 0 < β) q rat
  have tail := (drop_iff kp bk inv)
  have hits := eventual_hit q rat l h above ex
  have tends : Tendsto (radiusAt β P Q) atTop atTop :=
    tendsto_atTop_mono (fun t => grow.id_le t) tendsto_id
  refine Set.infinite_of_forall_exists_gt fun m => ?_
  obtain ⟨t,h₁,h₂,h₃⟩ := (hits.and ((tends.eventually tail).and
    (tends.eventually (eventually_gt_atTop m)))).exists
  obtain ⟨n,p,a,b⟩ := h₁
  exact ⟨_,h₂.mpr ⟨n,p,a,b.le⟩,h₃⟩

/-- Beyond a cutoff, each strict drop is exactly one integer step. -/
theorem single_step (kp : 0 < κ) (bk : β = 1/κ^2)
    (ex : Expansion β L R) (inv : Inverts D R) :
    ∀ᶠ N in atTop, Drops κ D N → predicted κ N = D N + 1 := by
  have bp : 0 < β := bk.symm ▸ (by positivity : 0 < 1/κ^2)
  obtain ⟨A,a,u⟩ := no_overlap bp (L+1)
  obtain ⟨H,hi⟩ := eventually_atTop.mp (ex.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨T,B,h⟩ := inv
  filter_upwards [threshold_escapes (D:=D) (R:=R) ⟨T,B,h⟩ (max H T),
    eventually_ge_atTop B,eventually_ge_atTop (⌊A⌋₊+1)] with N hd hn he
  intro d
  change D N < predicted κ N at d
  have nt : T ≤ D N := (le_max_right H T).trans hd.le
  have h₀ : H ≤ D N := (le_max_left H T).trans hd.le
  have h₁ : A < N := (Nat.floor_lt a).mp he
  have ub (n : ℕ) (e : D N ≤ n) : (N:ℝ) ≤ β*(n:ℝ)^2 + (L+1) := by
    have k := (h n (nt.trans e) N hn).mp e
    have g := hi n (h₀.trans e)
    linarith only [k,g]
  have lb (n : ℕ) (e : n < predicted κ N) : β*(n:ℝ)^2 < N :=
    lt_of_not_ge fun k => e.not_ge ((predicted_le kp bk _ _).mpr k)
  by_contra bad
  have eq := u N (D N) (D N+1) h₁ (lb _ d) (ub _ le_rfl)
    (lb _ (by omega)) (ub _ (by omega))
  omega

end RadiusPhase
