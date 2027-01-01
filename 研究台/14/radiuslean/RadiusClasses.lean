/-
SPDX-License-Identifier: Apache-2.0
Endpoint convention for (βn²,R n]. A class (j,d) records a residue and one
integer height. Several heights may contribute to the same residue.
-/
import RadiusFamily

open Finset Filter
open scoped Classical Topology
noncomputable section
namespace RadiusPhase

/-- At resonance the upper endpoint is retained exactly when keep holds. -/
def Settles (β L : ℝ) (R : ℕ → ℝ) (keep : Prop) : Prop :=
  ∀ᶠ n : ℕ in atTop, (β*(n:ℝ)^2 + L ≤ R n ↔ keep)

def Accept (L : ℝ) (keep : Prop) (δ : ℝ) : Prop :=
  δ < L ∨ δ = L ∧ keep

def HitClosed (β : ℝ) (R : ℕ → ℝ) (N : ℕ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ β*(n:ℝ)^2 < N ∧ (N:ℝ) ≤ R n

def candidates (β L : ℝ) (Q : ℕ) : Finset (ℕ × ℕ) :=
  range Q ×ˢ range (⌊β*(Q:ℝ)^2 + L + 1⌋₊ + 1)

def classes (β L : ℝ) (Q : ℕ) (keep : Prop) : Finset (ℕ × ℕ) :=
  (candidates β L Q).filter fun c => 0 < gap β c.1 c.2 ∧ Accept L keep (gap β c.1 c.2)

variable {β L : ℝ} {P Q : ℕ} {R : ℕ → ℝ} {keep : Prop} {c : ℕ × ℕ}

theorem Accept.le {δ : ℝ} (h : Accept L keep δ) : δ ≤ L :=
  h.elim (fun p => p.le) (fun p => p.1.le)

theorem candidate_mem (bp : 0 < β) (lp : 0 < L)
    (r : c.1 < Q) (e : gap β c.1 c.2 ≤ L+1) : c ∈ candidates β L Q := by
  simp only [candidates,mem_product,mem_range,Nat.lt_succ_iff]
  refine ⟨r,(Nat.le_floor_iff (by positivity)).mpr ?_⟩
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg c.1 : (0:ℝ) ≤ c.1) (Nat.cast_le.mpr r.le) 2
  unfold gap at e
  linarith only [e,mul_le_mul_of_nonneg_left sq bp.le]

theorem class_iff (bp : 0 < β) (lp : 0 < L) :
    c ∈ classes β L Q keep ↔ c.1 < Q ∧ 0 < gap β c.1 c.2 ∧ Accept L keep (gap β c.1 c.2) := by
  rw [classes,mem_filter]
  constructor
  · rintro ⟨a,b,d⟩
    exact ⟨mem_range.mp (mem_product.mp a).1,b,d⟩
  · rintro ⟨a,b,d⟩
    exact ⟨candidate_mem bp lp a (d.le.trans (le_add_of_nonneg_right zero_le_one)),b,d⟩

theorem seed_lt_period (q : 0 < Q) (rat : β*Q = P) (l : 1/10 < β) (h : β < 1/8) :
    seedIndex β < Q := by
  have bp : 0 < β := by linarith
  have p : 0 < (P:ℝ) := rat ▸ mul_pos bp (Nat.cast_pos.mpr q)
  have one : (1:ℝ) ≤ P := Nat.one_le_cast.mpr (Nat.cast_pos.mp p)
  have nine : 8 < (Q:ℝ) := by
    linarith only [one,rat,mul_lt_mul_of_pos_right h (Nat.cast_pos.mpr q)]
  have k : ⌊9*β⌋₊ < 2 :=
    (Nat.floor_lt (by positivity : 0 ≤ 9*β)).mpr (by push_cast; linarith)
  have big : 8 < Q := by exact_mod_cast nine
  unfold seedIndex seedHeight
  omega

/-- The seed gives a contributing class regardless of how equality is treated. -/
theorem classes_positive (q : 0 < Q) (rat : β * Q = P)
    (l : 1/10 < β) (h : β < 1/8) (above : envelope β < L) (keep : Prop) :
    0 < #(classes β L Q keep) := by
  obtain ⟨a,b⟩ := seed_window l h above
  refine card_pos.mpr ⟨(seedIndex β,seedHeight β),?_⟩
  exact (class_iff (by linarith : 0 < β) (a.trans b)).mpr
    ⟨seed_lt_period q rat l h,a,Or.inl b⟩

theorem decision (ex : Expansion β L R) (endpt : Settles β L R keep) (δ : ℝ) :
    ∀ᶠ n : ℕ in atTop, (β*(n:ℝ)^2 + δ ≤ R n ↔ Accept L keep δ) := by
  rcases lt_trichotomy δ L with h|h|h
  · filter_upwards [ex.eventually (lt_mem_nhds (sub_neg.mpr h))] with n hn
    exact iff_of_true (by linarith only [hn]) (Or.inl h)
  · subst δ
    simpa [Accept,Settles] using endpt
  · filter_upwards [ex.eventually (gt_mem_nhds (sub_pos.mpr h))] with n hn
    exact iff_of_false (by linarith only [hn]) (fun a => h.not_ge a.le)

theorem simultaneous (ex : Expansion β L R) (endpt : Settles β L R keep) (Q : ℕ) :
    ∀ᶠ n : ℕ in atTop, R n < β*(n:ℝ)^2 + (L+1) ∧
      ∀ c ∈ candidates β L Q, (β*(n:ℝ)^2 + gap β c.1 c.2 ≤ R n ↔
        Accept L keep (gap β c.1 c.2)) := by
  have dec : ∀ᶠ n : ℕ in atTop, ∀ c ∈ candidates β L Q,
      (β*(n:ℝ)^2 + gap β c.1 c.2 ≤ R n ↔ Accept L keep (gap β c.1 c.2)) :=
    (eventually_all_finite (candidates β L Q).finite_toSet).mpr
      (fun c _ => decision ex endpt (gap β c.1 c.2))
  filter_upwards [dec,ex.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with n h e
  exact ⟨by linarith only [e],h⟩

end RadiusPhase
