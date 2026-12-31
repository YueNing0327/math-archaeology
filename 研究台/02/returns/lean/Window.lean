/-
SPDX-License-Identifier: Apache-2.0
A finite stopping rule for products observed through an idempotent.
Products act on column vectors; the rightmost letter acts first.
-/
import Conjectures.GeneralizedRamanujan.HeckeCompressionDefect

open Module LinearMap
namespace HiddenReturns
noncomputable section

variable {V S : Type} [AddCommGroup V] [Module ℂ V]

/-- Uncompressed product. -/
def raw (A : S → End ℂ V) (w : List S) : End ℂ V := (w.map A).prod

@[simp] theorem raw_nil (A : S → End ℂ V) : raw A [] = 1 := rfl
@[simp] theorem raw_cons (A : S → End ℂ V) (s : S) (w : List S) :
    raw A (s :: w) = A s * raw A w := by simp [raw]

/-- Projection at every interface. The empty word is the identity on visible vectors. -/
def steps (P : End ℂ V) (A : S → End ℂ V) : List S → End ℂ V
  | [] => P
  | s :: w => (P * A s * P) * steps P A w

def Good (P : End ℂ V) (A : S → End ℂ V) (w : List S) : Prop :=
    P * raw A w * P = steps P A w

def Checked (P : End ℂ V) (A : S → End ℂ V) (n : ℕ) : Prop :=
    ∀ w : List S, w.length ≤ n → Good P A w

def reach (P : End ℂ V) (A : S → End ℂ V) (n : ℕ) : Submodule ℂ V :=
    ⨆ w : List S, ⨆ (_ : w.length ≤ n), LinearMap.range (raw A w * P)

def hidden (P : End ℂ V) (A : S → End ℂ V) (n : ℕ) : Submodule ℂ V :=
    reach P A n ⊓ LinearMap.ker P

variable (P : End ℂ V) (A : S → End ℂ V)

theorem good_nil (hp : P * P = P) : Good P A [] := by
  simp only [Good, raw_nil, mul_one, steps, hp]

theorem mem_reach (w : List S) {n : ℕ} (hw : w.length ≤ n) (v : V) :
    (raw A w * P) v ∈ reach P A n :=
  (show LinearMap.range (raw A w * P) ≤ reach P A n from
       le_iSup₂_of_le w hw le_rfl) (LinearMap.mem_range.mpr ⟨v, rfl⟩)

theorem visible {n : ℕ} (v : V) : P v ∈ reach P A n := by
  simpa only [raw_nil, one_mul] using mem_reach P A [] (Nat.zero_le n) v

theorem reach_mono : Monotone (reach P A) := by
  intro i j hij
  exact iSup₂_le fun w hw => le_iSup₂_of_le w (le_trans hw hij) le_rfl

theorem hidden_mono : Monotone (hidden P A) := by
  intro i j hij
  exact inf_le_inf_right _ (reach_mono P A hij)

theorem advance (s : S) (n : ℕ) :
    reach P A n ≤ (reach P A (n+1)).comap (A s) := by
  refine iSup₂_le fun w hw y hy => ?_
  obtain ⟨v,rfl⟩ := LinearMap.mem_range.mp hy
  exact Submodule.mem_comap.mpr (by
    simpa only [raw_cons, mul_assoc, mul_apply_eq_comp] using
      mem_reach P A (s::w) (Nat.succ_le_succ hw) v)

theorem hidden_stall (hp : P * P = P) {n : ℕ}
    (hs : hidden P A (n+1) ≤ hidden P A n) :
    reach P A (n+1) ≤ reach P A n := by
  intro x hx
  have proj : P (P x) = P x := by
    change (P * P) x = P x
    rw [hp]
  have y : x - P x ∈ hidden P A (n+1) := by
    refine Submodule.mem_inf.mpr ⟨(reach P A _).sub_mem hx (visible P A _), ?_⟩
    rw [LinearMap.mem_ker, map_sub, proj, sub_self]
  have h' := (Submodule.mem_inf.mp (hs y)).1
  simpa only [sub_add_cancel] using (reach P A n).add_mem h' (visible P A x)

theorem full_reach {n : ℕ} (hs : reach P A (n+1) ≤ reach P A n)
    (w : List S) (v : V) : (raw A w * P) v ∈ reach P A n := by
  induction w with
  | nil => simpa using visible P A (n:=n) v
  | cons s w ih =>
    rw [raw_cons, mul_assoc, mul_apply_eq_comp]
    exact hs (Submodule.mem_comap.mp (advance P A s n ih))

/-- Original two-step interface, now at an arbitrary word boundary. -/
theorem split_identity (hp : P * P = P) (s : S) (w : List S) :
    P * raw A (s::w) * P - (P * A s * P) * (P * raw A w * P) =
      (P * A s * (1-P)) * (raw A w * P) := by
  rw [raw_cons, ← mul_assoc _ (raw A w) P]
  exact (Conjectures.GeneralizedRamanujan.HeckeCompressionDefect V P (A s) (raw A w) hp).1

theorem kill_reach (hp : P * P = P) {n : ℕ} (ht : Checked P A (n+1)) (s : S) :
    reach P A n ≤ LinearMap.ker (P * A s * (1-P)) := by
  refine iSup₂_le fun w hw y hy => ?_
  obtain ⟨v,rfl⟩ := LinearMap.mem_range.mp hy
  rw [LinearMap.mem_ker]
  have f := split_identity P A hp s w
  have hw' : Good P A w := ht w (Nat.le_succ_of_le hw)
  have hsw : Good P A (s::w) := ht _ (Nat.succ_le_succ hw)
  unfold Good at hw' hsw
  rw [hsw, hw', steps, sub_self] at f
  change ((P * A s * (1-P)) * (raw A w * P)) v = 0
  rw [← f]
  rfl

/-- Data-dependent early stopping: equality at the next reach step suffices. -/
theorem stop (hp : P * P = P) {n : ℕ}
    (hs : reach P A (n+1) ≤ reach P A n) (ht : Checked P A (n+1)) :
    ∀ w, Good P A w := by
  intro w
  induction w with
  | nil => exact good_nil P A hp
  | cons s w ih =>
    have z : (P * A s * (1-P)) * (raw A w * P) = 0 := by
      apply LinearMap.ext
      intro v
      exact LinearMap.mem_ker.mp (kill_reach P A hp ht s (full_reach P A hs w v))
    have eq := split_identity P A hp s w
    rw [z, sub_eq_zero] at eq
    unfold Good at ih ⊢
    rw [eq, ih, steps]

/-- Reachable hidden dimension suffices, even if the ambient space is infinite. -/
theorem window_cap (hp : P * P = P) {b : ℕ}
    [FiniteDimensional ℂ (hidden P A (b+1))]
    (bound : finrank ℂ (hidden P A (b+1)) ≤ b) :
    Checked P A (b+1) ↔ ∀ w, Good P A w := by
  refine ⟨fun t => ?_, fun g w _ => g w⟩
  by_cases hs : ∃ n, n ≤ b ∧ hidden P A (n+1) ≤ hidden P A n
  · obtain ⟨n,hn,e⟩ := hs
    exact stop P A hp (hidden_stall P A hp e)
      (fun w hw => t w (le_trans hw (Nat.succ_le_succ hn)))
  have grow (i : ℕ) (hi : i ≤ b+1) : i ≤ finrank ℂ (hidden P A i) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hi' : i ≤ b := Nat.le_of_succ_le_succ hi
      have lt : hidden P A i < hidden P A (i+1) :=
        lt_of_le_not_ge (hidden_mono P A (Nat.le_succ _)) (fun bad => hs ⟨i,hi',bad⟩)
      have : FiniteDimensional ℂ (hidden P A (i+1)) :=
        Submodule.finiteDimensional_of_le (hidden_mono P A hi)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.le_succ_of_le hi'))
        (Submodule.finrank_lt_finrank_of_lt lt))
  exact False.elim (Nat.not_succ_le_self b ((grow _ le_rfl).trans bound))

theorem window (hp : P * P = P) [FiniteDimensional ℂ (LinearMap.ker P)] :
    Checked P A (finrank ℂ (LinearMap.ker P) + 1) ↔ ∀ w, Good P A w := by
  let b := finrank ℂ (LinearMap.ker P)
  have lo : hidden P A (b+1) ≤ LinearMap.ker P := inf_le_right
  have : FiniteDimensional ℂ (hidden P A (b+1)) := Submodule.finiteDimensional_of_le lo
  exact window_cap P A hp (Submodule.finrank_mono lo)

end
end HiddenReturns
