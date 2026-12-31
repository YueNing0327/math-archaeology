/-
SPDX-License-Identifier: Apache-2.0
Transport under extension by one coordinate. Developed with OpenAI Codex.
-/
import Lift

open Finset
open scoped Classical
open PI8AProofPI8Reduction
open DeskSeparation (Comp)

namespace DeskLift
noncomputable section
variable {X : Type}

def raiseRow (c : Bool) (q : F X → ℝ) (g : F (Option X)) : ℝ :=
  if g none = c then q (rest g) else 0

def point (v : F X) (g : F X) : ℝ := if g = v then 1 else 0

def transport (w : Tab X) (M : Y X) (b : F X) : Tab (Option X) := fun t =>
  if t = fresh true then point (ext true b)
  else if t = fresh false then raiseRow false (w M)
  else raiseRow (mark M (pull t)) (w (pull t))

theorem transport_old (w : Tab X) (M : Y X) (b : F X) (m : Y X) :
    transport w M b (old m) = raiseRow (mark M m) (w m) := by simp [transport]

theorem transport_route (w : Tab X) (M : Y X) (b : F X) (m : Y X) (s : Y (Option X)) :
    transport w M b (route M s m) = raiseRow (moved M s m) (w m) := by
  by_cases h : m = M
  · subst m
    by_cases z : (none,false) ∈ s
    · simp [transport,route,z,fresh_ne.symm,moved]
    · simp [transport,route,z,moved]
  · simp [transport,route,h,moved,mark]

theorem transport_fixed {w : Tab X} {M : Y X} {b a : F X} (wa : w M a = 1) :
    transport w M b (old M) (ext true a) = 1 := by
  simp [transport_old,raiseRow,mark,wa]

theorem transport_nonnegative {w : Tab X} {M : Y X} {b : F X}
    (hw : ∀ m u, 0 ≤ w m u) : ∀ t g, 0 ≤ transport w M b t g := by
  intro t g
  unfold transport
  split
  · unfold point; split <;> norm_num
  · split <;> unfold raiseRow <;> split <;> first | apply hw | exact le_rfl

section
variable [Fintype X]

theorem raised_eval (q : F X → ℝ) (c : Bool)
    (p : F (Option X) → Prop) [DecidablePred p] :
    (∑ g, if p g then raiseRow c q g else 0) = ∑ h, if p (ext c h) then q h else 0 := by
  rw [← cube.sum_comp (fun g => if p g then raiseRow c q g else 0),
      Fintype.sum_prod_type, Fintype.sum_bool]
  have ce (d : Bool) (u : F X) : cube (d,u) = ext d u := rfl
  cases c <;> simp [ce,raiseRow]

theorem transport_mass {w : Tab X} {M : Y X} {b : F X}
    (hw : ∀ m, ∑ u, w m u = 1) : ∀ t, ∑ g, transport w M b t g = 1 := by
  have row (c : Bool) (m : Y X) : ∑ g, raiseRow c (w m) g = 1 := by
    simpa [hw] using raised_eval (w m) c (fun _ => True)
  intro t
  by_cases u : t = fresh true
  · simp only [transport, ite_eq_left u, point]
    rw [sum_eq_single (ext true b)]
    · simp
    · intro g _ ne; exact ite_eq_right ne
    · exact fun h => (h (mem_univ _)).elim
  · by_cases v : t = fresh false
    · simp only [transport, ite_eq_right u, ite_eq_left v, row]
    · simp only [transport, ite_eq_right u, ite_eq_right v, row]

def mass (q : F X → ℝ) (s : Y X) : ℝ := ∑ g, if fits s g then q g else 0

theorem mass_nonneg {q : F X → ℝ} (nn : ∀ g, 0 ≤ q g) (s : Y X) :
    0 ≤ mass q s := by
  refine sum_nonneg ?_
  intro g _
  split <;> first | exact nn _ | exact le_rfl

theorem mass_one {q : F X → ℝ} {s : Y X} {v : F X}
    (nn : ∀ g, 0 ≤ q g) (hv : q v = 1) (hf : fits s v) : 1 ≤ mass q s := by
  have h : ∀ g ∈ (univ : Finset (F X)), 0 ≤ (if fits s g then q g else 0) := by
    intro g _
    split <;> first | exact nn _ | exact le_rfl
  have le := single_le_sum h (mem_univ v)
  rw [ite_eq_left hf,hv] at le
  exact le

theorem transport_lower {w : Tab X} {M : Y X} {b : F X} {s : Y (Option X)}
    (nn : ∀ m g, 0 ≤ w m g) (ht : (none,true) ∉ s) (m : Y X) :
    mass (w m) (pull s) ≤ mass (transport w M b (route M s m)) s := by
  rw [transport_route]
  unfold mass
  have eq := raised_eval (w m) (moved M s m) (fits s)
  refine le_trans (b:= ∑ h, if fits s (ext (moved M s m) h) then w m h else 0) ?_ ?_
  case refine_2 =>
    refine ge_of_eq ?_
    refine Eq.trans ?_ eq
    refine sum_congr (congrArg (@Finset.univ (F (Option X))) (Subsingleton.elim _ _)) ?_
    intro g _
    split_ifs <;> rfl
  refine sum_le_sum ?_
  intro g _
  by_cases hf : fits (pull s) g
  · rw [ite_eq_left hf, ite_eq_left (moved_fits (M:=M) (m:=m) ht hf)]
  · rw [ite_eq_right hf]
    split <;> first | apply nn | exact le_rfl

def Feasible (H : Set (F X)) (A : Menu X) (w : Tab X) : Prop :=
  (∀ m h, 0 ≤ w m h) ∧ (∀ m, ∑ g, w m g = 1) ∧
    ∀ s, realS H s → 1 ≤ ∑ m ∈ available A s, mass (w m) s

/-- The menu statement specializes to the upstream predicate W. -/
theorem feasible_cap {w : Tab X} {k : ℕ} {H : Set (F X)} :
    Feasible H (cap k) w ↔ W H k w := by
  have same (s : Y X) : available (cap k) s = s.powerset.filter (fun m => m.card ≤ k) := by
    ext m
    simp [cap]
  simp only [Feasible,same,W,mass]

set_option maxHeartbeats 750000 in
theorem transport_menu {H : Set (F X)} {a b : F X} {j : X}
    {A : Menu X} {B : Menu (Option X)} {w : Tab X}
    (ab : Extends A B) (ha : a ∈ H) (hb : b ∈ H)
    (agree : ∀ i, i ≠ j → a i = b i)
    (am : A (anchor a j)) (hw : Feasible H A w) (wa : w (anchor a j) a = 1) :
    Feasible (expand H a b) B (transport w (anchor a j) b) := by
  let M := anchor a j
  let z := transport w M b
  have nz : ∀ m h, 0 ≤ z m h := transport_nonnegative hw.1
  refine ⟨nz,?_,?_⟩
  · intro t
    refine Eq.trans ?_ (transport_mass (M:=M) (b:=b) hw.2.1 t)
    apply sum_congr _ (fun _ _ => rfl)
    exact congrArg (@Finset.univ (F (Option X))) (Subsingleton.elim _ _)
  intro s hs
  change 1 ≤ ∑ m ∈ available B s, mass (z m) s
  by_cases one : (none,true) ∈ s
  · have hit (m : Y (Option X)) (h : m ∈ available B s) (g : F (Option X))
        (hg : z m g = 1) (hf : fits s g) : 1 ≤ ∑ t ∈ available B s, mass (z t) s :=
      (mass_one (nz m) hg hf).trans (single_le_sum (f:=fun t => mass (z t) s)
        (fun t _ => mass_nonneg (nz t) s) h)
    rcases upper agree hs one with h|⟨sub,h⟩
    · exact hit (fresh true) (mem_avail.mpr ⟨singleton_subset_iff.mpr one,ab.add true⟩)
        _ (by simp [z,transport,point]) h
    · exact hit (old M) (mem_avail.mpr ⟨sub,ab.keep _ am⟩) _ (transport_fixed wa) h
  · let D := available A (pull s)
    let f := route M s
    have sub : D.image f ⊆ available B s := by
      intro t ht
      obtain ⟨m,hm,rfl⟩ := mem_image.mp ht
      exact route_mem ab M hm
    calc
      1 ≤ ∑ m ∈ D, mass (w m) (pull s) := hw.2.2 _ (pull_real ha hb hs)
      _ ≤ ∑ m ∈ D, mass (z (f m)) s :=
          sum_le_sum fun m _ => transport_lower hw.1 one m
      _ = ∑ t ∈ D.image f, mass (z t) s := by
        rw [sum_image (show Set.InjOn f ↑D from (route_inj M s).injOn)]
      _ ≤ ∑ t ∈ available B s, mass (z t) s :=
          sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => mass_nonneg (nz t) s)

/-- A full-mass singleton key persists; hence the lemma can be iterated. -/
theorem fractional_step {H : Set (F X)} {a b : F X} {j : X}
    {k : ℕ} {w : Tab X} (hk : 1 ≤ k) (ha : a ∈ H) (hb : b ∈ H)
    (agree : ∀ i, i ≠ j → a i = b i)
    (hw : W H k w) (wa : w (anchor a j) a = 1) :
    W (expand H a b) k (transport w (anchor a j) b) ∧
    transport w (anchor a j) b (anchor (ext true a) (some j)) (ext true a) = 1 := by
  refine ⟨feasible_cap.mp (transport_menu (cap_extends hk) ha hb agree ?_
      (feasible_cap.mpr hw) wa), ?_⟩
  · simpa [cap,anchor] using hk
  · rw [← old_anchor]
    exact transport_fixed wa

end
end
end DeskLift
