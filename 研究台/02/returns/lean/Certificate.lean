/-
SPDX-License-Identifier: Apache-2.0
A checkable invariant subspace and first-return characterization.
No dimension assumptions.
-/
import Window
namespace HiddenReturns
open Module
noncomputable section
variable {S V : Type} [AddCommGroup V] [Module ℂ V]

def Safe (P : End ℂ V) (A : S → End ℂ V) (U : Submodule ℂ V) : Prop :=
  U ≤ LinearMap.ker P ∧
  (∀ s, LinearMap.range ((1-P) * A s * P) ≤ U) ∧
  ∀ s, U ≤ U.comap (A s)

/-- Remain in the hidden space immediately after every letter. -/
def dark (P : End ℂ V) (A : S → End ℂ V) : List S → End ℂ V
  | [] => P
  | s :: w => (1-P) * A s * dark P A w

def NoReturn (P : End ℂ V) (A : S → End ℂ V) : Prop :=
  ∀ (s : S) (w : List S), w ≠ [] → P * A s * dark P A w = 0

def pool (P : End ℂ V) (A : S → End ℂ V) : Submodule ℂ V :=
  ⨆ w : List S, ⨆ (_ : w ≠ []), LinearMap.range (dark P A w)

variable (P : End ℂ V) (A : S → End ℂ V)

theorem Q_apply (x : V) : (1-P) x = x - P x := rfl

theorem P_fix (hp : P * P = P) (x : V) : P (P x) = P x := by
  change (P*P) x = P x
  rw [hp]

theorem steps_visible (hp : P * P = P) (w : List S) (x : V) :
    P (steps P A w x) = steps P A w x := by
  cases w with
  | nil => exact P_fix P hp x
  | cons s w => exact P_fix P hp (A s (P (steps P A w x)))

theorem necessary (hp : P * P = P) (good : ∀ w, Good P A w) :
    ∃ U : Submodule ℂ V, Safe P A U := by
  let R := ⨆ n : ℕ, reach P A n
  have emb (n : ℕ) : reach P A n ≤ R := le_iSup _ _
  have vis (x : V) : P x ∈ R := emb 0 (visible P A _)
  have go (s : S) : R ≤ R.comap (A s) := by
    refine iSup_le fun n => ?_
    intro x hx
    exact Submodule.mem_comap.mpr
      (emb (n+1) (Submodule.mem_comap.mp (advance P A s n hx)))
  have out (s : S) : R ≤ LinearMap.ker (P * A s * (1-P)) :=
    iSup_le fun n => kill_reach P A hp (n:=n) (fun w _ => good w) s
  refine ⟨R ⊓ LinearMap.ker P,inf_le_right,?_,?_⟩
  · intro s y hy
    obtain ⟨x,rfl⟩ := LinearMap.mem_range.mp hy
    change A s (P x) - P (A s (P x)) ∈ R ⊓ LinearMap.ker P
    refine Submodule.mem_inf.mpr ⟨R.sub_mem (Submodule.mem_comap.mp (go s (vis x))) (vis _),?_⟩
    rw [LinearMap.mem_ker,map_sub,P_fix P hp,sub_self]
  · intro s y hy
    obtain ⟨u,v⟩ := Submodule.mem_inf.mp hy
    apply Submodule.mem_comap.mpr
    refine Submodule.mem_inf.mpr ⟨Submodule.mem_comap.mp (go s u),?_⟩
    have z : P (A s (y - P y)) = 0 := LinearMap.mem_ker.mp (out s u)
    rw [LinearMap.mem_ker.mp v,sub_zero] at z
    exact LinearMap.mem_ker.mpr z

theorem sufficient (hp : P * P = P) {U : Submodule ℂ V} (cert : Safe P A U) :
    ∀ w, Good P A w := by
  have diff (w : List S) (x : V) : (raw A w * P) x - steps P A w x ∈ U := by
    induction w with
    | nil =>
      rw [raw_nil,one_mul,steps,sub_self]
      exact U.zero_mem
    | cons s w ih =>
      have u := Submodule.mem_comap.mp (cert.2.2 s ih)
      have v := cert.2.1 s
        (LinearMap.mem_range.mpr ⟨steps P A w x,rfl⟩ :
          ((1-P) * A s * P) (steps P A w x) ∈ LinearMap.range ((1-P) * A s * P))
      rw [map_sub] at u
      change A s (P (steps P A w x)) - P (A s (P (steps P A w x))) ∈ U at v
      rw [steps_visible P A hp] at v
      rw [raw_cons,steps]
      change A s ((raw A w * P) x) - P (A s (P (steps P A w x))) ∈ U
      rw [steps_visible P A hp]
      simpa only [sub_add_sub_cancel] using U.add_mem u v
  intro w
  unfold Good
  apply LinearMap.ext
  intro x
  have t := LinearMap.mem_ker.mp (cert.1 (diff w x))
  rw [map_sub,steps_visible P A hp,sub_eq_zero] at t
  exact t

theorem invariant_iff (hp : P * P = P) :
    (∀ w, Good P A w) ↔ ∃ U : Submodule ℂ V, Safe P A U :=
  ⟨necessary P A hp,by rintro ⟨_,e⟩; exact sufficient P A hp e⟩

theorem mem_pool (w : List S) (ne : w ≠ []) (v : V) :
    dark P A w v ∈ pool P A :=
  (show LinearMap.range (dark P A w) ≤ pool P A from le_iSup₂_of_le w ne le_rfl)
    (LinearMap.mem_range.mpr ⟨v,rfl⟩)

/-- The span of dark paths lies inside any valid certificate. -/
theorem pool_le {U : Submodule ℂ V} (cert : Safe P A U) : pool P A ≤ U := by
  refine iSup₂_le fun w ne y hy => ?_
  obtain ⟨v,rfl⟩ := LinearMap.mem_range.mp hy
  clear hy
  induction w with
  | nil => exact (ne rfl).elim
  | cons s w ih =>
    by_cases e : w = []
    · subst w
      exact cert.2.1 s (LinearMap.mem_range.mpr ⟨v,rfl⟩)
    have mem := Submodule.mem_comap.mp (cert.2.2 s (ih e))
    have z := LinearMap.mem_ker.mp (cert.1 mem)
    change A s (dark P A w v) - P (A s (dark P A w v)) ∈ U
    rw [z,sub_zero]
    exact mem

theorem no_return (hp : P * P = P) (good : ∀ w, Good P A w) : NoReturn P A := by
  obtain ⟨U,e⟩ := necessary P A hp good
  intro s w ne
  apply LinearMap.ext
  intro v
  have t := pool_le P A e (mem_pool P A w ne v)
  exact LinearMap.mem_ker.mp (e.1 (Submodule.mem_comap.mp (e.2.2 s t)))

theorem pool_safe (hp : P * P = P) (test : NoReturn P A) : Safe P A (pool P A) := by
  refine ⟨?_,?_,?_⟩
  · refine iSup₂_le fun w ne y hy => ?_
    obtain ⟨v,rfl⟩ := LinearMap.mem_range.mp hy
    cases w with
    | nil => exact (ne rfl).elim
    | cons s w =>
      change P (A s (dark P A w v) - P (A s (dark P A w v))) = 0
      rw [map_sub,P_fix P hp,sub_self]
  · intro s
    exact le_iSup₂_of_le [s] (by simp) le_rfl
  · intro s
    refine iSup₂_le fun w ne y hy => ?_
    obtain ⟨v,rfl⟩ := LinearMap.mem_range.mp hy
    apply Submodule.mem_comap.mpr
    have z : P (A s (dark P A w v)) = 0 := by
      change (P * A s * dark P A w) v = 0
      rw [test s w ne]
      rfl
    have mem : A s (dark P A w v) - P (A s (dark P A w v)) ∈ pool P A :=
      mem_pool P A (s::w) (by simp) v
    rwa [z,sub_zero] at mem

theorem criterion (hp : P * P = P) :
    (∀ w, Good P A w) ↔ NoReturn P A :=
  ⟨no_return P A hp, fun t => sufficient P A hp (pool_safe P A hp t)⟩

theorem canonical (hp : P * P = P) (good : ∀ w, Good P A w) :
    IsLeast {U : Submodule ℂ V | Safe P A U} (pool P A) :=
  ⟨pool_safe P A hp (no_return P A hp good),fun _ h => pool_le P A h⟩

end
end HiddenReturns
