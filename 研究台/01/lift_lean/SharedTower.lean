/-
SPDX-License-Identifier: Apache-2.0
The edge 0100--0000, also used by the public-randomness model.
Developed with OpenAI Codex.
-/
import BalancedStep
import Tower

open PI8AProofPI8Reduction
open scoped Classical
open DeskSeparation (Comp)
namespace DeskLift
noncomputable section
variable {X : Type}

/-- In the balanced case x=y=1/2, half-integrality persists. -/
theorem half_balanced {w : Tab X} (hw : Half w) (a b : F X) (j : X) :
    Half (balanced w a b j (1/2) (1/2)) := by
  intro m g
  have val (x y : F (Option X)) : blend (1/2) (1/2) x y g = 0 ∨
      blend (1/2) (1/2) x y g = (1:ℝ)/2 ∨ blend (1/2) (1/2) x y g = 1 := by
    unfold blend point
    split_ifs <;> norm_num
  unfold balanced
  split
  · apply val
  · split
    · apply val
    · unfold tilt; split <;> first | apply hw | exact Or.inl rfl

/-- A concrete family, not merely existential witnesses. Coordinates arising
from Option are written last in the companion Python convention. -/
structure Spine where
  X : Type
  fx : Fintype X
  H : Set (F X)
  a : F X
  b : F X
  j : X
  exception : Y X

def Spine.extend (s : Spine) : Spine := by
  letI := s.fx
  exact ⟨Option s.X,inferInstance,expand s.H s.a s.b,ext true s.a,ext true s.b,
         some s.j,old s.exception⟩

def Spine.Good (s : Spine) (n : ℕ) : Prop :=
  @Fintype.card s.X s.fx = n ∧ s.H.ncard = 2*n + 1 ∧ VCtwo s.H ∧ ¬ Comp s.H 1 ∧
    s.a ∈ s.H ∧ s.b ∈ s.H ∧ s.a ≠ s.b ∧ (∀ i, i ≠ s.j → s.a i = s.b i) ∧
      (∃ w : Tab s.X, @W s.X s.fx s.H 1 w ∧ Half w ∧
        w (anchor s.a s.j) s.a = 1/2 ∧ w (anchor s.b s.j) s.b = 1/2) ∧
      s.exception.card = 2 ∧ ∃ d : Decoder s.X, Wins s.H (extra s.exception) d ∧
        d (anchor s.a s.j) = s.a

theorem Spine.next {s : Spine} {n : ℕ} (h : s.Good n) : s.extend.Good (n+1) := by
  let _ := s.fx
  obtain ⟨cx,ch,v,no,ha,hb,ne,adj,⟨w,hw,half,wa,wb⟩,ce,d,win,da⟩ := h
  obtain ⟨fw,fa,fb⟩ := balanced_step le_rfl ha hb adj hw wa wb (by norm_num)
  unfold Good extend
  dsimp only
  refine ⟨?_,?_,preserve_vc ha hb v,fun p => no (restrict_comp p),
    Or.inl rfl,Or.inr (Or.inl rfl),fun e => ne (ext_inj true e),?_,
    ⟨_,fw,half_balanced half _ _ _,fa,fb⟩,?_,carry d (anchor s.a s.j) s.b,?_,?_⟩
  · rw [Fintype.card_option,cx]
  · rw [expand_card ne,ch]; omega
  · rintro (_|i) hi
    · rfl
    · exact adj i (fun eq => hi (congrArg some eq))
  · rw [card_old,ce]
  · refine carry_menu (extra_extends s.exception) ha hb adj (Or.inl ?_) win da
    simp [anchor]
  · rw [← old_anchor]
    exact carry_fixed da

section
open DeskSeparation Axis Word

def start : Spine := ⟨Axis,inferInstance,H,bit R,bit A,b,fixKey⟩

theorem start_good : start.Good 4 := by
  have ha : frac (send (some (b,true))) (bit R) = 1/2 := by
    have n : bit R ≠ bit T := fun e => Bool.false_ne_true (congrFun e a)
    norm_num [frac,pair,n]
  have hb : frac (send (some (b,false))) (bit A) = 1/2 := by
    have n : bit A ≠ bit B := fun e => Bool.false_ne_true (congrFun e a)
    norm_num [frac,pair,n]
  have he : patched (send (some (b,true))) = bit R := by
    have ne : send (some (b,true)) ≠ fixKey := by decide
    simp only [patched,ite_eq_right ne,best,read_send]
    rfl
  unfold Spine.Good start
  dsimp only
  refine ⟨by decide,base_card,base_vc,no_comp,⟨R,rfl⟩,⟨A,rfl⟩,?_,?_,
          ⟨frac,feasible,base_half,ha,hb⟩,by decide,patched,base_wins,he⟩
  · exact fun eq => Bool.false_ne_true (congrFun eq.symm b)
  · decide

end

def shared : ℕ → Spine
  | 0 => start
  | t+1 => (shared t).extend

theorem shared_good (t : ℕ) : (shared t).Good (4+t) := by
  induction t with
  | zero => exact start_good
  | succ _ ih => exact Spine.next ih

/-- This statement concerns W and a single deterministic table, not the
value of the game over distributions of entire tables. -/
theorem shared_prices (t : ℕ) :
    let s := shared t
    @Fintype.card s.X s.fx = 4+t ∧ s.H.ncard = 2*(4+t)+1 ∧ VCtwo s.H ∧
    (∃ w, @W s.X s.fx s.H 1 w ∧ Half w) ∧
    IsLeast {k : ℕ | ∃ w, @W s.X s.fx s.H k w} 1 ∧
    ¬ Comp s.H 1 ∧ IsLeast {k : ℕ | Comp s.H k} 2 ∧
    s.exception.card = 2 ∧ ∃ d, Wins s.H (extra s.exception) d := by
  let _ := (shared t).fx
  obtain ⟨cx,ch,v,no,ha,hb,ne,_,⟨w,hw,half,_⟩,ce,d,win,_⟩ := shared_good t
  exact ⟨cx,ch,v,⟨w,hw,half⟩,fractional_min ha hb ne ⟨w,hw⟩,
    no,min_width no (comp_two ce win),ce,d,win⟩

end
end DeskLift
