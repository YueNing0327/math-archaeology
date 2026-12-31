/-
SPDX-License-Identifier: Apache-2.0
Fractional/whole-table separation in every dimension from four onwards.
The base case is independently verified in the neighbouring integrality directory.
Developed with OpenAI Codex.
-/
import Sharp
import Dimension
import Transport
import Menu
import Prices

open Finset PI8AProofPI8Reduction
open scoped Classical
open DeskSeparation (Comp)

namespace DeskLift
noncomputable section

/-- The same singleton anchor is usable for the fractional witness and
the deterministic witness with one additional two-literal message. -/
def Stage (n : ℕ) (X : Type) [Fintype X] (H : Set (F X)) : Prop :=
  Fintype.card X = n ∧ H.ncard = 2*n + 1 ∧ VCtwo H ∧ ¬ Comp H 1 ∧
    ∃ (a b : F X) (j : X), a ∈ H ∧ b ∈ H ∧ a ≠ b ∧ (∀ i, i ≠ j → a i = b i) ∧
      (∃ w : Tab X, W H 1 w ∧ Half w ∧ w (anchor a j) a = 1) ∧
      ∃ (e : Y X) (d : Decoder X), e.card = 2 ∧ Wins H (extra e) d ∧ d (anchor a j) = a

section Base
open DeskSeparation Axis Word

theorem base_card : H.ncard = 9 := by
  have inj : Function.Injective bit := by
    have h : ∀ x y, (∀ i, bit x i = bit y i) → x = y := by decide
    exact fun x y e => h x y (congrFun e)
  rw [H,Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card]
  decide

theorem base_fix : patched (anchor (bit P) d) = bit P := by
  have ne : send (some (d,true)) ≠ fixKey := by decide
  change patched (send (some (d,true))) = bit P
  simp only [patched,ite_eq_right ne,best,read_send]
  rfl

theorem base_wins : Wins H (extra fixKey) patched := by
  intro s hs
  obtain ⟨m,sub,am,h⟩ := patch_ok s ((mem_rows s).mpr hs)
  exact ⟨m,mem_avail.mpr ⟨sub,am⟩,h⟩

theorem base : Stage 4 Axis H := by
  refine ⟨by decide,base_card,base_vc,no_comp,bit P,bit A,d,⟨P,rfl⟩,⟨A,rfl⟩,
    ?_,?_,⟨frac,feasible,base_half,fixed⟩,fixKey,patched,by decide,base_wins,base_fix⟩
  · exact fun eq => Bool.false_ne_true (congrFun eq.symm d)
  · decide

end Base

theorem step {n : ℕ} {X : Type} [Fintype X] {H : Set (F X)} (s : Stage n X H) :
    ∃ K, Stage (n+1) (Option X) K := by
  obtain ⟨cx,ch,v,no,a,b,j,ha,hb,ne,adj,⟨w,hw,half,wa⟩,e,d,ce,win,da⟩ := s
  obtain ⟨fw,fixed⟩ := fractional_step le_rfl ha hb adj hw wa
  refine ⟨expand H a b,?_,?_,preserve_vc ha hb v,fun h => no (restrict_comp h),
    ext true a,ext true b,some j,Or.inl rfl,Or.inr (Or.inl rfl),
    fun eq => ne (ext_inj true eq),?_,⟨_,fw,half_preserved half _ _,fixed⟩,old e,carry d (anchor a j) b,
    ?_,?_,?_⟩
  · simp [cx]
  · rw [expand_card ne,ch]; omega
  · rintro (_|i) hi
    · rfl
    · exact adj i (fun h => hi (congrArg some h))
  · rw [card_old,ce]
  · refine carry_menu (extra_extends e) ha hb adj (Or.inl ?_) win da
    simp [anchor]
  · rw [← old_anchor]
    exact carry_fixed da

theorem stages (t : ℕ) : ∃ (X : Type) (fx : Fintype X) (H : Set (F X)),
    @Stage (4+t) X fx H := by
  induction t with
  | zero => exact ⟨DeskSeparation.Axis, inferInstance, DeskSeparation.H, base⟩
  | succ t ih =>
    obtain ⟨X,fx,H,hs⟩ := ih
    obtain ⟨K,hk⟩ := @step _ X fx H hs
    exact ⟨Option X, inferInstance, K, hk⟩

theorem min_width {X : Type} {H : Set (F X)} (no : ¬ Comp H 1) (yes : Comp H 2) :
    IsLeast {k : ℕ | Comp H k} 2 := by
  refine ⟨yes,?_⟩
  rintro k ⟨enc,dec,h⟩
  by_contra! hk
  apply no
  refine ⟨enc,dec,?_⟩
  intro s hs
  obtain ⟨sub,n,g⟩ := h s hs
  exact ⟨sub,by omega,g⟩

/-- Every n ≥ 4 admits a class of VC dimension 2 with 2n+1 concepts.
Station W has a half-integral solution at its minimum width 1.
Deterministic encoding needs width 2,
and adding just one specified exceptional two-literal message suffices. -/
theorem all_dimensions (n : ℕ) (hn : 4 ≤ n) :
    ∃ (X : Type) (fx : Fintype X) (H : Set (F X)),
      @Fintype.card X fx = n ∧ H.ncard = 2*n + 1 ∧ VCtwo H ∧
      (∃ w, @W X fx H 1 w ∧ Half w) ∧ IsLeast {k : ℕ | ∃ w, @W X fx H k w} 1 ∧
      ¬ Comp H 1 ∧ IsLeast {k : ℕ | Comp H k} 2 ∧
      ∃ (e : Y X) (d : Decoder X), e.card = 2 ∧ Wins H (extra e) d := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨X,fx,H,cx,ch,v,no,a,b,j,ha,hb,ne,_,⟨w,hw,half,_⟩,e,d,ce,win,_⟩ := stages t
  exact ⟨X,fx,H,cx,ch,v,⟨w,hw,half⟩,fractional_min ha hb ne ⟨w,hw⟩,
    no,min_width no (comp_two ce win),e,d,ce,win⟩

end
end DeskLift
