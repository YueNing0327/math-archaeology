/-
SPDX-License-Identifier: Apache-2.0
The exact minimum test set for black-box word-equality tests.
-/
import Needle
namespace HiddenReturns.Suite
open Module
noncomputable section

variable {S : Type}

def Complete (h : ℕ) (T : Set (List S)) : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (P : End ℂ V)
    [FiniteDimensional ℂ (LinearMap.ker P)] (A : S → End ℂ V),
    P * P = P → finrank ℂ (LinearMap.ker P) ≤ h →
    (∀ w ∈ T, Good P A w) → ∀ w, Good P A w

/-- Universal test suites for a hidden dimension *at most* h. -/
theorem complete_iff (h : ℕ) (T : Set (List S)) :
    Complete h T ↔ ∀ w : List S, 2 ≤ w.length → w.length ≤ h+1 → w ∈ T := by
  classical
  constructor
  · intro test w hw le
    by_contra notin
    obtain ⟨F,_,_,_,hF⟩ := Needle.prescribed w hw
    let k := w.length-1
    have hp : Blocks.endo (BlindChain.P k) * Blocks.endo (BlindChain.P k) =
        Blocks.endo (BlindChain.P k) := by rw [← map_mul,BlindChain.proj]
    have dim : finrank ℂ (LinearMap.ker (Blocks.endo (BlindChain.P k))) ≤ h := by
      rw [BlindChain.dim]
      dsimp [k]
      omega
    have bad := test (Blocks.endo (BlindChain.P k)) (fun s => Blocks.endo (F s)) hp dim
      (fun r mem => (hF r).mpr (by rintro rfl; exact notin mem)) w
    exact (hF w).mp bad rfl
  · intro tests V _ _ P _ A hp dim check
    apply (window P A hp).mp
    intro w hw
    by_cases lo : 2 ≤ w.length
    · exact check w (tests w lo (le_trans hw (Nat.succ_le_succ dim)))
    cases w with
    | nil => exact good_nil _ _ hp
    | cons s u =>
      cases u with
      | cons _ _ => simp at lo
      | nil => simp only [Good,steps,raw_cons,raw_nil,mul_one,mul_assoc,hp]

variable (S) [DecidableEq S] [Fintype S]

def layer (k : ℕ) : Finset (List S) :=
  (Finset.univ : Finset (Fin k → S)).image List.ofFn

theorem mem_layer (k : ℕ) (w : List S) : w ∈ layer S k ↔ w.length = k := by
  constructor
  · intro hw
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hw
    exact List.length_ofFn
  · rintro rfl
    exact Finset.mem_image.mpr ⟨w.get,Finset.mem_univ _,List.ofFn_get _⟩

def least (h : ℕ) := (Finset.Icc 2 (h+1)).biUnion (layer S)

theorem least_iff (h : ℕ) (T : Finset (List S)) :
    Complete h (T : Set (List S)) ↔ least S h ⊆ T := by
  rw [complete_iff]
  constructor
  · intro f w hw
    obtain ⟨k,hk,eq⟩ := Finset.mem_biUnion.mp hw
    rw [mem_layer] at eq
    subst k
    exact f w (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
  · intro f w lo hi
    exact f (Finset.mem_biUnion.mpr ⟨_,Finset.mem_Icc.mpr ⟨lo,hi⟩,(mem_layer S _ w).mpr rfl⟩)

theorem size (h : ℕ) :
    (least S h).card = ∑ k ∈ Finset.Icc 2 (h+1), Fintype.card S ^ k := by
  unfold least
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro k _
    unfold layer
    rw [Finset.card_image_of_injective _ List.ofFn_injective,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  · intro i _ j _ neq
    apply Finset.disjoint_left.mpr
    intro w hi hj
    exact neq (((mem_layer S i w).mp hi).symm.trans ((mem_layer S j w).mp hj))

theorem optimal (h : ℕ) :
    IsLeast {c : ℕ | ∃ T : Finset (List S), Complete h (T : Set (List S)) ∧ T.card = c}
      (∑ k ∈ Finset.Icc 2 (h+1), Fintype.card S ^ k) := by
  rw [← size S h]
  refine ⟨⟨least S h,(least_iff _ _ _).mpr (Finset.Subset.refl _),rfl⟩,?_⟩
  rintro _ ⟨T,c,rfl⟩
  exact Finset.card_le_card ((least_iff _ _ _).mp c)

end
end HiddenReturns.Suite
