/-
SPDX-License-Identifier: Apache-2.0
Public randomness: transfer the performance of a weighted list of whole tables.
No numerical assumption about the value of any game is needed.
Developed with OpenAI Codex.
-/
import SharedTower

open Finset PI8AProofPI8Reduction
open scoped Classical

namespace DeskLift
noncomputable section
variable {X : Type}

def Hit (d : Decoder X) (s : Y X) : Prop :=
  ∃ m ∈ available (cap 1) s, fits s (d m)

def project (d : Decoder (Option X)) : Decoder X := fun m => rest (d (old m))

theorem project_hit {s : Y X} {d : Decoder (Option X)} (win : Hit d (old s)) :
    Hit (project d) s := by
  obtain ⟨m,hm,fit⟩ := win
  obtain ⟨sub,km⟩ := mem_avail.mp hm
  have eq : old (pull m) = m := by
    refine Subset.antisymm (old_iff.mpr (Subset.refl _)) ?_
    rintro ⟨_|i,c⟩ hz
    · exact (none_old _ _ (sub hz)).elim
    · exact (mem_old ..).mpr ((mem_pull ..).mpr hz)
  refine ⟨pull m,mem_avail.mpr ⟨?_,?_⟩,?_⟩
  · rintro ⟨i,c⟩ hz
    exact (mem_old ..).mp (sub ((mem_pull ..).mp hz))
  · unfold cap at *
    rwa [← card_old,eq]
  · unfold project
    rw [eq]
    simpa only [pull_old] using pull_fits fit

/-- The designated message can be *empty* or the specified singleton.
Its decoder can point to either endpoint: no common orientation is required. -/
def Portable (s : Spine) (d : Decoder s.X) : Prop :=
  ∃ M, (M ⊆ anchor s.a s.j ∧ d M = s.a) ∨ (M ⊆ anchor s.b s.j ∧ d M = s.b)

theorem carry_hit {H : Set (F X)} {a b : F X} {j : X}
    {s : Y (Option X)} {d : Decoder X} {M : Y X}
    (agree : ∀ i, i ≠ j → a i = b i)
    (key : M ⊆ anchor a j) (output : d M = a)
    (hs : realS (expand H a b) s) (hit : Hit d (pull s)) :
    Hit (carry d M b) s := by
  by_cases one : (none,true) ∈ s
  · rcases upper agree hs one with f|⟨sub,f⟩
    · exact ⟨fresh true,mem_avail.mpr ⟨singleton_subset_iff.mpr one,
         (cap_extends le_rfl).add true⟩,by simpa [carry] using f⟩
    · have mm : old M ⊆ s := old_iff.mpr (key.trans (old_iff.mp sub))
      have small : M.card ≤ 1 := (card_le_card key).trans (by simp [anchor])
      refine ⟨old M,mem_avail.mpr ⟨mm,(cap_extends le_rfl).keep M small⟩,?_⟩
      rwa [carry_fixed output]
  · obtain ⟨m,hm,hf⟩ := hit
    refine ⟨_,route_mem (cap_extends le_rfl) M hm,?_⟩
    rw [carry_route]
    exact moved_fits one hf

theorem portable_step {s : Spine} {d : Decoder s.X}
    (adj : ∀ i, i ≠ s.j → s.a i = s.b i) (p : Portable s d) :
    ∃ e : Decoder s.extend.X, Portable s.extend e ∧
      ∀ r, realS s.extend.H r → Hit d (pull r) → Hit e r := by
  obtain ⟨M,⟨sub,out⟩|⟨sub,out⟩⟩ := p
  · refine ⟨carry d M s.b,⟨old M,Or.inl ⟨?_,carry_fixed out⟩⟩,
        fun _ hr hit => carry_hit adj sub out hr hit⟩
    change old M ⊆ anchor (ext true s.a) (some s.j)
    rwa [← old_anchor,old_iff,pull_old]
  · refine ⟨carry d M s.a,⟨old M,Or.inr ⟨?_,carry_fixed out⟩⟩,?_⟩
    · change old M ⊆ anchor (ext true s.b) (some s.j)
      rwa [← old_anchor,old_iff,pull_old]
    · intro r hr hit
      have swap : expand s.H s.b s.a = expand s.H s.a s.b := Set.insert_comm _ _ _
      exact carry_hit (H:=s.H) (fun i h => (adj i h).symm) sub out (by rwa [swap]) hit

variable {I : Type} [Fintype I]

/-- The nonnegative ticket weights need not sum to one.
For unit tickets q is the guaranteed number of successful tickets per sample. -/
def Guarantee (H : Set (F X)) (T : I → Decoder X) (w : I → ℝ) (q : ℝ) : Prop :=
  ∀ r, realS H r → q ≤ ∑ i, if Hit (T i) r then w i else 0

theorem score_mono {Y' : Type} {d : Decoder X} {e : Decoder Y'} {r : Y X} {s : Y Y'}
    {z : ℝ} (nz : 0 ≤ z) (h : Hit d r → Hit e s) :
    (if Hit d r then z else 0) ≤ (if Hit e s then z else 0) := by
  split
  · rename_i f
    rw [ite_eq_left (h f)]
  · split <;> first | exact nz | exact le_rfl

theorem lift_guarantee {s : Spine} {T : I → Decoder s.X} {w : I → ℝ} {q : ℝ}
    (ha : s.a ∈ s.H) (hb : s.b ∈ s.H) (adj : ∀ i, i ≠ s.j → s.a i = s.b i)
    (nw : ∀ i, 0 ≤ w i) (p : ∀ i, Portable s (T i)) (g : Guarantee s.H T w q) :
    ∃ U : I → Decoder s.extend.X, (∀ i, Portable s.extend (U i)) ∧
        Guarantee s.extend.H U w q := by
  choose U portable win using fun i => portable_step adj (p i)
  refine ⟨U,portable,?_⟩
  intro r hr
  refine (g _ (pull_real ha hb hr)).trans ?_
  exact sum_le_sum (fun i _ => score_mono (nw i) (win i r hr))

theorem project_guarantee {H : Set (F X)} {a b : F X}
    {T : I → Decoder (Option X)} {w : I → ℝ} {q : ℝ}
    (nw : ∀ i, 0 ≤ w i) (g : Guarantee (expand H a b) T w q) :
    Guarantee H (fun i => project (T i)) w q := by
  intro r hr
  refine (g _ (old_real a b hr)).trans ?_
  exact sum_le_sum (fun i _ => score_mono (nw i) project_hit)

/-- A base ticket construction that admits anchors gives the same
guarantee in every higher dimension, with unchanged weights. -/
theorem shared_lower {w : I → ℝ} {q : ℝ} (nw : ∀ i, 0 ≤ w i)
    (h : ∃ T : I → Decoder start.X, (∀ i, Portable start (T i)) ∧ Guarantee start.H T w q)
    (t : ℕ) :
    ∃ T : I → Decoder (shared t).X, (∀ i, Portable (shared t) (T i)) ∧
        Guarantee (shared t).H T w q := by
  induction t with
  | zero => exact h
  | succ t ih =>
    obtain ⟨T,p,g⟩ := ih
    obtain ⟨_,_,_,_,ha,hb,_,adj,_⟩ := shared_good t
    exact lift_guarantee ha hb adj nw p g

/-- Conversely, any guarantee upstairs descends, with no anchor hypothesis
and no restriction on the decoder outputs. -/
theorem shared_upper {w : I → ℝ} {q : ℝ} (nw : ∀ i, 0 ≤ w i) (t : ℕ)
    (h : ∃ T : I → Decoder (shared t).X, Guarantee (shared t).H T w q) :
    ∃ T : I → Decoder start.X, Guarantee start.H T w q := by
  induction t with
  | zero => exact h
  | succ t ih =>
    obtain ⟨T,g⟩ := h
    exact ih ⟨_,project_guarantee (H:=(shared t).H) (a:=(shared t).a) (b:=(shared t).b)
               (T:=T) nw g⟩

end
end DeskLift
