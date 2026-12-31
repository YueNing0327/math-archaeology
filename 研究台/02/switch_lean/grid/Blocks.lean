/- SPDX-License-Identifier: Apache-2.0
   Independent replacement on each prescribed segment without extra switches. -/
import Tickets
import Hidden

noncomputable section
namespace GridProbe
open WordProbe
variable {V W : Type*}
abbrev Schedule (V : Type*) := List (ℕ × V)

def expand : Schedule V → List V
  | [] => []
  | (t,x) :: s => List.replicate t x ++ expand s

def RealRuns (s : Schedule V) : Prop := ∀ b ∈ s, 0 < b.1

def shape (s : Schedule V) := s.map Prod.fst

lemma length_expand (s : Schedule V) : (expand s).length = (shape s).sum := by
  induction s with
  | nil => rfl
  | cons b s ih => cases b; simp [expand,shape,ih]

lemma blocks (x : V) (l : List V) :
    ∃ (t : ℕ) (s : Schedule V), 0 < t ∧ expand ((t,x)::s) = x::l ∧
      s.length = rest x l ∧ RealRuns s := by
  classical
  induction l generalizing x with
  | nil => exact ⟨1,[],by decide,rfl,rfl,by simp [RealRuns]⟩
  | cons y l ih =>
    obtain ⟨n,s,pos,w,len,good⟩ := ih y
    by_cases e : x = y
    · subst y
      refine ⟨n+1,s,by omega,?_,by simp [rest,len],good⟩
      simpa [expand,List.replicate_succ] using congrArg (List.cons x) w
    · refine ⟨1,(n,y)::s,by decide,?_,by simp [rest,e,len,add_comm],?_⟩
      · change x :: expand ((n,y)::s) = _
        rw [w]
      · intro b hb
        rcases List.mem_cons.mp hb with h|h
        · subst b;exact pos
        · exact good b h

theorem decompose (w : List V) (len : 0 < w.length) :
    ∃ s : Schedule V, expand s = w ∧ s.length = switches w + 1 ∧ RealRuns s := by
  obtain ⟨x,l,rfl⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp len)
  obtain ⟨t,s,pos,w,len,good⟩ := blocks x l
  refine ⟨(t,x)::s,w,by simp [len,switches],?_⟩
  intro b hb
  rcases List.mem_cons.mp hb with h|h
  · subst b;exact pos
  · exact good b h

lemma expand_map (f : V → W) (s : Schedule V) :
    (expand s).map f = expand (s.map fun r => (r.1,f r.2)) := by
  induction s with
  | nil => rfl
  | cons b s ih => cases b;simp [expand,ih]

lemma switches_rep (x : V) (t : ℕ) (l : List V) :
    switches (List.replicate (t+1) x ++ l) = switches (x::l) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ,List.cons_append, List.replicate_succ,
        List.cons_append,cons_same,← List.cons_append,← List.replicate_succ]
    exact ih

lemma switches_expand (s : Schedule V) :
    switches (expand s) ≤ s.length-1 := by
  induction s with
  | nil => simp [expand,switches]
  | cons b s ih =>
    obtain ⟨t,x⟩ := b
    cases t with
    | zero =>
      simp only [expand,List.replicate_zero,List.nil_append,List.length_cons]
      omega
    | succ t =>
      rw [expand,switches_rep]
      by_cases e : s=[]
      · subst s
        simp [expand,switches,rest]
      · have := cons_le x (expand s)
        have := List.length_pos_iff.mpr e
        rw [List.length_cons]
        omega

variable {m : ℕ} {T : List (Vec m) → ℚ}
def legal (R : ℕ → ℕ) (s : Schedule (Vec m)) : Prop :=
  ∀ a ∈ s, Ticket (R a.1) a.2

theorem replace_blocks (h : LinearSlots T)
    (R : ℕ → ℕ) (p : List (Vec m)) (s : Schedule (Vec m))
    (mass : ∀ a ∈ s, UnitMass a.2) (room : ∀ a ∈ s, a.1 ≤ R a.1)
    (live : T (p ++ expand s) ≠ 0) :
    ∃ z : Schedule (Vec m), shape z = shape s ∧ legal R z ∧ T (p ++ expand z) ≠ 0 := by
  induction s generalizing p with
  | nil => exact ⟨[],rfl,by simp [legal],live⟩
  | cons b s ih =>
    obtain ⟨t,x⟩ := b
    rw [expand,← List.append_assoc] at live
    obtain ⟨a,ticket,na⟩ :=
      replace h p (expand s) (mass (t,x) (by simp)) live (room (t,x) (by simp))
    obtain ⟨q,sh,ok,nz⟩ :=
      ih _ (fun b hb => mass b (by simp [hb])) (fun b hb => room b (by simp [hb])) na
    refine ⟨(t,a)::q,?_,?_,by rw [expand,← List.append_assoc];exact nz⟩
    · simp only [shape,List.map_cons]
      exact congrArg (List.cons t) sh
    · intro b hb
      rcases List.mem_cons.mp hb with hb'|hb'
      · subst b; exact ticket
      · exact ok b hb'

lemma shape_transfer {a : Schedule V} {b : Schedule W} (eq : shape a = shape b)
    (hb : RealRuns b) : RealRuns a := by
  intro x hx
  have mem : x.1 ∈ shape a := List.mem_map_of_mem hx
  rw [eq] at mem
  obtain ⟨y,hy,e⟩ := List.mem_map.mp mem
  exact e ▸ hb y hy

end GridProbe
