/-
SPDX-License-Identifier: Apache-2.0
Link oriented binary switches to a shortest marked directed cycle.
-/
import Conjectures.FiveFlow.ReachableUnitCurrent
import Conjectures.FiveFlow.CutDualCurrent
import Conjectures.CaccettaHaggkvist.CycleExtraction
open Finset
namespace MarkedCycle

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (t h : E → V)

def div (f : E → ℤ) (v : V) : ℤ :=
  ∑ e, ((if t e = v then f e else 0) - (if h e = v then f e else 0))

def allowed (S : Finset E) (f : E → ℤ) : Prop :=
  ∀ e, f e = 0 ∨ (f e = 1 ∧ e ∈ S)

def Move (S : Finset E) (d : E) (f : E → ℤ) : Prop :=
  allowed S f ∧ f d = 1 ∧ ∀ v, div t h f v = 0

def Arc (S : Finset E) (x y : V) : Prop :=
  ∃ e ∈ S, t e = x ∧ h e = y

def Ring (S : Finset E) (d : E) (l : ℕ) : Prop :=
  d ∈ S ∧ 2 ≤ l ∧ ∃ g : ℕ → V,
    g 0 = t d ∧ g 1 = h d ∧ g l = t d ∧
    (∀ i < l, Arc t h S (g i) (g (i+1))) ∧ Set.InjOn g (Set.Iio l)

def unit (d : E) : E → ℤ := fun e => if e = d then 1 else 0

omit [Fintype V] in
theorem div_unit (d : E) (v : V) :
    div t h (unit d) v = (if t d = v then 1 else 0) - (if h d = v then 1 else 0) := by
  unfold div
  rw [sum_eq_single d]
  · simp [unit]
  · intro e _ he
    simp [unit, he]
  · simp

omit [Fintype V] [DecidableEq E] in
theorem div_add (a b : E → ℤ) (v : V) :
    div t h (a + b) v = div t h a v + div t h b v := by
  unfold div
  rw [← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  simp only [Pi.add_apply]
  split_ifs <;> ring

theorem switch_iff_return (S : Finset E) (d : E) :
    (∃ f, Move t h S d f) ↔
      d ∈ S ∧ Relation.ReflTransGen (Arc t h (S.erase d)) (h d) (t d) := by
  let p := fun e => e ∈ S.erase d
  let q := fun (_ : E) => False
  let A := fun x y => ∃ e, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
  have eq : A = Arc t h (S.erase d) := by
    funext x y
    simp [A,p,q,Arc]
  constructor
  · rintro ⟨f,hf,hd,z⟩
    have dm : d ∈ S := (Or.resolve_left (hf d) (by omega)).2
    refine ⟨dm, ?_⟩
    rw [← eq]
    let a := f - unit d
    apply Conjectures.FiveFlow.CutDualCurrent V E t h p q (h d) (t d) a
    constructor
    · intro e
      by_cases he : e = d
      · left; simp [a,he,hd,unit]
      · rcases hf e with hf0|⟨hf1,hem⟩
        · left; simp [a,he,unit,hf0]
        · exact Or.inr (Or.inl ⟨by simp [a,he,unit,hf1],mem_erase.mpr ⟨he,hem⟩⟩)
    · intro v
      change div t h a v = _
      have u := div_add t h a (unit d) v
      rw [show a + unit d = f from sub_add_cancel f _, z, div_unit] at u
      omega
  · rintro ⟨dm,ret⟩
    rw [← eq] at ret
    obtain ⟨a,ha,bd⟩ := Conjectures.FiveFlow.ReachableUnitCurrent V E t h p q (h d) (t d) ret
    have hu : ∀ e, a e = 0 ∨ (a e = 1 ∧ e ∈ S.erase d) := by
      intro e
      rcases ha e with z|p'|q'
      · exact .inl z
      · exact .inr p'
      · exact False.elim q'.2
    have ad : a d = 0 := (hu d).resolve_right fun x => notMem_erase _ _ x.2
    refine ⟨a + unit d,?_,by simp [ad,unit],?_⟩
    · intro e
      by_cases he : e = d
      · right; simp [he,ad,unit,dm]
      · rcases hu e with heq|⟨heq,hem⟩
        · left; simp [unit,he,heq]
        · right; exact ⟨by simp [unit,he,heq],mem_of_mem_erase hem⟩
    · intro v
      have hl := bd v
      change div t h a v = _ at hl
      rw [div_add, div_unit, hl]
      omega

omit [Fintype V] [DecidableEq V] in
private theorem rt_walk (R : V → V → Prop) {x y : V} (r : Relation.ReflTransGen R x y) :
    ∃ m : ℕ, ∃ g : ℕ → V, g 0 = x ∧ g m = y ∧ ∀ i < m, R (g i) (g (i+1)) := by
  induction r with
  | refl => exact ⟨0,fun _ => x,rfl,rfl,by simp⟩
  | @tail b c _ bc ih =>
    obtain ⟨m,g,g0,gm,step⟩ := ih
    refine ⟨m+1,fun i => if i ≤ m then g i else c,by simp [g0],by simp,?_⟩
    intro i hi
    by_cases he : i = m
    · subst i; simpa [gm] using bc
    · simpa only [ite_eq_left (show i ≤ m by omega),ite_eq_left (show i+1 ≤ m by omega)]
        using step i (by omega)

theorem marked (loop : ∀ e, t e ≠ h e) {S : Finset E} {d : E} {f : E → ℤ}
    (ok : Move t h S d f) :
    ∃ l, Ring t h S d l ∧ l ≤ S.card ∧ l ≤ Fintype.card V := by
  let _ : Nonempty V := ⟨t d⟩
  obtain ⟨dm,ret⟩ := (switch_iff_return t h S d).mp ⟨f,ok⟩
  obtain ⟨m,g,g0,gm,gs⟩ := rt_walk _ ret
  have nl : ∀ x, ¬Arc t h S x x := by
    rintro x ⟨e,_,et,eh⟩
    exact loop e (et.trans eh.symm)
  have ext := (Conjectures.CaccettaHaggkvist.CycleExtraction 0 V (Arc t h S) nl).2
  obtain ⟨l,hl,_,⟨w,w0,w1,wl,ws,wi⟩,_⟩ :=
    ext (t d) (h d) m ⟨d,dm,rfl,rfl⟩ ⟨g,g0,gm,by
      intro j hj
      obtain ⟨e,he,et,eh⟩ := gs j hj
      exact ⟨e, mem_of_mem_erase he,et,eh⟩⟩
  have key : (range l).image w ⊆ S.image t := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨e,he,et,_⟩ := ws i (mem_range.mp hi)
    exact mem_image.mpr ⟨e,he,et⟩
  have ic : ((range l).image w).card = l := by
    rw [card_image_of_injOn, card_range]
    exact fun i hi j hj => wi (mem_range.mp hi) (mem_range.mp hj)
  exact ⟨l,⟨dm,hl,w,w0,w1,wl,ws,wi⟩,
    ic.ge.trans ((card_le_card key).trans card_image_le),ic.ge.trans (card_le_univ _)⟩

theorem realize {S : Finset E} {d : E} {l : ℕ} (ring : Ring t h S d l) :
    ∃ T ⊆ S, T.card ≤ l ∧ ∃ f, Move t h T d f := by
  obtain ⟨dm,hl,g,g0,g1,gl,gs,gi⟩ := ring
  have step : ∀ i : Fin l, ∃ e ∈ S, t e = g i.val ∧ h e = g (i.val+1) ∧ (i.val = 0 → e = d) := by
    intro i
    by_cases hi : i.val = 0
    · exact ⟨d,dm,by rw [hi,g0],by rw [hi,Nat.zero_add,g1],fun _ => rfl⟩
    · obtain ⟨e,he,et,eh⟩ := gs i i.isLt
      exact ⟨e,he,et,eh,fun eq => (hi eq).elim⟩
  choose edge hed et eh ed using step
  let T := univ.image edge
  refine ⟨T,?_,card_image_le.trans (by simp),?_⟩
  · intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact hed i
  rw [switch_iff_return]
  refine ⟨mem_image.mpr ⟨⟨0,by omega⟩, mem_univ _, ed _ rfl⟩, ?_⟩
  have go : ∀ i : ℕ, 1 ≤ i → i ≤ l →
      Relation.ReflTransGen (Arc t h (T.erase d)) (h d) (g i) := by
    intro i
    induction i with
    | zero => intro hi;omega
    | succ i ih =>
      intro _ hi
      by_cases hz : i = 0
      · subst i; rw [g1]
      let j : Fin l := ⟨i,by omega⟩
      have ne : edge j ≠ d := by
        intro e
        have e' : g i = g 0 := (et j).symm.trans ((congrArg t e).trans g0.symm)
        exact hz (gi j.isLt (by change 0 < l;omega) e')
      exact Relation.ReflTransGen.tail (ih (by omega) (by omega))
        ⟨edge j, mem_erase.mpr ⟨ne,mem_image_of_mem _ (mem_univ _)⟩,et j,eh j⟩
  rw [← gl]
  exact go l (by omega) le_rfl

def edits (f : E → ℤ) : Finset E := univ.filter fun e => f e ≠ 0

/-- Exact decision for changing a distinguished bit with a Hamming budget.
    The ring can be required to fit the number of vertices as well. -/
theorem short_flip_iff (loop : ∀ e, t e ≠ h e) (S : Finset E) (d : E) (k : ℕ) :
    (∃ f, Move t h S d f ∧ (edits f).card ≤ k) ↔
    ∃ l, Ring t h S d l ∧ l ≤ k ∧ l ≤ Fintype.card V := by
  constructor
  · rintro ⟨f,⟨a,fd,b⟩,count⟩
    have sub : edits f ⊆ S := by
      intro e he
      exact ((a e).resolve_left (mem_filter.mp he).2).2
    have c : allowed (edits f) f := by
      intro e
      rcases a e with z|u
      · exact .inl z
      · exact .inr ⟨u.1, mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
    obtain ⟨l,⟨dm,hl,g,h0,h1,h2,w,inj⟩,ls,lv⟩ :=
      marked t h loop (S:=edits f) (d:=d) (f:=f) ⟨c,fd,b⟩
    refine ⟨l, ⟨sub dm,hl,g,h0,h1,h2,?_,inj⟩,ls.trans count,lv⟩
    intro i hi
    obtain ⟨e,he,et,eh⟩ := w i hi
    exact ⟨e,sub he,et,eh⟩
  · rintro ⟨l,ring,lk,_⟩
    obtain ⟨T,sub,card,f,⟨a,fd,b⟩⟩ := realize t h ring
    have sub' : edits f ⊆ T := by
      intro e he
      exact ((a e).resolve_left (mem_filter.mp he).2).2
    refine ⟨f,⟨?_,fd,b⟩,(card_le_card sub').trans (card.trans lk)⟩
    intro e
    exact (a e).imp_right fun z => ⟨z.1,sub z.2⟩

end MarkedCycle
