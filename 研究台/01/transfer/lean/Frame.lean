/-
SPDX-License-Identifier: Apache-2.0
Read the two axes in increasing rank order. No uniform spacing hypothesis.
-/
import Twin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod

open Finset
namespace DeskTransfer
abbrev Cell := ℕ × ℕ
def rect (a b : ℕ) := Icc 0 a ×ˢ Icc 0 b
def frame (a b : ℕ) := (Icc 0 a ×ˢ ({0,b} : Finset ℕ)) ∪ (({0,a} : Finset ℕ) ×ˢ Icc 0 b)
def chain (a b : ℕ) (up : Bool) (p : Cell) : Prop :=
  p.1 = a ∨ if up then p.2 = 0 else p.2 = b

/-- Equal-value pairs must avoid the indicated comparability relation.
True = the two axes move in the same direction, false = opposite directions. -/
def oriented {A : Type} (P : Finset Cell) (f : Cell → A) (up : Bool) :=
  ∀ p ∈ P, ∀ q ∈ P, f p = f q → p.1 ≤ q.1 →
    (if up then p.2 ≤ q.2 else q.2 ≤ p.2) → p = q

theorem frame_bound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (frame a b).card = (a+b)*2 ∧ frame a b ⊆ rect a b := by
  constructor
  · let H := Icc 0 a ×ˢ ({0,b} : Finset ℕ)
    let V := ({0,a} : Finset ℕ) ×ˢ Icc 0 b
    have eq : H ∩ V = ({0,a} : Finset ℕ) ×ˢ ({0,b} : Finset ℕ) := by
      ext p
      simp only [H,V,mem_inter,mem_product,mem_Icc,mem_insert,mem_singleton]
      omega
    have count := card_union_add_card_inter H V
    rw [eq] at count
    change (H ∪ V).card = _
    have h : H.card = (a+1)*2 := by simp [H,Ne.symm (Nat.ne_of_gt hb)]
    have v : V.card = 2*(b+1) := by simp [V,Ne.symm (Nat.ne_of_gt ha)]
    rw [h,v,card_product] at count
    simp only [card_pair (Ne.symm (Nat.ne_of_gt ha)),
      card_pair (Ne.symm (Nat.ne_of_gt hb))] at count
    omega
  · intro p hp
    simp only [frame,rect,mem_union,mem_product,mem_Icc,mem_insert,mem_singleton] at hp ⊢
    omega

theorem frame_fiber {a b : ℕ} {A : Type} [DecidableEq A]
    {up : Bool} {f : Cell → A} (hf : oriented (rect a b) f up)
    (sub : frame a b ⊆ rect a b) (v : A) :
    ((frame a b).filter fun p => f p = v).card ≤ 2 := by
  classical
  let Z := (frame a b).filter fun p => f p = v
  have same (p : Cell) (hp : p ∈ Z) (q : Cell) (hq : q ∈ Z)
      (he : chain a b up p ↔ chain a b up q) : p=q := by
    obtain ⟨ep,fp⟩ := mem_filter.mp hp
    obtain ⟨eq,fq⟩ := mem_filter.mp hq
    have h := hf p (sub ep) q (sub eq) (fp.trans fq.symm)
    have g := hf q (sub eq) p (sub ep) (fq.trans fp.symm)
    by_contra ne
    have cmp : ¬ (p.1 ≤ q.1 ∧ (if up then p.2 ≤ q.2 else q.2 ≤ p.2)) :=
      fun k => ne (h k.1 k.2)
    have rev : ¬ (q.1 ≤ p.1 ∧ (if up then q.2 ≤ p.2 else p.2 ≤ q.2)) :=
      fun k => ne (g k.1 k.2).symm
    simp only [frame,mem_union,mem_product,mem_Icc,mem_insert,mem_singleton] at ep eq
    cases up <;> simp [chain] at he cmp rev <;> omega
  have left : (Z.filter (chain a b up)).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp,u⟩ := mem_filter.mp hp
    obtain ⟨hq,v⟩ := mem_filter.mp hq
    exact same p hp q hq (iff_of_true u v)
  have right : (Z.filter (fun p => ¬chain a b up p)).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp,u⟩ := mem_filter.mp hp
    obtain ⟨hq,v⟩ := mem_filter.mp hq
    exact same p hp q hq (iff_of_false u v)
  change Z.card ≤ 2
  have tot := card_filter_add_card_filter_not (s := Z) (chain a b up)
  omega

/-- Two readouts on an (a+1)-by-(b+1) grid admit a simultaneous code with
at least a+b points, even when only one of the two readings is observed. -/
theorem frame_code {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {A B : Type} [DecidableEq A] [DecidableEq B]
    {f : Cell → A} {g : Cell → B} {up down : Bool}
    (hf : oriented (rect a b) f up) (hg : oriented (rect a b) g down) :
    ∃ T : Finset Cell, T ⊆ rect a b ∧ a+b ≤ T.card ∧ Set.InjOn f T ∧ Set.InjOn g T := by
  obtain ⟨size,sub⟩ := frame_bound ha hb
  obtain ⟨T,hT,l,r⟩ := twin_floor (frame a b) f g (by decide : 0<2) size.ge
    (frame_fiber hf sub) (frame_fiber hg sub)
  exact ⟨T,hT.trans sub,l,r⟩

/-- For the same orientation choose a single monotone staircase. -/
theorem parallel_code {a b : ℕ}
    {A B : Type} [DecidableEq A] [DecidableEq B]
    {f : Cell → A} {g : Cell → B} {up : Bool}
    (hf : oriented (rect a b) f up) (hg : oriented (rect a b) g up) :
    ∃ T : Finset Cell, T ⊆ rect a b ∧ a+b+1 ≤ T.card ∧ Set.InjOn f T ∧ Set.InjOn g T := by
  let y := if up then 0 else b
  have yb : y ≤ b := by cases up <;> simp [y]
  let H := Icc 0 a ×ˢ ({y} : Finset ℕ)
  let V := ({a} : Finset ℕ) ×ˢ Icc 0 b
  have sub : H ∪ V ⊆ rect a b := by
    intro p hp
    simp only [H,V,rect,mem_union,mem_product,mem_Icc,mem_singleton] at hp ⊢
    omega
  have inj {C : Type} {r : Cell → C} (hr : oriented (rect a b) r up) :
      Set.InjOn r (↑(H ∪ V) : Set Cell) := by
    intro p hp q hq eq
    have one := hr p (sub hp) q (sub hq) eq
    have two := hr q (sub hq) p (sub hp) eq.symm
    have cmp : (p.1 ≤ q.1 ∧ (if up then p.2 ≤ q.2 else q.2 ≤ p.2)) ∨
        (q.1 ≤ p.1 ∧ (if up then q.2 ≤ p.2 else p.2 ≤ q.2)) := by
      change p ∈ H ∪ V at hp
      change q ∈ H ∪ V at hq
      simp only [H,V,y,mem_union,mem_product,mem_singleton,mem_Icc] at hp hq
      cases up <;> simp at hp hq ⊢ <;> omega
    exact cmp.elim (fun u => one u.1 u.2) (fun u => (two u.1 u.2).symm)
  refine ⟨H ∪ V,sub,?_,inj hf,inj hg⟩
  have eq : H ∩ V = {(a,y)} := by
    ext p
    simp [H,V,Prod.ext_iff]
    omega
  have count := card_union_add_card_inter H V
  have hc : H.card = a+1 := by simp [H]
  have vc : V.card = b+1 := by simp [V]
  rw [hc,vc,eq,card_singleton] at count
  omega

def rising (p : Cell) := p.1 + p.2
def falling (a b : ℕ) (p : Cell) := b*p.1 + a*(b-p.2)

theorem rising_ok (a b : ℕ) : oriented (rect a b) rising true := by
  intro p _ q _ eq h k
  simp [rising] at eq k
  exact Prod.ext (by omega) (by omega)

theorem falling_ok {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    oriented (rect a b) (falling a b) false := by
  intro p hp q hq eq h k
  simp [rect] at hp hq
  simp [falling] at eq k
  have h1 := Nat.mul_le_mul_left b h
  have h2 := Nat.mul_le_mul_left a (show b-p.2 ≤ b-q.2 by omega)
  apply Prod.ext
  · by_contra n
    have := Nat.mul_lt_mul_of_pos_left (show p.1 < q.1 by omega) hb
    omega
  · by_contra n
    have := Nat.mul_lt_mul_of_pos_left (show b-p.2 < b-q.2 by omega) ha
    omega

def sizes2 (a b : ℕ) (f g : Cell → ℕ) : Set ℕ :=
  {k | ∃ T : Finset Cell, T ⊆ rect a b ∧ k ≤ T.card ∧ Set.InjOn f T ∧ Set.InjOn g T}

theorem sharp_opposite {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    IsGreatest (sizes2 a b rising (falling a b)) (a+b) := by
  refine ⟨frame_code ha hb (rising_ok _ _) (falling_ok ha hb),?_⟩
  intro k hk
  have h := (twin_readout (rect a b) rising (falling a b) k).mp hk
  have cover : ∀ p ∈ rect a b, rising p ∈ Ioo 0 (a+b) ∨ falling a b p ∈ ({a*b}:Finset ℕ) := by
    intro p hp
    simp [rect] at hp
    by_cases e : p.1=0 ∧ p.2=0
    · right; simp [falling,e.1,e.2]
    by_cases t : p.1=a ∧ p.2=b
    · right; simp [falling,t.1,t.2,Nat.mul_comm]
    left
    simp [rising]
    omega
  have bound := h _ _ cover
  simp at bound
  omega

theorem sharp_parallel (a b : ℕ) :
    IsGreatest (sizes2 a b rising rising) (a+b+1) := by
  refine ⟨parallel_code (rising_ok _ _) (rising_ok _ _),?_⟩
  intro k hk
  have h := (twin_readout (rect a b) rising rising k).mp hk
  have bound := h (Icc 0 (a+b)) ∅ (by
    intro p hp
    simp [rect] at hp
    left; simp [rising]; omega)
  simpa using bound

end DeskTransfer
