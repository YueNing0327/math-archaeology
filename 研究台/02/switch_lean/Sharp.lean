/- SPDX-License-Identifier: Apache-2.0
    Sharpness at every admissible pair (memory, switch budget).
    Letters are Bernoulli parameters in the closed rational unit interval. -/
import Memory

noncomputable section
open scoped Classical
namespace WordProbe.Sharp
open Module

abbrev Letter := Set.Icc (0:ℚ) 1
def O : Letter := ⟨0,by simp⟩
def I : Letter := ⟨1,by simp⟩

def mixture (s : ℚ) (x y : Letter) : Letter :=
  if h : s ∈ Set.Icc (0:ℚ) 1 then
    ⟨(1-s)*x.val + s*y.val, by
      have p := sub_nonneg.mpr h.2
      constructor
      · exact add_nonneg (mul_nonneg p x.property.1) (mul_nonneg h.1 y.property.1)
      · have e := add_le_add (mul_le_mul_of_nonneg_left x.property.2 p)
          (mul_le_mul_of_nonneg_left y.property.2 h.1)
        exact e.trans (by simp)⟩
  else x

def bernoulli : Blending Letter where
  mix := mixture
  zero x y := by ext; simp [mixture]
  one x y := by ext; simp [mixture]

theorem mix_val {s : ℚ} (hs : s ∈ Set.Icc (0:ℚ) 1) (x y : Letter) :
    (bernoulli.mix s x y).val = (1-s)*x.val + s*y.val := by
  simp [bernoulli,mixture,hs]

abbrev Response := List Letter → ℚ

/-- Prepend an alternating pair of degree one at each end. -/
def pair (T : Response) : Response
  | x::y::r => (x.val - y.val) * T r
  | _ => 0

def pad (T : Response) : Response
  | _::r => T r
  | _ => 0

def seed : Response
  | [] => 1
  | _::_ => 0

variable {T : Response}

lemma pair_affine (h : Affine bernoulli T) : Affine bernoulli (pair T) := by
  intro u v x y s hs
  cases u with
  | nil =>
    cases v with
    | nil => simp [pair]
    | cons a v => simp only [List.nil_append,pair,mix_val hs]; ring
  | cons a u =>
    cases u with
    | nil => simp only [List.cons_append,List.nil_append,pair,mix_val hs]; ring
    | cons b t =>
      simp only [List.cons_append,pair,h t v x y s hs]
      ring

lemma pad_affine (h : Affine bernoulli T) : Affine bernoulli (pad T) := by
  intro u v x y s hs
  cases u with
  | nil => simp only [List.nil_append,pad]; ring
  | cons a u => exact h u v x y s hs

lemma seed_affine : Affine bernoulli seed := by
  intro u v x y s _
  cases u <;> simp [seed]

lemma pair_head (T : Response) (q : ℕ) : AtMost (pair T) 1 (q+1) 2 := by
  refine ⟨fun i u => if i=0 then (u.headD O).val else 1,
    fun i v => if i=0 then T v.tail else -(v.headD O).val * T v.tail,?_⟩
  intro u v hu hv
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hu
  obtain ⟨b,v,rfl⟩ := List.exists_cons_of_ne_nil (show v ≠ [] by intro e; simp [e] at hv)
  simp [pair,Fin.sum_univ_two,List.headD]
  ring

def diff : Response
  | x::y::_ => x.val-y.val
  | _ => 0

lemma pair_second (T : Response) (q : ℕ) : AtMost (pair T) 2 q 1 := by
  refine ⟨fun _ => diff,fun _ => T,?_⟩
  intro u v hu _
  obtain ⟨x,u,rfl⟩ := List.exists_cons_of_ne_nil (show u ≠ [] by intro e; simp [e] at hu)
  obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp (show u.length=1 by simpa using hu)
  simp [pair,diff]

lemma pair_later {p q k : ℕ} (h : AtMost T p q k) : AtMost (pair T) (p+2) q k := by
  obtain ⟨f,g,H⟩ := h
  refine ⟨fun i u => diff u * f i (u.drop 2),g,?_⟩
  intro u v hu hv
  obtain ⟨x,u,rfl⟩ := List.exists_cons_of_ne_nil (show u ≠ [] by intro e; simp [e] at hu)
  obtain ⟨y,u,rfl⟩ := List.exists_cons_of_ne_nil
    (show u ≠ [] by intro e; simp [e] at hu)
  have len : u.length = p := by simpa using hu
  simp only [List.cons_append,pair,H u v len hv,Finset.mul_sum,diff,List.drop_succ_cons,List.drop_zero,
             mul_assoc]

lemma pad_later {p q k : ℕ} (h : AtMost T p q k) : AtMost (pad T) (p+1) q k := by
  obtain ⟨f,g,H⟩ := h
  refine ⟨fun i u => f i u.tail,g,?_⟩
  intro u v hu hv
  obtain ⟨a,u,rfl⟩ := List.exists_cons_of_ne_nil (show u ≠ [] by intro e; simp [e] at hu)
  exact H _ v (by simpa using hu) hv

def Fits (T : Response) (b : List ℕ) : Prop :=
  ∀ i : Fin b.length, AtMost T (i.val+1) (b.length-i.val) (b.get i)

lemma fits_one : Fits (pair seed) [2] := by
  intro i
  have : i=0 := Fin.eq_zero i
  subst i
  exact pair_head seed 0

lemma fits_pair {b : List ℕ} (H : Fits T b) : Fits (pair T) (2::1::b) := by
  rintro ⟨i,hi⟩
  cases i with
  | zero => exact pair_head T (b.length+1)
  | succ i =>
    cases i with
    | zero => exact pair_second T _
    | succ i =>
      have h : i < b.length := by simpa using hi
      have e := pair_later (H ⟨i,h⟩)
      simp only [List.length_cons,List.get_eq_getElem,List.getElem_cons_succ,
                 Nat.succ_sub_succ_eq_sub]
      exact e

lemma fits_pad {b : List ℕ} (H : Fits T b) : Fits (pad T) (1::b) := by
  rintro ⟨i,hi⟩
  cases i with
  | zero =>
    refine ⟨fun _ _ => 1,fun _ => T,?_⟩
    intro u v hu _
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hu
    change pad T ([x]++v) = ∑ _i : Fin 1, 1 * T v
    simp [pad]
  | succ i =>
    have h : i < b.length := by simpa using hi
    have e := pad_later (H ⟨i,h⟩)
    simp only [List.length_cons,List.get_eq_getElem,List.getElem_cons_succ,
               Nat.succ_sub_succ_eq_sub]
    exact e

end WordProbe.Sharp
