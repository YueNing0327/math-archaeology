/-
SPDX-License-Identifier: Apache-2.0
An exact weighted detection threshold. Indices need not be ordered, weights may vanish.
-/
import Anchor

namespace DeskChart

open scoped Classical
variable {ι J : Type*} {K : Type} [Field K]

/-- Matrix indices known to be nonzero. -/
def OnSupport (S : Set ι) (M : ι → Mat K) : Prop :=
  (∀ i, M i ^ 2 = 0) ∧ (∀ i, M i ≠ 0 ↔ i ∈ S)

/-- A schedule may have repeated tests and loops. -/
structure Plan (ι J : Type*) where
  rows : Finset J
  left : J → ι
  right : J → ι
  weight : J → ℕ

def Splits (S : Set ι) (f : ι → Bool) : Prop :=
  ∃ i ∈ S, ∃ j ∈ S, f i ≠ f j

def Cross (S : Set ι) (f : ι → Bool) (i j : ι) : Prop :=
  i ∈ S ∧ j ∈ S ∧ f i ≠ f j

noncomputable def cut (D : Plan ι J) (S : Set ι) (f : ι → Bool) : ℕ :=
  ∑ k ∈ D.rows, if Cross S f (D.left k) (D.right k) then D.weight k else 0

noncomputable def bad (D : Plan ι J) (M : ι → Mat K) : ℕ :=
  ∑ k ∈ D.rows, if readout (M (D.left k)) (M (D.right k)) ≠ 0 then D.weight k else 0

variable [CharP K 2] [IsAlgClosed K]

theorem along_zero {A B C : Mat K} (hA : A^2 = 0) (hB : B^2 = 0)
    (hC : C^2 = 0) (hn : A ≠ 0) (hb : B ≠ 0)
    (h : readout A B = 0) (g : readout B C = 0) : readout A C = 0 := by
  obtain ⟨a,ha⟩ := (readout_iff_smul hA hB hn).mp h
  obtain ⟨b,hb'⟩ := (readout_iff_smul hB hC hb).mp g
  apply (readout_iff_smul hA hC hn).mpr
  exact ⟨b*a,by rw [hb',ha,mul_smul]⟩

theorem find_cut (D : Plan ι J) (S : Set ι) (M : ι → Mat K) (h : OnSupport S M)
    (failure : ¬ ∀ i j, M i * M j = 0) :
    ∃ f : ι → Bool, Splits S f ∧ cut D S f ≤ bad D M := by
  push Not at failure
  obtain ⟨r,j,badpair⟩ := failure
  have nr : M r ≠ 0 := by intro h; simp [h] at badpair
  have nj : M j ≠ 0 := by intro h; simp [h] at badpair
  have ru : readout (M r) (M j) ≠ 0 := by
    intro eq
    obtain ⟨a,ha⟩ := (readout_iff_smul (h.1 r) (h.1 j) nr).mp eq
    exact badpair (by rw [ha,mul_smul_comm,← pow_two,h.1 r,smul_zero])
  let f := fun x => decide (readout (M r) (M x) ≠ 0)
  have cross : ∀ x y, Cross S f x y → readout (M x) (M y) ≠ 0 := by
    rintro x y ⟨xs,ys,ne⟩ xy
    have iffzero : readout (M r) (M x) = 0 ↔ readout (M r) (M y) = 0 :=
      ⟨fun rx => along_zero (h.1 r) (h.1 x) (h.1 y) nr ((h.2 x).mpr xs) rx xy,
       fun ry => along_zero (h.1 r) (h.1 y) (h.1 x) nr ((h.2 y).mpr ys) ry
          ((readout_symm (M y) (M x)).trans xy)⟩
    apply ne
    simp only [f,ne_eq,iffzero]
  have rr : readout (M r) (M r) = 0 :=
    (readout_iff_smul (h.1 r) (h.1 r) nr).mpr ⟨1,one_smul _ _ |>.symm⟩
  refine ⟨f,⟨r,(h.2 r).mp nr,j,(h.2 j).mp nj,by simp [f,rr,ru]⟩,?_⟩
  unfold cut bad
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases split : Cross S f (D.left k) (D.right k)
  · rw [ite_eq_left split,ite_eq_left (cross _ _ split)]
  · rw [ite_eq_right split]; exact Nat.zero_le _

omit [IsAlgClosed K] in
theorem axes_test (b c : Bool) :
    let T : Bool → Mat K := fun bit => if bit then chart (0,1) else chart (1,0)
    readout (T b) (T c) ≠ 0 ↔ b ≠ c := by
  cases b <;> cases c <;> simp [chart_readout]

omit [IsAlgClosed K] in
/-- The cheapest obstruction can always use just two nonzero matrices. -/
theorem realize_cut (D : Plan ι J) (S : Set ι) (f : ι → Bool) (h : Splits S f) :
    ∃ M : ι → Mat K, OnSupport S M ∧ bad D M = cut D S f ∧ ¬ ∀ i j, M i * M j = 0 := by
  let T : Bool → Mat K := fun bit => if bit then chart (0,1) else chart (1,0)
  let M : ι → Mat K := fun i => if i ∈ S then T (f i) else 0
  have tSq (b : Bool) : (T b)^2 = 0 := by cases b <;> exact lands _
  have tn (b : Bool) : T b ≠ 0 := by
    intro eq
    cases b
    · have z := congrArg (fun X : Mat K => X 0 1) eq
      simp [T,chart] at z
    · have z := congrArg (fun X : Mat K => X 1 0) eq
      simp [T,chart] at z
  have spec : OnSupport S M := by
    constructor
    · intro i; by_cases hi : i ∈ S <;> simp [M,hi,tSq]
    · intro i; by_cases hi : i ∈ S <;> simp [M,hi,tn]
  have pair (x y : ι) : readout (M x) (M y) ≠ 0 ↔ Cross S f x y := by
    by_cases xs : x ∈ S
    · by_cases ys : y ∈ S
      · simp only [M,ite_eq_left xs,ite_eq_left ys,Cross,xs,ys,true_and]
        exact axes_test (K:=K) _ _
      · have zy : M y = 0 := by simp [M,ys]
        simp [Cross,ys,readout,zy,spec.1]
    · have zx : M x = 0 := by simp [M,xs]
      simp [Cross,xs,readout,zx,spec.1]
  refine ⟨M,spec,?_,?_⟩
  · unfold bad cut; simp only [pair]
  · intro ann
    obtain ⟨x,xs,y,ys,ne⟩ := h
    exact (pair _ _).mpr ⟨xs,ys,ne⟩ (by simp [readout,pow_two,add_mul,mul_add,ann])

/-- All families with bad weight at most t are harmless iff every live cut costs > t. -/
theorem exact_threshold (D : Plan ι J) (S : Set ι) (t : ℕ) :
    (∀ M : ι → Mat K, OnSupport S M → bad D M ≤ t → ∀ i j, M i * M j = 0) ↔
      ∀ f : ι → Bool, Splits S f → t < cut D S f := by
  constructor
  · intro sound f hf
    obtain ⟨M,good,e,fail⟩ := realize_cut (K:=K) D S f hf
    exact lt_of_not_ge fun l => fail (sound M good (e.le.trans l))
  · intro cap M good budget
    by_contra fail
    obtain ⟨f,hf,l⟩ := find_cut D S M good fail
    exact (not_lt_of_ge (l.trans budget)) (cap f hf)

end DeskChart
