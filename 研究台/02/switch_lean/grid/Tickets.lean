/- SPDX-License-Identifier: Apache-2.0
    Strictly positive finite denominator probes for one prescribed segment. -/
import DiscreteDegree

noncomputable section
namespace GridProbe
variable {m t R : ℕ}

def UnitMass (x : Vec m) : Prop := ∑ i, x i = 1

def Ticket (R : ℕ) (x : Vec m) : Prop :=
  ∃ a : Fin m → ℕ, (∀ i, 0 < a i) ∧ (∑ i, a i) = m+R ∧
    ∀ i, x i = (a i:ℚ)/((m:ℚ)+R)

def encode (j : Fin m) (R : ℕ) (x : Vec m) : Vec m := fun i =>
  (1 + x i + (if i=j then (R:ℚ) - ∑ l, x l else 0))/((m:ℚ)+R)

lemma encoded_linear (j i : Fin m) (R : ℕ) (u : Vec m) :
    ∃ c : ℚ, ∀ x, encode j R (x+u) i = encode j R x i + c := by
  refine ⟨(u i - (if i=j then ∑ l, u l else 0))/((m:ℚ)+R),?_⟩
  intro x
  simp only [encode,Pi.add_apply,Finset.sum_add_distrib]
  split <;> ring

lemma encoded_surjective (j : Fin m) (R : ℕ) {p : Vec m} (one : UnitMass p) :
    ∃ x, encode j R x = p := by
  let x := fun i => ((m:ℚ)+R)*p i-1
  have sum : ∑ i, x i = R := by
    unfold UnitMass at one
    simp only [x,Finset.sum_sub_distrib,← Finset.mul_sum,one,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have h : (m:ℚ)+(R:ℚ) ≠ 0 := by
    exact_mod_cast (show m+R ≠ 0 by have := j.isLt;omega)
  refine ⟨x,?_⟩
  ext i
  rw [encode,div_eq_iff h,sum]
  simp only [x,sub_self,ite_self]
  ring

lemma counts_nat (v : List (Fin m)) (i : Fin m) :
    counts v i = (v.count i:ℚ) := by
  induction v with
  | nil => simp [counts]
  | cons x v ih =>
    have e : counts (x::v) = atom x + counts v := by simp [counts]
    rw [e,Pi.add_apply,ih]
    by_cases h : i=x
    · subst i
      simp [atom,add_comm]
    · simp [atom,h,Ne.symm h]

lemma count_sum (v : List (Fin m)) : ∑ i, v.count i = v.length := by
  induction v with
  | nil => simp
  | cons x v ih =>
    simp [List.count_cons,Finset.sum_add_distrib,ih]

lemma encoded_ticket (j : Fin m) (R : ℕ) (v : List (Fin m)) (hv : v.length ≤ R) :
    Ticket R (encode j R (counts v)) := by
  refine ⟨fun i => 1 + v.count i + (if i=j then R-v.length else 0),?_,?_,?_⟩
  · intro i; dsimp only; omega
  · simp [Finset.sum_add_distrib,count_sum];omega
  · intro i
    have sum : ∑ l, counts v l = (v.length:ℚ) := by
      simp only [counts_nat,← Nat.cast_sum,count_sum]
    rw [encode,sum]
    simp only [counts_nat,Nat.cast_add,Nat.cast_one,Nat.cast_ite,
      Nat.cast_sub hv,Nat.cast_zero]

/-- The standard expansion of an expected response in any one slot.
    The domain is all rational vectors; the testing inputs below have positive mass. -/
def LinearSlots (T : List (Vec m) → ℚ) : Prop :=
  ∀ u v x, T (u++x::v) = ∑ i, x i * T (u++atom i::v)

variable {T : List (Vec m) → ℚ}

lemma segment_deg (h : LinearSlots T) (j : Fin m) (R t : ℕ) (u v : List (Vec m)) :
    Deg t (fun z => T (u ++ List.replicate t (encode j R z) ++ v)) := by
  induction t generalizing u with
  | zero => simp only [List.replicate_zero,List.append_nil]; exact Deg.const (E:=Vec m) _ _
  | succ t ih =>
    have e : (fun z => T (u ++ List.replicate (t+1) (encode j R z) ++ v)) =
        (fun z => ∑ i, encode j R z i *
           T (u ++ [atom i] ++ List.replicate t (encode j R z) ++ v)) := by
      funext z
      simp only [List.replicate_succ,List.append_assoc,List.cons_append]
      exact h _ _ _
    rw [e]
    exact Deg.sum _ (g:=fun i z => encode j R z i *
            T (u ++ [atom i] ++ List.replicate t (encode j R z) ++ v))
        (fun i => (ih (u++[atom i])).linear (encoded_linear j i R))

theorem replace (h : LinearSlots T) (u v : List (Vec m)) {p : Vec m}
    (one : UnitMass p) (live : T (u ++ List.replicate t p ++ v) ≠ 0) (room : t ≤ R) :
    ∃ x, Ticket R x ∧ T (u ++ List.replicate t x ++ v) ≠ 0 := by
  have hm : 0 < m := by
    by_contra z
    have : m=0 := by omega
    subst m
    simp [UnitMass] at one
  let j : Fin m := ⟨0,hm⟩
  by_contra bad
  have van := on_simplex (segment_deg h j R t u v)
    (fun w hw => by by_contra nz;exact bad ⟨_,encoded_ticket j R w (hw.trans room),nz⟩)
  obtain ⟨x,hx⟩ := encoded_surjective j R one
  exact live (by simpa only [hx] using van x)

end GridProbe
