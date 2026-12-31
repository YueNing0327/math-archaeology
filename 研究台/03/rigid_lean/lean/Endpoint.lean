/-
SPDX-License-Identifier: Apache-2.0
The exact 1/8 value in each dimension with at least two visible bits.
-/
import Single
import Witness

open ProjectionEighth
namespace MomentBridge
noncomputable section

def integral {n} (A : Table (Bits n)) : Prop :=
  ∃ a : Bits n → Bool → ℕ, A = cast a

theorem natural_seed (k : ℕ) :
    ∃ A B : Table (Bits (2+k)), integral A ∧ integral B ∧
      SameFaces A B ∧ cells A = cells B ∧ 0 < total A ∧
      8 * |hits A - hits B| = total A := by
  induction k with
  | zero =>
    have a : integral exampleA := by
      refine ⟨fun x z => if x 0 then (if x 1 then (if z then 4 else 0) else 2)
          else (if x 1 then 3 else 1),?_⟩
      funext x z
      simp [exampleA,cast,apply_ite (Nat.cast : ℕ → ℝ)]
    have b : integral exampleB := by
      refine ⟨fun x z => if x 0 then (if z then 3 else 1)
        else (if z then (if x 1 then 4 else 0) else 2),?_⟩
      funext x z
      simp [exampleB,cast,apply_ite (Nat.cast : ℕ → ℝ)]
    obtain ⟨t,u,v⟩ := example_hits
    exact ⟨exampleA,exampleB,a,b,example_faces,example_cells,by norm_num [t],by norm_num [t,u,v]⟩
  | succ k ih =>
    obtain ⟨A,B,⟨a,rfl⟩,⟨b,rfl⟩,hf,hc,ht,e⟩ := ih
    refine ⟨ProjectionEighth.extend (cast a),ProjectionEighth.extend (cast b),
      ⟨fun x z => a (Fin.tail x) (if x 0 then !z else z),rfl⟩,
      ⟨fun x z => b (Fin.tail x) (if x 0 then !z else z),rfl⟩,extend_faces hf,?_,?_,?_⟩
    · rw [extend_cells,extend_cells,hc]
    · rw [extend_total]
      exact add_pos ht ht
    · rw [extend_total,extend_hits,extend_hits,
        show hits (cast a)+hits (cast a)-(hits (cast b)+hits (cast b)) =
          2*(hits (cast a)-hits (cast b)) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith only [e]

/-- D can be any reflexive extra constraint on cell histograms; in
    particular one may additionally ask for equal entropy and energy. -/
def gaps (n : ℕ) (T : Set ℝ) (ints : Bool) (D : Multiset ℝ → Multiset ℝ → Prop) : Set ℝ :=
  {r | ∃ A B : Table (Bits n),
    (∀ x z, 0 ≤ A x z) ∧ (∀ x z, 0 ≤ B x z) ∧ SameFaces A B ∧
    (ints = true → integral A ∧ integral B) ∧ D (cells A) (cells B) ∧
    (∀ t ∈ T, reading A t = reading B t) ∧
    0 < total A ∧ |hits A - hits B| = r * total A}

theorem attains (k : ℕ) (T : Set ℝ) (ints : Bool)
    {D : Multiset ℝ → Multiset ℝ → Prop} (hD : ∀ m, D m m) :
    (1/8 : ℝ) ∈ gaps (2+k) T ints D := by
  obtain ⟨A,B,⟨a,rfl⟩,⟨b,rfl⟩,hf,hc,ht,e⟩ := natural_seed k
  refine ⟨cast a,cast b,fun _ _ => Nat.cast_nonneg _,fun _ _ => Nat.cast_nonneg _,
          hf,fun _ => ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩,?_,?_,ht,?_⟩
  · rw [hc]; exact hD _
  · intro t _
    rw [← measured,← measured,hc]
  · linarith only [e]

theorem exact_generic (k : ℕ) {t : ℝ} (ht : 0 < t) (good : t ∉ bad natural)
    {D : Multiset ℝ → Multiset ℝ → Prop} (hD : ∀ m, D m m) :
    IsGreatest (gaps (2+k) {t} true D) (1/8) := by
  refine ⟨attains k _ _ hD,?_⟩
  rintro r ⟨A,B,_,_,hf,nat,_,e,pos,m⟩
  obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := nat rfl
  have h := (integer_eighth ht good hf (e t rfl)).2
  apply (mul_le_mul_iff_left₀ pos).mp
  linarith only [h,m]

theorem exact_infinite (k : ℕ) {T : Set ℝ} (ht : ∀ t ∈ T, 0 < t) (inf : T.Infinite)
    (ints : Bool) {D : Multiset ℝ → Multiset ℝ → Prop} (hD : ∀ m, D m m) :
    IsGreatest (gaps (2+k) T ints D) (1/8) := by
  refine ⟨attains k _ _ hD,?_⟩
  rintro r ⟨A,B,ha,hb,hf,_,_,e,pos,m⟩
  obtain ⟨Y,sub,hY⟩ := inf.exists_subset_card_eq (support (cells A) (cells B)).card
  have h := (finite_eighth (T:=Y) ha hb hf hY.ge
    (fun t u => ht t (sub u)) (fun t u => e t (sub u))).2
  apply (mul_le_mul_iff_left₀ pos).mp
  linarith only [h,m]

end
end MomentBridge
