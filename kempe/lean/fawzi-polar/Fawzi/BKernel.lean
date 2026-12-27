import Fawzi.BMoment
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-! # B: the complex projection center misses every nonzero low-rank matrix
Use the least occupied antidiagonal. Its upper-triangle support has more than `h`
elements by Vandermonde independence. Reflection doubles the count, except
possibly for one diagonal entry. The rows hit by the reflected support give
a triangular minor of that order; no genericity is used.
-/

namespace Fawzi.B

variable {K : Type*} [Field K] {m h s : ℕ} {Z : Matrix (Fin m) (Fin m) K}

/-- Every occupied antidiagonal has at least `h+1` upper-triangle entries. -/
theorem upper_support_large [CharZero K] (hzero : MomentZero Z h)
    (hocc : ∃ p ∈ upperLine m s, Z p.1 p.2 ≠ 0) :
    ∃ t : Finset (Fin m × Fin m),
      t ⊆ upperLine m s ∧ (∀ p ∈ t, Z p.1 p.2 ≠ 0) ∧ h < t.card := by
  classical
  let t := (upperLine m s).filter fun p => Z p.1 p.2 ≠ 0
  have ht : t ⊆ upperLine m s := Finset.filter_subset _ _
  refine ⟨t, ht, fun p hp => (Finset.mem_filter.mp hp).2, ?_⟩
  by_contra! hle
  have hcard := Finset.card_le_card ht
  let v : ↥t → K := fun p => Z p.val.1 p.val.2
  have hv : v = 0 := by
    apply weighted_unique t ht
    intro a
    let f := fun p : Fin m × Fin m =>
      weight K p * ((p.1.val + 1 : ℕ) : K) ^ a.val * Z p.1 p.2
    change (∑ p : ↥t, f p.val) = 0
    rw [Finset.sum_coe_sort]
    refine Eq.trans (Finset.sum_subset (f := f) ht ?_) (hzero s a.val (by omega))
    intro p hp hp'
    have he : Z p.1 p.2 = 0 := by
      by_contra hn
      exact hp' (Finset.mem_filter.mpr ⟨hp, hn⟩)
    simp [f, he]
  obtain ⟨p, hp, hn⟩ := hocc
  exact hn (congrFun hv ⟨p, Finset.mem_filter.mpr ⟨hp, hn⟩⟩)

/-- Hit rows after reflection. -/
def hitRows {m : ℕ} (t : Finset (Fin m × Fin m)) : Finset (Fin m) :=
  t.image Prod.fst ∪ t.image Prod.snd

theorem hitRows_large {t : Finset (Fin m × Fin m)} (ht : t ⊆ upperLine m s)
    (hc : h < t.card) : 2 * h < (hitRows t).card := by
  have hline (p : Fin m × Fin m) (hp : p ∈ t) :
      p.1.val + p.2.val = s ∧ p.1.val ≤ p.2.val :=
    mem_upperLine_iff.mp (ht hp)
  have h₁ : Set.InjOn Prod.fst (t : Set (Fin m × Fin m)) := by
    intro p hp q hq he
    have hps := (hline p hp).1
    have hqs := (hline q hq).1
    exact Prod.ext he (Fin.ext (by omega))
  have h₂ : Set.InjOn Prod.snd (t : Set (Fin m × Fin m)) := by
    intro p hp q hq he
    have hps := (hline p hp).1
    have hqs := (hline q hq).1
    exact Prod.ext (Fin.ext (by omega)) he
  have hdiag (i : Fin m) (hi : i ∈ t.image Prod.fst ∩ t.image Prod.snd) :
      i.val + i.val = s := by
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_inter.mp hi
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hi₁
    obtain ⟨q, hq, hf⟩ := Finset.mem_image.mp hi₂
    have hps := hline p hp
    have hqs := hline q hq
    omega
  have hcap : (t.image Prod.fst ∩ t.image Prod.snd).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hi' := hdiag i hi
    have hj' := hdiag j hj
    exact Fin.ext (by omega)
  have hu := Finset.card_union_add_card_inter (t.image Prod.fst) (t.image Prod.snd)
  rw [Finset.card_image_of_injOn h₁, Finset.card_image_of_injOn h₂] at hu
  unfold hitRows
  omega

/-- Triangular minor on a first occupied antidiagonal. -/
theorem hitRows_le_rank (hZ : Z.IsSymm) {t : Finset (Fin m × Fin m)}
    (ht : t ⊆ upperLine m s) (hn : ∀ p ∈ t, Z p.1 p.2 ≠ 0)
    (hfirst : ∀ i j : Fin m, i.val + j.val < s → Z i j = 0) :
    (hitRows t).card ≤ Z.rank := by
  have hcol (i : ↥(hitRows t)) : ∃ j : Fin m, i.val.val + j.val = s ∧ Z i.val j ≠ 0 := by
    rcases Finset.mem_union.mp i.property with hi | hi
    · obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hi
      rw [← he]
      exact ⟨p.2, (mem_upperLine_iff.mp (ht hp)).1, hn p hp⟩
    · obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hi
      rw [← he]
      refine ⟨p.1, ?_, ?_⟩
      · rw [Nat.add_comm]
        exact (mem_upperLine_iff.mp (ht hp)).1
      · rw [hZ.apply]
        exact hn p hp
  choose c hc hnz using hcol
  let M := Z.submatrix (fun i : ↥(hitRows t) => i.val) c
  have hlow : M.IsLowerTriangular := by
    intro i j hij
    change i.val.val < j.val.val at hij
    have hj := hc j
    exact hfirst i.val (c j) (by omega)
  have hdet : M.det ≠ 0 := by
    rw [M.det_of_isLowerTriangular hlow]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hnz i
  have hr : M.rank = (hitRows t).card := by
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_coe]
  rw [← hr]
  exact Z.rank_submatrix_le _ _

/-- The high-rank kernel bound over every characteristic-zero field. -/
theorem rank_gt_of_momentZero [CharZero K] (hZ : Z.IsSymm) (hzero : MomentZero Z h)
    (hne : Z ≠ 0) : 2 * h < Z.rank := by
  classical
  have hex : ∃ s : ℕ, ∃ i j : Fin m, i.val + j.val = s ∧ Z i j ≠ 0 := by
    by_contra hfalse
    apply hne
    ext i j
    by_contra hn
    exact hfalse ⟨_, i, j, rfl, hn⟩
  let s₀ := Nat.find hex
  have hfirst (i j : Fin m) (hij : i.val + j.val < s₀) : Z i j = 0 := by
    by_contra hn
    exact Nat.find_min hex hij ⟨i, j, rfl, hn⟩
  have hocc : ∃ p ∈ upperLine m s₀, Z p.1 p.2 ≠ 0 := by
    obtain ⟨i, j, hs, hn⟩ := Nat.find_spec hex
    rcases le_total i j with hij | hji
    · exact ⟨(i, j), mem_upperLine_iff.mpr ⟨hs, hij⟩, hn⟩
    · exact ⟨(j, i), mem_upperLine_iff.mpr ⟨(Nat.add_comm _ _).trans hs, hji⟩,
        (hZ.apply i j).trans_ne hn⟩
  obtain ⟨t, ht, hn, hc⟩ := upper_support_large hzero hocc
  exact (hitRows_large ht hc).trans_le (hitRows_le_rank hZ ht hn hfirst)

end Fawzi.B
