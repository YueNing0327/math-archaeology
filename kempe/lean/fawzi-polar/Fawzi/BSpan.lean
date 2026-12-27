import Fawzi.BProjectionDefs

/-! # B. Reconstructing the corner removed from the table
The constant matrix is a combination of the zeroth powers on the lines.
Its nonzero trace then recovers the missing corner from the pencil. -/

namespace Fawzi.B

open Matrix Finset Submodule

variable {m h : ℕ} (K : Type*) [Field K]

def directionSpace (m h : ℕ) := span K (Set.range (@directionMatrix K _ m h))

def removeTrace (m : ℕ) : Matrix (Fin m) (Fin m) K →ₗ[K] Matrix (Fin m) (Fin m) K where
  toFun M := M - M.trace • lineMatrix K m 0 0
  map_add' A B := by rw [trace_add, add_smul, add_sub_add_comm]
  map_smul' c A := by simp [trace_smul, smul_sub, smul_smul]

theorem removeTrace_apply (M : Matrix (Fin m) (Fin m) K) :
    removeTrace K m M = M - M.trace • lineMatrix K m 0 0 := rfl

theorem removeTrace_raw_mem (p : PencilIndex m h) :
    removeTrace K m (rawMatrix K p) ∈ directionSpace K m h :=
  Submodule.subset_span ⟨p, rfl⟩

theorem removeTrace_line_mem (hm : 0 < m) {s a : ℕ}
    (ha : a < min h (upperLine m s).card) :
    removeTrace K m (lineMatrix K m s a) ∈ directionSpace K m h := by
  rcases Nat.eq_zero_or_pos s with hzero | hs
  · subst s
    have hcard : (upperLine m 0).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro p hp q hq
      have hp' := (mem_upperLine_iff.mp hp).1
      have hq' := (mem_upperLine_iff.mp hq).1
      apply Prod.ext <;> apply Fin.ext <;> omega
    have he : a = 0 := by omega
    rw [he, removeTrace_apply, trace_firstLine K hm, one_smul, sub_self]
    exact zero_mem _
  obtain ⟨hah, hac⟩ := lt_min_iff.mp ha
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (Nat.zero_le a |>.trans_lt hac)
  have hp' := (mem_upperLine_iff.mp hp).1
  let i : LineIndex m h := ⟨(⟨s, by omega⟩, ⟨a, hah⟩), hac, hs⟩
  exact removeTrace_raw_mem K (some i)

theorem zeroth_line_mem (h0 : 0 < h) (hm : 0 < m) (s : ℕ) :
    removeTrace K m (lineMatrix K m s 0) ∈ directionSpace K m h := by
  rcases Nat.eq_zero_or_pos (upperLine m s).card with hzero | hpos
  · have hempty : lineMatrix K m s 0 = 0 := by
      ext i j
      have hne : i.val + j.val ≠ s := by
        intro he
        have hn : (upperLine m s).Nonempty := by
          rcases le_total i j with hij | hij
          · exact ⟨(i,j), mem_upperLine_iff.mpr ⟨he,hij⟩⟩
          · exact ⟨(j,i), mem_upperLine_iff.mpr ⟨(Nat.add_comm _ _).trans he,hij⟩⟩
        exact (Finset.card_pos.mpr hn).ne' hzero
      simp [lineMatrix, hne]
    rw [hempty, map_zero]; exact zero_mem _
  exact removeTrace_line_mem K hm (lt_min h0 hpos)

theorem constantMatrix_eq_sum (m : ℕ) :
    constantMatrix K m = ∑ s : Fin (2*m),
      (∑ u : Fin m, ((u.val + 1 : ℕ) : K) ^ s.val) • lineMatrix K m s.val 0 := by
  ext i j
  rw [Matrix.sum_apply, Finset.sum_eq_single (⟨i.val + j.val, by omega⟩ : Fin (2*m))]
  · simp [constantMatrix, lineMatrix]
  · intro s _ hs
    have hne : i.val + j.val ≠ s.val := fun he => hs (Fin.ext he.symm)
    simp [lineMatrix, hne]
  · simp

theorem removeTrace_constant_mem (h0 : 0 < h) (hm : 0 < m) :
    removeTrace K m (constantMatrix K m) ∈ directionSpace K m h := by
  rw [constantMatrix_eq_sum, map_sum]
  apply Submodule.sum_mem
  intro s _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (zeroth_line_mem K h0 hm _)

theorem trace_constantMatrix_ne_zero [CharZero K] (hm : 0 < m) :
    (constantMatrix K m).trace ≠ 0 := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let n := ∑ i : Fin m, ∑ u : Fin m, (u.val+1) ^ (i.val+i.val)
  have he : (constantMatrix K m).trace = (n : K) := by
    simp [Matrix.trace, constantMatrix, n]
  have hn : 0 < n :=
    Finset.sum_pos (fun _ _ => Finset.sum_pos (fun _ _ => pow_pos (Nat.succ_pos _) _)
      univ_nonempty) univ_nonempty
  rw [he, Nat.cast_ne_zero]; exact hn.ne'

end Fawzi.B
