import Fawzi.BPencil
import Fawzi.BExterior

/-! # B. Independence of the traceless directions
Each noninitial antidiagonal is read on its outside entries. Neither the
trace correction at the corner nor the central projector is present there. -/

namespace Fawzi.B

open Matrix Finset

variable {K : Type*} [Field K] {m h : ℕ}

def lineSlot (h : ℕ) (s : Fin (2*m)) (hs : 0 < s.val)
    (a : Fin (outsideLine m h s.val).card) : LineIndex m h :=
  let ha := lt_min_iff.mp ((outsideLine_card m h s.val) ▸ a.isLt :
    a.val < min h (upperLine m s.val).card)
  ⟨(s, ⟨a.val, ha.1⟩), ha.2, hs⟩

theorem lineSlot_sum (g : LineIndex m h → K) (s : Fin (2*m)) (hs : 0 < s.val) :
    (∑ a : Fin (outsideLine m h s.val).card, g (lineSlot h s hs a)) =
      ∑ p : LineIndex m h with p.val.1 = s, g p := by
  apply Finset.sum_bij (fun a _ => lineSlot h s hs a)
  · intro a _; exact mem_filter.mpr ⟨mem_univ _, rfl⟩
  · intro a _ b _ hab
    exact Fin.ext (congrArg (fun i : LineIndex m h => i.val.2.val) hab)
  · rintro ⟨⟨t, a⟩, ha, _⟩ hmem
    have ht : t = s := (mem_filter.mp hmem).2
    subst t
    have ha' : a.val < (outsideLine m h s.val).card := by
      rw [outsideLine_card]; exact lt_min a.isLt ha
    exact ⟨⟨a.val, ha'⟩, mem_univ _, rfl⟩
  · intro a _; rfl

def ExteriorZero (g : PencilIndex m h → K) : Prop :=
  ∀ (i j : Fin m), i ≤ j → ¬(h ≤ i.val ∧ j.val + h < m) →
    (∑ i, g i • directionMatrix K i) i j = 0

theorem outside_coefficient_sum (g : PencilIndex m h → K)
    (hg : ExteriorZero g)
    (s : Fin (2*m)) (hs : 0 < s.val) (p : ↥(outsideLine m h s.val)) :
    (∑ a : Fin (outsideLine m h s.val).card,
      g (some (lineSlot h s hs a)) * ((p.val.1.val + 1 : ℕ) : K) ^ a.val) = 0 := by
  obtain ⟨hline, hout⟩ := mem_filter.mp p.property
  obtain ⟨hadd, hle⟩ := mem_upperLine_iff.mp hline
  have hne : p.val.1.val + p.val.2.val ≠ 0 := by omega
  have hc : ¬(p.val.1 = p.val.2 ∧ h ≤ p.val.1.val ∧ p.val.1.val + h < m) := by omega
  have he := hg _ _ hle hout
  rw [Matrix.sum_apply, Fintype.sum_option] at he
  have hn : directionMatrix K (none : PencilIndex m h) p.val.1 p.val.2 = 0 := by
    simp only [directionMatrix, rawMatrix, Matrix.sub_apply, Matrix.smul_apply, lineMatrix,
      centralMatrix, Matrix.of_apply, ite_eq_right hc, ite_eq_right hne, smul_zero, sub_zero]
  rw [Matrix.smul_apply, hn, smul_zero, zero_add] at he
  let f : LineIndex m h → K :=
    fun i => (g (some i) • directionMatrix K (some i)) p.val.1 p.val.2
  have hsupp : ∀ i ∈ univ, i ∉ univ.filter (fun j : LineIndex m h => j.val.1 = s) →
      f i = 0 := by
    intro i _ hi
    have hsi : p.val.1.val + p.val.2.val ≠ i.val.1.val :=
      fun hsum => hi <| mem_filter.mpr ⟨mem_univ _, Fin.ext (hsum.symm.trans hadd)⟩
    simp only [f, directionMatrix, rawMatrix, Matrix.sub_apply, Matrix.smul_apply, lineMatrix,
      Matrix.of_apply, ite_eq_right hsi, ite_eq_right hne, smul_zero, sub_zero]
  refine Eq.trans ?_ ((Finset.sum_subset (filter_subset _ _) hsupp).trans he)
  rw [← lineSlot_sum f s hs]
  apply Finset.sum_congr rfl
  intro a _
  simp only [f, directionMatrix, rawMatrix, Matrix.sub_apply, Matrix.smul_apply,
    lineMatrix, Matrix.of_apply, ite_eq_right hne, mul_zero, sub_zero, smul_eq_mul,
    min_eq_left (Fin.le_def.mp hle), lineSlot, ite_eq_left hadd]

theorem line_coefficients_zero [CharZero K] (g : PencilIndex m h → K)
    (hg : ExteriorZero g) (p : LineIndex m h) :
    g (some p) = 0 := by
  let s := p.val.1
  have hs : 0 < s.val := p.property.2
  let e := (outsideLine m h s.val).equivFin.symm
  let f : Fin (outsideLine m h s.val).card → K :=
    fun i => (((e i).val.1.val + 1 : ℕ) : K)
  have hf : Function.Injective f := by
    intro i j hij
    have hi := (mem_upperLine_iff.mp (outsideLine_subset m h s.val (e i).property)).1
    have hj := (mem_upperLine_iff.mp (outsideLine_subset m h s.val (e j).property)).1
    have hx : (e i).val.1.val + 1 = (e j).val.1.val + 1 :=
      Nat.cast_injective (R := K) hij
    apply e.injective
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> omega
  have hv : (fun a => g (some (lineSlot h s hs a))) = 0 :=
    Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hf
      (fun j => outside_coefficient_sum g hg s hs (e j))
  have ha : p.val.2.val < (outsideLine m h s.val).card := by
    rw [outsideLine_card]; exact lt_min p.val.2.isLt p.property.1
  exact congrFun hv ⟨p.val.2.val, ha⟩

theorem trace_centralMatrix_ne_zero (K : Type*) [Field K] [CharZero K]
    {m h : ℕ} (hm : 2*h < m) : (centralMatrix K m h).trace ≠ 0 := by
  let F := univ.filter (fun i : Fin m => h ≤ i.val ∧ i.val + h < m)
  have hn : F.Nonempty := by
    refine ⟨⟨h, by omega⟩, mem_filter.mpr ⟨mem_univ _, le_rfl, ?_⟩⟩
    change h + h < m
    omega
  have ht : (centralMatrix K m h).trace = (F.card : K) := by
    simp [Matrix.trace, centralMatrix, F]
  rw [ht, Nat.cast_ne_zero]; exact Finset.card_pos.mpr hn |>.ne'

theorem exteriorZero_injective [CharZero K] (h0 : 0 < h) (hm : 2*h < m)
    (g : PencilIndex m h → K) (hg : ExteriorZero g) : g = 0 := by
  have hline := line_coefficients_zero g hg
  funext i
  rcases i with _ | i
  · let j : Fin m := ⟨0, by omega⟩
    have he := hg j j le_rfl (by simp [j, h0.ne'])
    rw [Fintype.sum_option] at he
    simp [hline, j, directionMatrix, rawMatrix, centralMatrix, lineMatrix, h0.ne'] at he
    exact he.resolve_right (trace_centralMatrix_ne_zero K hm)
  · exact hline i

theorem directionMatrix_linearIndependent (K : Type*) [Field K] [CharZero K]
    {m h : ℕ} (h0 : 0 < h) (hm : 2*h < m) :
    LinearIndependent K (@directionMatrix K _ m h) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have he : ExteriorZero g := fun i j _ _ => by rw [hg]; rfl
  exact fun i => congrFun (exteriorZero_injective h0 hm g he) i

end Fawzi.B
