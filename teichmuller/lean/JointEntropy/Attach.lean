import JointEntropy.FaceDefs
import JointEntropy.FaceFormula
import JointEntropy.RegionUnion
import JointEntropy.FaceCancel

/-! A protruding box lowers the weighted perimeter-to-volume ratio if
its net additional charge is below the reference ratio. In direction k
we subtract the covered part of the original face. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Teichmuller

variable {n : ℕ} {l u l' u' : Point n} {a : Table n} {p C : ℝ}

theorem boxSet_disjoint_of_touch (l : Point n) (u' : Point n) (k : Fin n)
    (hbottom : l' k = u k) : Disjoint (boxSet l u) (boxSet l' u') :=
  Set.disjoint_left.mpr fun _ hx hy =>
    (hx k).2.not_ge (hbottom ▸ (hy k).1.le)

/-- Account separately for the distinguished row and the remaining walls. -/
private theorem sum_attach_le (k : Fin n) {W R S : Fin n → ℝ} {A B q : ℝ}
    (haxis : W k ≤ R k * A + q * B)
    (hwalls : ∀ i, W i ≤ R i * A + S i * B) :
    (∑ i, W i) ≤ (∑ i, R i) * A + (q + ∑ i ∈ Finset.univ.erase k, S i) * B := by
  rw [← Finset.add_sum_erase _ W (Finset.mem_univ k),
      ← Finset.add_sum_erase _ R (Finset.mem_univ k)]
  refine (add_le_add haxis (Finset.sum_le_sum (s := Finset.univ.erase k)
    (fun i _ => hwalls i))).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  ring

private theorem strict_cost_of_sum (ha : 0 ≤ a) (hp : 1 ≤ p)
    {E : Region n} (hE : E.FiniteMoment) {A B x y : ℝ}
    (hV : volume.real E.carrier = A + B) (hA : 0 < A) (hB : 0 < B)
    (hbase : x ≤ C) (hextra : y < C)
    (hper : (perimeter a p E).toReal ≤ x * A + y * B) :
    cost a p E < ENNReal.ofReal C := by
  rw [ENNReal.lt_ofReal_iff_toReal_lt (hE.cost_lt_top ha hp).ne, cost, ENNReal.toReal_div,
    ← measureReal_def, hV, div_lt_iff₀ (add_pos hA hB), mul_add]
  exact hper.trans_lt (add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_right hbase hA.le) (mul_lt_mul_of_pos_right hextra hB))

/-- The open union omits the common interface, which has zero volume.
Its derivative accounts for the contact exactly, not as the perimeter
of two separated boxes. -/
def attachedBox (h : ∀ i, l i < u i) (h' : ∀ i, l' i < u' i)
    (k : Fin n) (hbottom : l' k = u k) : Region n :=
  disjointRegion (boxRegion l u h) (boxRegion l' u' h')
    (boxSet_disjoint_of_touch l u' k hbottom)

theorem attachedBox_finiteMoment (h : ∀ i, l i < u i) (h' : ∀ i, l' i < u' i)
    (k : Fin n) (hbottom : l' k = u k) :
    (attachedBox h h' k hbottom).FiniteMoment :=
  disjointRegion_finiteMoment _ (boxRegion_finiteMoment h) (boxRegion_finiteMoment h')

theorem attachedBox_volume (h : ∀ i, l i < u i) (h' : ∀ i, l' i < u' i)
    (k : Fin n) (hbottom : l' k = u k) :
    volume.real (attachedBox h h' k hbottom).carrier =
      volume.real (boxSet l u) + volume.real (boxSet l' u') := by
  have hd : Disjoint (boxRegion l u h).carrier (boxRegion l' u' h').carrier :=
    boxSet_disjoint_of_touch l u' k hbottom
  exact (congrArg ENNReal.toReal (disjointRegion_volume hd)).trans
    (ENNReal.toReal_add (boxRegion l u h).finite.ne (boxRegion l' u' h').finite.ne)

theorem attachedBox_perimeter_le
    (ha : 0 ≤ a) (hp : 1 ≤ p)
    (h : ∀ i, l i < u i) (h' : ∀ i, l' i < u' i)
    (k : Fin n) (hbottom : l' k = u k)
    (hsub : ∀ i, i ≠ k → l i ≤ l' i ∧ u' i ≤ u i) :
    (perimeter a p (attachedBox h h' k hbottom)).toReal ≤
      (∑ i, rowCharge a p l u i) * volume.real (boxSet l u) +
      extraCharge a p l' u' k * volume.real (boxSet l' u') := by
  have hE := attachedBox_finiteMoment h h' k hbottom
  have hA := (boxRegion_finiteMoment h).weight_integrable ha hp
  have hB := (boxRegion_finiteMoment h').weight_integrable ha hp
  rw [perimeter_toReal_of_finiteMoment ha hp hE, extraCharge]
  apply sum_attach_le k
  · have hb : Integrable (weight a p k) (boxFace l' u' k (l' k)) :=
      boxFace_weight_integrable hp k (left_mem_Icc.mpr (h' k).le)
    have ht : Integrable (weight a p k) (boxFace l' u' k (u' k)) :=
      boxFace_weight_integrable hp k (right_mem_Icc.mpr (h' k).le)
    have heq := congrArg (fun μ => ∫ x, weight a p k x ∂μ)
      (boxFace_cancel_eq h h' k hbottom hsub)
    change (∫ x, weight a p k x ∂(((attachedBox h h' k hbottom).derivative k).totalVariation +
        boxFace l' u' k (l' k))) =
      ∫ x, weight a p k x ∂(((boxRegion l u h).derivative k).totalVariation +
        boxFace l' u' k (u' k)) at heq
    rw [integral_add_measure (hE.weight_integrable ha hp k) hb, integral_add_measure (hA k) ht,
      boxRegion_rowCharge h hp k, boxFace_integral_avg h' k, boxFace_integral_avg h' k] at heq
    apply le_of_eq
    rw [eq_sub_of_add_eq heq]
    ring
  · intro i
    exact (integral_mono_measure
      (variation_add_le ((boxRegion l u h).derivative i) ((boxRegion l' u' h').derivative i))
      (.of_forall (weight_nonneg ha p i)) ((hA i).add_measure (hB i))).trans_eq (by
        rw [integral_add_measure (hA i) (hB i), boxRegion_rowCharge h hp, boxRegion_rowCharge h' hp])

/-- Strict improvement by a real attached region, not a limiting formal variation. -/
theorem attach_defeat (ha : 0 ≤ a) (hp : 1 ≤ p)
    (h : ∀ i, l i < u i) (h' : ∀ i, l' i < u' i)
    (k : Fin n) (hbottom : l' k = u k)
    (hsub : ∀ i, i ≠ k → l i ≤ l' i ∧ u' i ≤ u i)
    (hbase : (∑ i, rowCharge a p l u i) ≤ C) (hextra : extraCharge a p l' u' k < C) :
    ∃ E : Region n, E.FiniteMoment ∧ cost a p E < ENNReal.ofReal C := by
  have hE := attachedBox_finiteMoment h h' k hbottom
  exact ⟨_, hE, strict_cost_of_sum ha hp hE (attachedBox_volume h h' k hbottom)
    (boxSet_real_pos h) (boxSet_real_pos h') hbase hextra
    (attachedBox_perimeter_le ha hp h h' k hbottom hsub)⟩

end Teichmuller

