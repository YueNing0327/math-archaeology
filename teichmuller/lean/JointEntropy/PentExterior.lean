import JointEntropy.PentExteriorAggregate

noncomputable section
open Set MeasureTheory Real
open scoped Classical
namespace JointEntropy.Grid.PentExterior
open MinAxis PentProjection Cross
variable {m : ℕ} {p x t s L Z : ℝ}

open Quart Teichmuller
open PentProjection (inner)
variable {I D : Set ℝ}

/-- Adjacent-plane external payment. Both height regimes share the
same primary displacement; empty rows and columns contribute zero. -/
theorem external_adjacent (hp : p ∈ Icc (2:ℝ) 9.411) : ExternalTest p false := by
  intro m hm x P J hx he
  have sub (y) : J y ⊆ deck P := by
    intro z hz
    have h := nlen_pos (x := 1) zero_lt_one ((he y z).mpr hz)
    simpa [nlen,deck] using h
  by_cases h : (deck P).Nonempty
  case neg =>
    have hd := not_nonempty_iff_eq_empty.mp h
    have hj (y) : J y = ∅ := Set.eq_empty_of_subset_empty (hd ▸ sub y)
    have zero (y : Fin m) : (∫ t in segment y, scaled p (J y) t) = 0 := by
      rw [hj]; exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => empty_scaled p t (segment_sub _ ht).1
    simp only [second,zero]
    simp [outsideAt,hd,hj,nlen,frac]
  have hb : nz (deck P) := by simpa [nlen,nz] using nlen_pos (x := 1) zero_lt_one h.choose_spec
  have hcol := Finset.sum_le_sum (s := Finset.univ) fun y _ => per_column hp hx.1 hb (sub y) y
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hcol
  let g (z y : Fin m) := gap (deck P) z * ∫ t in segment y, beamCell (deck P) z t
  have ht := transpose_sum P J he g
  unfold g at ht
  rw [ht] at hcol
  simp only [← Finset.mul_sum] at hcol
  have hrow := Finset.sum_le_sum (s := (deck P).toFinset) fun i hi =>
    single_row hx.1 ((deck P).mem_toFinset.mp hi)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hrow
  have ho : (∑ z ∈ (deck P).toFinset, outsideAt false x P z) = ∑ z, outsideAt false x P z := by
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
    simp [outsideAt,show z ∉ deck P from fun h => hz ((deck P).mem_toFinset.mpr h)]
  rw [ho] at hrow
  simp only [second,inBill,insideAt,Bool.false_eq_true,ite_false] at hcol ⊢
  linarith only [hcol,hrow,low_sum hb]

end JointEntropy.Grid.PentExterior
