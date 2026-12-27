import JointEntropy.SiteJet
import JointEntropy.SiteVary
import JointEntropy.SiteProj
import JointEntropy.SiteSupport

/-! Freeze the clipping first. Enlarging the row box cannot increase
the old charges, by the finite supporting-line inequality. -/
open Set Filter
open scoped Topology
namespace JointEntropy.Grid.Site
open Ramp
variable {m d : ℕ} [NeZero m] {p t u : ℝ}

theorem freeze {c : Pt d} (hp : 1<p) (hc : 0≤c) (E : Set (Cell d m))
    (ht : 0<t) (hu : t≤u) :
    value (base p c u) (fun j => unitRate p c j u) E t ≤ debit p c E t := by
  have hv : 0 ≤ totalArea E t := by
    rw [totalArea,weightSum_eq]
    exact Finset.sum_nonneg fun x _ => Finset.prod_nonneg fun _ _ => width_nonneg _ _
  have h := mul_le_mul_of_nonneg_right (support hp hc ht hu) hv
  rw [Finset.sum_mul] at h
  have hh (j) : t*(unitRate p c j t-unitRate p c j u)*totalArea E t ≤
      unitRate p c j t*proj E j t - unitRate p c j u*proj E j t := by
    have hm := unitRate_mono hp hc j (mem_Ici.mpr ht.le) (mem_Ici.mpr (ht.le.trans hu)) hu
    linarith only [mul_le_mul_of_nonneg_left (proj_le E j ht.le) (sub_nonneg.mpr hm)]
  have hf := h.trans (Finset.sum_le_sum (fun j _ => hh j))
  rw [Finset.sum_sub_distrib] at hf
  unfold value debit
  linarith only [hf]

theorem debit_jet {c : Pt (d+1)} {i : Fin m} (hp : 1<p) (hc : 0≤c)
    (E : Set (Cell (d+1) m)) (ht : t∈Ioo (0:ℝ) 1) (hi : t ∈ segment i) :
    Jet (debit p c E) t (inflow p c E i t) := by
  let a : Option (Fin (d+1)) → ℝ → ℝ := fun o => o.elim (base p c) (unitRate p c)
  let b : Option (Fin (d+1)) → ℝ → ℝ := fun o => o.elim (totalArea E) (proj E)
  have eq (x y : ℝ) : (∑ o, a o x * b o y) =
      value (base p c x) (fun j => unitRate p c j x) E y := by
    rw [Fintype.sum_option]
    rfl
  have ha (o) : ContinuousWithinAt (a o) (Ici t) t := by
    have h : ContinuousOn (a o) (Icc (0:ℝ) 1) := by
      cases o with
      | none => exact base_cont hp hc
      | some j => exact unitRate_cont hp hc j
    exact (h.continuousAt (Icc_mem_nhds ht.1 ht.2)).continuousWithinAt
  have hd (o) : ∃ v, HasDerivWithinAt (b o) v (Ici t) t := by
    cases o with
    | none => exact area_diff E hi
    | some j => exact proj_diff E j hi
  have hb (o) : ContinuousWithinAt (b o) (Ici t) t := (hd o).choose_spec.continuousWithinAt
  have hj : Jet (fun s => ∑ o, a o t*b o s) t (inflow p c E i t) := by
    simp_rw [eq]
    exact value_jet (fun j => unitRate_nonneg hp hc j ht.1.le) E hi
  have h := vary ha hb hd hj (by
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [eq,eq]
    exact freeze hp hc E ht.1 hu)
  simp_rw [eq] at h
  exact h

end JointEntropy.Grid.Site
