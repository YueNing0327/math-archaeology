import JointEntropy.SiteLocalDefs
import JointEntropy.SiteMoney
import JointEntropy.RampRoot

/-! Virtual payments on the unlowered graph. Inside a grid segment
exactly its own summand of the join can change, and only when that
segment is occupied. This local cancellation gives a single Lipschitz
bound for the integrand, independent of the number of components. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Classical Topology
namespace JointEntropy.Grid.Site
open Ramp

variable {d m : ℕ} {p s t : ℝ} {i : Fin m}

private theorem edge_order {i j : Fin m} (h : i < j) :
    edgeTop i ≤ (j.val:ℝ)/m :=
  div_le_div_of_nonneg_right (by exact_mod_cast Fin.lt_def.mp h) (by positivity)

private theorem join_increment (A : Set (Fin m)) (w : ℝ → ℝ) (ht : t ∈ segment i)
    (hs : s ∈ segment i) :
    join A w s - join A w t = if i ∈ A then w s-w t else 0 := by
  have piece (j : Fin m) :
      (w (min (edgeTop j) s)-w (min ((j.val:ℝ)/m) s)) -
        (w (min (edgeTop j) t)-w (min ((j.val:ℝ)/m) t)) =
          if j=i then w s-w t else 0 := by
    have hle : (j.val:ℝ)/m ≤ edgeTop j :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    rcases lt_trichotomy j i with h|h|h
    · have h₁ := (edge_order h).trans hs.1.le
      have h₂ := (edge_order h).trans ht.1.le
      rw [min_eq_left h₁, min_eq_left h₂, min_eq_left (hle.trans h₁),
        min_eq_left (hle.trans h₂), sub_self, ite_eq_right h.ne]
    · subst j
      rw [min_eq_right (show s ≤ edgeTop i from hs.2.le), min_eq_left hs.1.le,
        min_eq_right (show t ≤ edgeTop i from ht.2.le), min_eq_left ht.1.le, ite_eq_left rfl]
      ring
    · have h₁ := (show s ≤ edgeTop i from hs.2.le).trans (edge_order h)
      have h₂ := (show t ≤ edgeTop i from ht.2.le).trans (edge_order h)
      rw [min_eq_right (h₁.trans hle), min_eq_right (h₂.trans hle),
        min_eq_right h₁, min_eq_right h₂, sub_self, sub_self, sub_self, ite_eq_right h.ne']
  rw [join, join, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  simp_rw [piece]
  simp

/-- Joint continuity includes the clipping endpoints and does not
require that the columns of the graph start at zero. -/
theorem tab_joint_cont (hp : 1 < p) (c : Pt d) (A : Set (Fin m)) :
    Continuous (Function.uncurry (fun t : ℝ => fun y => tab p c A y t)) := by
  have hp₀ := (zero_lt_one.trans hp).le
  have ht (a : ℝ) :
      Continuous (fun z : ℝ × Pt d => rootCost p c (min a z.1) z.2) := by
    have hm : Continuous (fun z : ℝ × Pt d => min a z.1) := continuous_const.min continuous_fst
    exact ((hm.rpow_const (fun _ => Or.inr hp₀)).add
      ((powerSum_continuous hp c).comp continuous_snd)).rpow_const
        fun _ => Or.inr (div_nonneg zero_le_one hp₀)
  exact ((rootCost_continuous hp c 0).comp continuous_snd).add
    (continuous_finsetSum A.toFinset fun i _ => (ht (edgeTop i)).sub (ht ((i.val:ℝ)/m)))

theorem virtual_cont (hp : 1 < p) (c : Pt d) (D : Set (Cell d m)) (f : Fibres d m) :
    Continuous (virtual p c D f) := by
  unfold virtual
  simp_rw [weightSum_eq]
  exact continuous_finsetSum _ fun x _ =>
    box_param_continuous x (g := fun t y => tab p c (f x) y t) (tab_joint_cont hp c _)

private theorem tab_deriv {c : Pt d} (hp : 1 < p) (hc : 0 ≤ c)
    (A : Set (Fin m)) (h : t ∈ segment i) :
    (∀ y : Pt d, HasDerivAt (fun s => tab p c A y s)
      (if i ∈ A then disc p (powerSum p c (fun j => y j/t)) else 0) t) ∧
    (∀ᶠ s in 𝓝 t, ∀ y, |tab p c A y s - tab p c A y t| ≤ |s-t|) := by
  have ht := (segment_sub i h).1
  have hseg : segment i ∈ 𝓝 t := isOpen_Ioo.mem_nhds h
  let v := fun y : Pt d =>
    if i ∈ A then disc p (powerSum p c (fun j => y j/t)) else 0
  have he (y : Pt d) {s : ℝ} (hs : s ∈ segment i) :
      tab p c A y s - tab p c A y t =
        if i ∈ A then rootCost p c s y - rootCost p c t y else 0 :=
    join_increment A (fun r => rootCost p c r y) h hs
  have hd (y : Pt d) : HasDerivAt (fun s => tab p c A y s) (v y) t := by
    by_cases hi : i ∈ A
    · rw [show v y = disc p (powerSum p c (fun j => y j/t)) from ite_eq_left hi]
      refine ((root_point_deriv hp hc ht y).add_const (tab p c A y t - rootCost p c t y)).congr_of_eventuallyEq ?_
      filter_upwards [hseg] with s hs
      have hh := he y hs
      rw [ite_eq_left hi] at hh
      rw [sub_eq_iff_eq_add.mp hh]
      ring
    · rw [show v y = 0 from ite_eq_right hi]
      refine (hasDerivAt_const t (tab p c A y t)).congr_of_eventuallyEq ?_
      filter_upwards [hseg] with s hs
      exact sub_eq_zero.mp ((he y hs).trans (ite_eq_right hi))
  have hb : ∀ᶠ s in 𝓝 t, ∀ y, |tab p c A y s - tab p c A y t| ≤ |s-t| := by
    filter_upwards [hseg] with s hs y
    rw [he y hs]
    split
    · exact root_point_lipschitz hp hc ht (segment_sub i hs).1 y
    · rw [abs_zero]; exact abs_nonneg _
  exact ⟨hd,hb⟩

/-- Differentiation on one moving cell: while the top advances it
contributes precisely in the current horizontal section. Each moving
face keeps the full, original join. -/
theorem virtual_cell_deriv {c : Pt (d+1)} (hp : 1 < p) (hc : 0 ≤ c)
    (x : Cell (d+1) m) (A : Set (Fin m)) (h : t ∈ segment i) :
    HasDerivAt (fun s => ∫ y in productBox x s, tab p c A y s)
      ((if i ∈ A then ∫ y in productBox x t, disc p (powerSum p c (fun j => y j/t)) else 0) +
        ∑ k : Fin (d+1), if x k = i then
          ∫ u in productBox (fun j => x (k.succAbove j)) t,
            tab p c A (k.insertNth t u) t else 0) t := by
  obtain ⟨hd,hb⟩ := tab_deriv hp hc A h
  let v := fun y : Pt (d+1) =>
    if i ∈ A then disc p (powerSum p c (fun j => y j/t)) else 0
  have hcont (s : ℝ) : Continuous (fun y => tab p c A y s) := by
    simp only [tab, join]
    exact (rootCost_continuous hp c 0).add
      (continuous_finsetSum _ fun j _ => (rootCost_continuous hp c _).sub
        (rootCost_continuous hp c _))
  have H := box_moving_deriv x h (f := fun s y => tab p c A y s) (v := v) hcont hd hb
  have he : (if i ∈ A then ∫ y in productBox x t, disc p (powerSum p c (fun j => y j/t))
              else 0) = ∫ y in productBox x t, v y := by
    by_cases hi : i ∈ A
    · simp only [v, hi, ite_true]
    · simp only [v, hi, ite_false, integral_zero]
  rw [he]
  exact H

end JointEntropy.Grid.Site
