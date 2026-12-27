import JointEntropy.CutDefs
import JointEntropy.CutSample
import JointEntropy.AngularMeasurable
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The forward difference at each interior face is an exact derivative
at an intermediate point. Both this point and the point where the face
weight is evaluated are within two mesh widths of the original point. -/

noncomputable section
open Function Set Filter Teichmuller
namespace JointEntropy.Grid

variable {d m : ℕ} {u w : Pt d → ℝ}

private theorem along_axis (hu : ContDiff ℝ 1 u) (x : Pt d) (i : Fin d) (t : ℝ) :
    HasDerivAt (fun s => u (update x i s)) (direction u i (update x i t)) t := by
  have hd : HasDerivAt (fun s => update x i s) (Pi.single i 1) t := by
    rw [hasDerivAt_pi]
    intro j
    by_cases he : j = i
    · subst j
      simpa only [update_self, Pi.single_eq_same] using hasDerivAt_id' t
    · simpa only [update_of_ne he, Pi.single_eq_of_ne he] using hasDerivAt_const t (x j)
  exact ((hu.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt _ hd

private theorem top_successor (x : Cell d m) (i : Fin d) (hi : (x i).val+1 < m) :
    topPoint (update x i ⟨(x i).val+1, hi⟩) =
      update (topPoint x) i (topPoint x i + 1/(m:ℝ)) := by
  ext j
  by_cases h : j = i
  · subst j
    simp only [topPoint, update_self, Nat.cast_add, Nat.cast_one, add_div]
  · simp only [topPoint, update_of_ne h]

private theorem axis_mvt (hu : ContDiff ℝ 1 u) (x : Cell d m) (i : Fin d)
    (hi : (x i).val+1 < m) :
    ∃ t ∈ Ioo (topPoint x i) (topPoint x i + 1/(m:ℝ)),
      (m:ℝ)*|u (topPoint x)-after x i (fun z => u (topPoint z))| =
        |direction u i (update (topPoint x) i t)| := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
  have h : topPoint x i < topPoint x i + 1/(m:ℝ) :=
    lt_add_of_pos_right _ (by positivity)
  have hd := along_axis hu (topPoint x) i
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope
    (fun s => u (update (topPoint x) i s))
    (fun s => direction u i (update (topPoint x) i s)) h
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => hd s)
  refine ⟨t, ht, ?_⟩
  rw [after, dite_eq_left hi, top_successor, he, update_eq_self, add_sub_cancel_left,
    div_div_eq_mul_div, div_one, abs_mul, abs_of_pos hm, abs_sub_comm, mul_comm]

private theorem adjusted_mem {x : Pt d} {t : ℝ} (hx : x ∈ Icc (0:Pt d) 1)
    (i : Fin d) (ht : t ∈ Icc (0:ℝ) 1) : update x i t ∈ Icc (0:Pt d) 1 := by
  constructor
  · intro j
    by_cases h : j = i
    · subst j
      rw [update_self]
      exact ht.1
    · rw [update_of_ne h]
      exact hx.1 j
  · intro j
    by_cases h : j = i
    · subst j
      rw [update_self]
      exact ht.2
    · rw [update_of_ne h]
      exact hx.2 j

private theorem adjusted_dist (x : Pt d) (i : Fin d) {t e : ℝ}
    (he : 0 ≤ e) (ht : dist t (x i) ≤ e) : dist (update x i t) x ≤ e := by
  apply (dist_pi_le_iff he).mpr
  intro j
  by_cases h : j = i
  · subst j
    rwa [update_self]
  · rwa [update_of_ne h, dist_self]

private theorem intermediate_inside {x : Cell d m} (i : Fin d) (hi : (x i).val+1 < m)
    {t : ℝ} (ht : t ∈ Ioo (topPoint x i) (topPoint x i + 1/(m:ℝ))) :
    update (topPoint x) i t ∈ Icc (0:Pt d) 1 := by
  have hub := (topPoint_mem (update x i ⟨(x i).val+1, hi⟩)).2 i
  rw [top_successor, update_self] at hub
  exact adjusted_mem (topPoint_mem x) i
    ⟨((topPoint_mem x).1 i).trans ht.1.le, ht.2.le.trans hub⟩

/-- Interior jump comparison. There is no sign assumption on the face
weight: the mean value theorem gives equality before applying uniform
continuity on the product of two closed unit cubes. -/
theorem interior_error (hu : ContDiff ℝ 1 u) (hw : Continuous w) (i : Fin d)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (x : Cell d m) (y : Pt d), y ∈ box x → (x i).val+1 < m →
      (m:ℝ)*w (update y i (topPoint x i)) * |u (topPoint x)-after x i (fun z => u (topPoint z))| ≤
        w y*|direction u i y|+ε := by
  let G (p : Pt d × Pt d) := w p.1 * |direction u i p.2|
  have hg : Continuous G :=
    (hw.comp continuous_fst).mul ((direction_continuous hu i).comp continuous_snd).abs
  have hc : IsCompact (Icc (0:Pt d) 1) := isCompact_Icc
  obtain ⟨δ,hδ,hg'⟩ := Metric.uniformContinuousOn_iff.mp
    ((hc.prod hc).uniformContinuousOn_of_continuous hg.continuousOn) ε he
  have hsmall : ∀ᶠ m : ℕ in atTop, 1/(m:ℝ) < δ/2 :=
    (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually_lt_const (half_pos hδ)
  filter_upwards [hsmall] with m hm
  intro x y hy hi
  obtain ⟨t, ht, heq⟩ := axis_mvt hu x i hi
  let v := update y i (topPoint x i)
  let z := update (topPoint x) i t
  have hvm : v ∈ Icc (0:Pt d) 1 := adjusted_mem (box_mem hy) i
    ⟨(topPoint_mem x).1 i, (topPoint_mem x).2 i⟩
  have hzm : z ∈ Icc (0:Pt d) 1 := intermediate_inside i hi ht
  have hv : dist v y ≤ 1/(m:ℝ) := adjusted_dist y i (by positivity)
    ((dist_le_pi_dist (topPoint x) y i).trans (topPoint_dist hy))
  have hz : dist z (topPoint x) ≤ 1/(m:ℝ) := by
    apply adjusted_dist _ _ (by positivity)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
    linarith only [ht.2]
  have hdist : dist (v,z) (y,y) < δ := by
    rw [Prod.dist_eq]
    exact max_lt (by linarith only [hv, hm, hδ])
      (by linarith only [dist_triangle z (topPoint x) y, topPoint_dist hy, hz, hm])
  have herr := hg' (v,z) ⟨hvm,hzm⟩ (y,y) ⟨box_mem hy,box_mem hy⟩ hdist
  rw [Real.dist_eq, abs_lt] at herr
  rw [mul_comm (m:ℝ), mul_assoc, heq]
  change G (v,z) ≤ G (y,y) + ε
  linarith only [herr.2]

end JointEntropy.Grid
