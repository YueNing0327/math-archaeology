import JointEntropy.SiteVirtualCell
import JointEntropy.SiteJoin

/-! The side-wall form of rank-chain (8). The two merged payments
use the same base even on empty fibres and partially clipped cells. -/
namespace JointEntropy.Grid.Site
open MeasureTheory Set Ramp

variable {d m : ℕ} [NeZero m] {p t : ℝ} {c : Pt (d+1)}

omit [NeZero m] in
private theorem box_mix (x : Cell d m) {g h w : Pt d → ℝ} {r θ : ℝ}
    (hg : Continuous g) (hh : Continuous h) (hw : Continuous w)
    (hm : ∀ y, r*((1-θ)*g y + θ*h y) ≤ w y) :
    r*((1-θ)*(∫ y in productBox x t, g y) + θ*(∫ y in productBox x t, h y)) ≤
      ∫ y in productBox x t, w y := by
  have hsub : productBox x t ⊆ unit d :=
    fun _ hy i hi => segment_sub (x i) (hy i hi).1
  have hl := ((unit_integrable hg).mono_set hsub).integrable.const_mul (1-θ)
  have hr := ((unit_integrable hh).mono_set hsub).integrable.const_mul θ
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hl hr, ← integral_const_mul]
  exact integral_mono ((hl.add hr).const_mul r) ((unit_integrable hw).mono_set hsub) hm

private theorem slice_cont {n : ℕ} (g : ℝ → Pt n → ℝ)
    (h : Continuous (Function.uncurry g)) (s : ℝ) : Continuous (g s) :=
  h.comp ((continuous_const (y := s)).prodMk (continuous_id' (X := Pt n)))

omit [NeZero m] in
private theorem tab_cont {n : ℕ} (hp : 1 < p) (b : Pt n) (A : Set (Fin m)) (s : ℝ) :
    Continuous (fun y => tab p b A y s) :=
  slice_cont (fun v y => tab p b A y v) (tab_joint_cont hp b A) s

private theorem mix_cell (hp : 1 < p) (hc : 0 ≤ c) (k : Fin (d+1))
    (A : Set (Fin m)) (ht : 0 < t) (x : Cell d m) :
    boost p c k * ((1-tilt c k)*(∫ y in productBox x t, tab p (merged c k) A y t) +
      tilt c k*(∫ y in productBox x t, rootCost p (merged c k) t y)) ≤
      ∫ y in productBox x t, tab p c A (k.insertNth t y) t := by
  have hcont : Continuous (fun y : Pt d => (k.insertNth t y : Pt (d+1))) := by
    apply continuous_pi
    rw [Fin.forall_iff_succAbove k]
    constructor
    · simp only [Fin.insertNth_apply_same]
      exact continuous_const
    · intro j
      simp only [Fin.insertNth_apply_succAbove]
      exact continuous_apply j
  refine box_mix x (tab_cont hp (merged c k) A t) (rootCost_continuous hp (merged c k) t) ?_ ?_
  · exact (tab_cont hp c A t).comp hcont
  · intro y
    exact join_mix hp hc k A ht y

theorem mix_wall (hp : 1 < p) (hc : 0 ≤ c) (k : Fin (d+1))
    (D : Set (Cell d m)) (f : Fibres d m) (ht : 0 < t) :
    let θ := tilt c k
    let b := merged c k
    boost p c k*((1-θ)*virtual p b D f t + θ*money D (rootCost p b t) t) ≤
      realWall p c k D f t := by
  simp only [virtual, money, realWall, weightSum_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => mix_cell hp hc k (f x) ht x

end JointEntropy.Grid.Site
