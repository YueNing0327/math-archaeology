import JointEntropy.StableGainsAlgebra
import JointEntropy.StableFaces
import JointEntropy.StableAverage
import JointEntropy.StableDraw

/-! Keep s, the reference box, and the potential v fixed while averaging
each gain. The two face integrals use the actual diagonally scaled points;
the competing perimeter still uses the original coordinates. -/

noncomputable section
open MeasureTheory Filter JointEntropy.Grid
open scoped Topology
namespace Teichmuller.Mix

variable {n d : ℕ} {p q : ℝ} {a : Table n} {s : Point n}

/-- It suffices to verify a rewriting identity on positive tables. At
N = 0 the sampled table need not be positive; limits ignore this index. -/
private theorem on_positive {F G : Table n → ℝ → ℝ}
    (ha : Positive a) (hp : 1 < p) (hpq : p < q)
    (hF : Averages a p q F) (he : ∀ b r, Positive b → 1 < r → F b r = G b r) :
    Averages a p q G := by
  have same (N : ℕ) (hN : 0 < N) :
      (fun ω : Draw n N => F (drawTable p q a ω) q) =
      (fun ω : Draw n N => G (drawTable p q a ω) q) := by
    let : NeZero N := ⟨hN.ne'⟩
    exact funext fun ω => he _ _ (draw_pos ha p q ω) (hp.trans hpq)
  constructor
  · intro N hN
    rw [← same N hN]
    exact hF.1 N hN
  · rw [← he _ _ ha hp]
    refine hF.2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [same N hN]

private theorem average_integral (ha : Positive a) (hp : 1 < p) (hpq : p < q) (i : Fin n)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {f : X → Point n}
    (hf : Integrable f μ) (hm : Measurable f) :
    Averages a p q (fun b r => ∫ x, weight b r i (f x) ∂μ) := by
  obtain ⟨hi, hl⟩ := draw_average ha hp hpq i
  obtain ⟨hi', hl'⟩ := weight_average ha hp hpq i hi hl hf hm
  exact ⟨fun N _ => hi' N, hl'⟩

private theorem average_face (ha : Positive a) (hp : 1 < p) (hpq : p < q)
    (hs : ∀ i, 0 < s i) (i : Fin n) {u : Point d → Point n} (hu : Continuous u) :
    Averages a p q (fun b r => ∫ y in unit d, weight (scaledTable b r s) r i (u y)) := by
  let f (y : Point d) : Point n := fun j => s j * u y j
  have hm : Continuous f := continuous_pi fun j => continuous_const.mul
    ((continuous_apply j).comp hu)
  have hi : IntegrableOn f (unit d) :=
    (hm.continuousOn.integrableOn_compact isCompact_Icc).mono_set (unit_sub d)
  have h := average_integral ha hp hpq i hi.integrable hm.measurable
  refine on_positive ha hp hpq (h.mul_const (s i)⁻¹) ?_
  intro b r hb hr
  simp_rw [weight_scaled hb hr.le hs, integral_div, div_eq_mul_inv]
  rfl

private theorem average_row {a : Table (d+1)} {s : Point (d+1)}
    (ha : Positive a) (hp : 1 < p) (hpq : p < q) (hs : ∀ i, 0 < s i) (i : Fin (d+1)) :
    Averages a p q (fun b r => rowMean (scaledTable b r s) r i) := by
  have hc : Continuous (fun y : Point d => (i.insertNth 1 y : Point (d+1))) :=
    continuous_const.finInsertNth i continuous_id'
  exact on_positive ha hp hpq (average_face ha hp hpq hs i hc)
    fun _ _ hb hr => (rowMean_face (scaled_positive hb _ hs) hr i).symm

private theorem average_motion {a : Table (d+2)} {s : Point (d+2)}
    (ha : Positive a) (hp : 1 < p) (hpq : p < q) (hs : ∀ i, 0 < s i)
    (v : Point (d+2)) (i : Fin (d+2)) :
    Averages a p q (fun b r => motion (marginal (scaledTable b r s) r) v i) := by
  let F (j : Fin (d+1)) (b : Table (d+2)) (r : ℝ) :=
    marginal (scaledTable b r s) r i (i.succAbove j) * (v (i.succAbove j) - v i)
  have hm (j : Fin (d+1)) : Averages a p q (F j) := by
    have hc : Continuous (fun y : Point d => (i.insertNth 1 (j.insertNth 1 y) : Point (d+2))) :=
      continuous_const.finInsertNth i (continuous_const.finInsertNth j continuous_id')
    have h := (average_face ha hp hpq hs i hc).sub (average_row ha hp hpq hs i)
    have h' : Averages a p q (fun b r => marginal (scaledTable b r s) r i (i.succAbove j)) :=
      on_positive ha hp hpq h fun b r hb hr => (marginal_face (scaled_positive hb r hs) hr i j).symm
    exact h'.mul_const _
  refine on_positive ha hp hpq (Averages.sum hm) ?_
  intro b r _ _
  rw [motion, Fin.sum_univ_succAbove _ i, sub_self, mul_zero, zero_add]

private theorem average_competitor {E : Region n}
    (ha : Positive a) (hp : 1 < p) (hpq : p < q) (hE : E.FiniteMoment) (i : Fin n) :
    Averages a p q (fun b r =>
      (∫ x, weight b r i x ∂(E.derivative i).totalVariation) / volume.real E.carrier) := by
  have hi : Integrable (fun x => x) (E.derivative i).totalVariation :=
    (hE i).mono' measurable_id'.aestronglyMeasurable (.of_forall fun _ => le_rfl)
  simp_rw [div_eq_mul_inv]
  exact (average_integral ha hp hpq i hi measurable_id').mul_const _

/-- Every positive finite sample size admits an integrable row gain.
No averaging of minimizers or of sample-dependent scales is involved. -/
theorem gain_averages {a : Table (d+2)} {s : Point (d+2)} {E : Region (d+2)}
    (ha : Positive a) (hp : 1 < p) (hpq : p < q) (hs : ∀ i, 0 < s i)
    (v : Point (d+2)) (hE : E.FiniteMoment) (i : Fin (d+2)) :
    Averages a p q (fun b r => gain b r s v E i) :=
  ((average_row ha hp hpq hs i).sub (average_competitor ha hp hpq hE i)).add
    (average_motion ha hp hpq hs v i)

theorem gain_average {a : Table (d+2)} {s : Point (d+2)} {E : Region (d+2)}
    (ha : Positive a) (hp : 1 < p) (hpq : p < q) (hs : ∀ i, 0 < s i)
    (v : Point (d+2)) (hE : E.FiniteMoment) (i : Fin (d+2)) :
    Tendsto (fun N : ℕ => ∫ ω : Draw (d+2) N,
      gain (drawTable p q a ω) q s v E i ∂law (p/q) (d+2) N)
      atTop (𝓝 (costFactor (1/q) (p/q) * gain a p s v E i)) :=
  (gain_averages ha hp hpq hs v hE i).2

end Teichmuller.Mix
end
