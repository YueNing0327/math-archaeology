import JointEntropy.PentWallScale
noncomputable section
open Set MeasureTheory Function
open scoped Classical
namespace JointEntropy.Grid.PentWall
open Ramp Site
variable {d m : ℕ} {p t : ℝ}
def lossCost (p : ℝ) (f : Fibres d m) (k : Fin d) (t : ℝ) :=
  axes k t (fun x => PentProjection.tax p f k x t)
def bill (p : ℝ) (c : Pt d) (D : Set (Cell d m)) (f : Fibres d m) (t : ℝ) :=
  ∑ j, (qMean p c j * proj D j t - qHat p c j * lossCost p f j t)

def Virtual (d m : ℕ) (p : ℝ) : Prop :=
  ∀ (c : Pt d), 0 ≤ c → ∀ (D : Set (Cell d m)) (f : Fibres d m), stands D f →
    ∀ t ∈ Icc (0:ℝ) 1,
    gMean p c * widthSum f t + bill p c D f t ≤ virtual p c D f t

private def clamped (p : ℝ) (A : Set (Fin m)) (t : ℝ) := PentProjection.scaled p A (max t 0)

private theorem clamped_cont (hp : 1 < p) (lim : Limit p) (A : Set (Fin m)) :
    Continuous (clamped p A) :=
  (scaled_cont hp lim A).comp_continuous (continuous_id'.max continuous_const) fun y => le_max_right y (0:ℝ)

private theorem tax_eq (p : ℝ) (f : Fibres d m) (k : Fin d) (x : Cell d m) :
    PentProjection.tax p f k x = fun t => ∑ j, ∫ u in span j t, clamped p (line (sectionAt f j) k x) u := by
  funext t
  refine Finset.sum_congr rfl fun j _ => setIntegral_congr_fun (span_measurable j t) fun u hu => ?_
  rw [clamped, max_eq_left hu.2.1.le]

theorem tax_nonneg (hp : 1 < p) (f : Fibres d m) (k : Fin d) (x : Cell d m) (t : ℝ) :
    0 ≤ PentProjection.tax p f k x t := by
  refine Finset.sum_nonneg fun j _ => setIntegral_nonneg (span_measurable j t) fun u hu => ?_
  exact PentProjection.scaled_nonneg hp _ hu.2.1.le

theorem tax_zero (p : ℝ) (f : Fibres d m) (k : Fin d) (x : Cell d m) : PentProjection.tax p f k x 0 = 0 := by
  simp [PentProjection.tax, span]

private theorem span_cont (j : Fin m) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun t => ∫ u in span j t, g u) := by
  have hi : Integrable ((segment j).indicator g) :=
    (hg.integrableOn_Icc.mono_set ((segment_sub j).trans Ioo_subset_Icc_self)).integrable_indicator
      (segment_measurable j)
  have hc := intervalIntegral.continuous_primitive
    (fun a b => hi.intervalIntegrable (a := a) (b := b)) 0
  refine hc.congr fun t => ?_
  unfold span
  rcases le_total 0 t with ht|ht
  · rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo,
      setIntegral_indicator (segment_measurable j), inter_comm]
  · have he : Ioo t 0 ∩ segment j = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
      exact hy.1.2.not_ge (segment_sub j hy.2).1.le
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht,
      integral_Ioc_eq_integral_Ioo, setIntegral_indicator (segment_measurable j), he,
      Ioo_eq_empty_of_le ht, inter_empty, setIntegral_empty, neg_zero]

theorem tax_cont (hp : 1 < p) (lim : Limit p) (f : Fibres d m) (k : Fin d) (x : Cell d m) :
    Continuous (PentProjection.tax p f k x) := by
  rw [tax_eq]
  exact continuous_finsetSum _ fun j _ => span_cont j (clamped_cont hp lim _)

theorem tax_deriv (hp : 1 < p) (lim : Limit p) (f : Fibres d m) (k : Fin d) (x : Cell d m) {i : Fin m}
    (h : t ∈ segment i) :
    HasDerivAt (PentProjection.tax p f k x) (PentProjection.scaled p (line (sectionAt f i) k x) t) t := by
  rw [tax_eq]
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    span_integral_deriv j h (clamped_cont hp lim (line (sectionAt f j) k x))
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, clamped,
    max_eq_left (segment_sub i h).1.le] using hd

theorem tax_insert (p : ℝ) (f : Fibres (d+1) m) (l : Fin (d+1)) (i : Fin m)
    (j : Fin d) (x : Cell d m) (t : ℝ) :
    PentProjection.tax p f (l.succAbove j) (l.insertNth i x) t = PentProjection.tax p (border f l i) j x t := by
  have he (a : Fin m) : line (sectionAt f a) (l.succAbove j) (l.insertNth i x) =
      line (sectionAt (border f l i) a) j x := by
    ext b
    simp only [line, sectionAt, border, mem_ofPred_eq, Fin.insertNth_update]
  simp only [PentProjection.tax, he]

private theorem axes_mul (k : Fin d) (t a : ℝ) (P : Cell d m → ℝ) :
    axes k t (fun x => a*P x) = a*axes k t P := by
  rw [axes, axes, mul_left_comm a]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem cost_faces (p : ℝ) (f : Fibres (d+1) m) (q : Pt (d+1)) (i : Fin m) (t : ℝ) :
    (∑ k, q k * ∑ l, otherAxes k l i t (fun x => PentProjection.tax p f k x t)) =
      ∑ l, ∑ j : Fin d, q (l.succAbove j)*lossCost p (border f l i) j t := by
  have he (k l : Fin (d+1)) :
      q k * otherAxes k l i t (fun x => PentProjection.tax p f k x t) =
        otherAxes k l i t (fun x => q k * PentProjection.tax p f k x t) := by
    unfold otherAxes
    split
    · exact mul_zero _
    exact (axes_mul _ _ _ _).symm
  simp only [Finset.mul_sum, he]
  rw [sum_otherAxes i t (fun k x => q k*PentProjection.tax p f k x t)]
  simp only [tax_insert, axes_mul, lossCost]

theorem cost_cont (hp : 1 < p) (lim : Limit p) (f : Fibres d m) (k : Fin d) :
    Continuous (lossCost p f k) :=
  continuous_const.mul (continuous_finsetSum _ fun x _ =>
    (continuous_finsetProd _ fun j _ => width_continuous (x j)).mul (tax_cont hp lim f k x))

theorem cost_nonneg (hp : 1 < p) (f : Fibres d m) (k : Fin d) (_ht : 0 ≤ t) :
    0 ≤ lossCost p f k t :=
  mul_nonneg (by positivity : 0 ≤ 1/(m:ℝ))
    (Finset.sum_nonneg fun x _ => mul_nonneg
      (Finset.prod_nonneg fun _ _ => width_nonneg _ _) (tax_nonneg hp f k x t))

theorem cost_zero (p : ℝ) (f : Fibres d m) (k : Fin d) : lossCost p f k 0 = 0 := by
  simp [lossCost, axes, tax_zero]

theorem cost_deriv_axes [NeZero m] (hp : 1 < p) (lim : Limit p) (f : Fibres (d+1) m) (k : Fin (d+1))
    {i : Fin m} (hi : t ∈ segment i) :
    HasDerivAt (lossCost p f k)
      (axes k t (fun x => PentProjection.scaled p (line (sectionAt f i) k x) t) +
        ∑ l, otherAxes k l i t (fun x => PentProjection.tax p f k x t)) t :=
  axes_rate hi k (fun x => tax_deriv hp lim f k x hi)

variable [NeZero m]

theorem cost_sum_deriv (hp : 1 < p) (lim : Limit p) (f : Fibres (d+1) m) (q : Pt (d+1))
    {i : Fin m} (hi : t ∈ segment i) :
    HasDerivAt (fun s => ∑ k, q k*lossCost p f k s)
      ((∑ k, q k * axes k t (fun x => PentProjection.scaled p (line (sectionAt f i) k x) t)) +
        ∑ l, ∑ j : Fin d, q (l.succAbove j)*lossCost p (border f l i) j t) t := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    (cost_deriv_axes hp lim f k hi).const_mul (q k)
  simp only [mul_add] at hd
  rw [Finset.sum_add_distrib, cost_faces] at hd
  exact hd
end JointEntropy.Grid.PentWall
