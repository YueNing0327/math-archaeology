import JointEntropy.CutDefs

/-! A signed chart of the unit face. Reflections preserve each row weight;
the chart derivative changes only the sign of the chosen tangential axis. -/

open Teichmuller
namespace JointEntropy.Grid

variable {d : ℕ} {a : Table (d+1)} {p : ℝ} {u : Pt (d+1) → ℝ}

theorem liftPt_contDiff (k : Fin (d+1)) (e : Sign d) :
    ContDiff ℝ 1 (liftPt k e) := by
  rw [contDiff_pi, Fin.forall_iff_succAbove k]
  constructor
  · simp only [liftPt, Fin.insertNth_apply_same]
    exact contDiff_const
  · intro i
    have hi : ContDiff ℝ 1 (fun y : Pt d => y i) := contDiff_apply ℝ _ i
    cases h : e i
    · simpa only [liftPt, Fin.insertNth_apply_succAbove, reflectPt, h, Bool.false_eq_true,
        ite_false] using hi.neg
    · simpa only [liftPt, Fin.insertNth_apply_succAbove, reflectPt, h, ite_true] using hi

theorem liftPt_continuous (k : Fin (d+1)) (e : Sign d) :
    Continuous (liftPt k e) := (liftPt_contDiff k e).continuous

theorem lift_contDiff (hu : ContDiff ℝ 1 u) (k : Fin (d+1)) (e : Sign d) :
    ContDiff ℝ 1 (fun y => u (liftPt k e y)) :=
  hu.comp (liftPt_contDiff k e)

private theorem insert_continuous (k : Fin (d+1)) :
    Continuous (fun y : Pt d => (k.insertNth 1 y : Pt (d+1))) := by
  apply continuous_pi
  rw [Fin.forall_iff_succAbove k]
  constructor
  · simp only [Fin.insertNth_apply_same]
    exact continuous_const
  · intro i
    simp only [Fin.insertNth_apply_succAbove]
    exact continuous_apply i

theorem tangentFee_continuous (a : Table (d+1)) (hp : 1 ≤ p) (k : Fin (d+1)) (i : Fin d) :
    Continuous (tangentFee a p k i) :=
  (weight_continuous a hp (k.succAbove i)).comp (insert_continuous k)

theorem normalFee_continuous (ha : Positive a) (hp : 1 < p) (k : Fin (d+1)) :
    Continuous (normalFee a p k) := by
  unfold normalFee radial
  simp only [Fin.insertNth_apply_same, abs_one, Real.one_rpow, mul_one]
  refine continuous_const.mul (((weight_continuous a hp.le k).comp
    (insert_continuous k)).rpow_const ?_)
  intro y
  have h := weight_coord_le ha.nonneg hp.le k k (k.insertNth 1 y)
  rw [Fin.insertNth_apply_same, abs_one, mul_one] at h
  exact Or.inl ((Real.rpow_pos_of_pos (ha k k) _).trans_le h).ne'

private theorem lift_abs (k : Fin (d+1)) (e : Sign d) (y : Pt d) :
    ∀ j, |liftPt k e y j| = |(k.insertNth 1 y : Pt (d+1)) j| := by
  rw [Fin.forall_iff_succAbove k]
  constructor
  · simp [liftPt]
  · intro i
    cases h : e i <;> simp [liftPt, reflectPt, h]

theorem weight_lift (a : Table (d+1)) (p : ℝ) (k j : Fin (d+1)) (e : Sign d) (y : Pt d) :
    weight a p j (liftPt k e y) = weight a p j (k.insertNth 1 y) := by
  simp only [weight, lift_abs k e y]

theorem normal_lift (a : Table (d+1)) (p : ℝ) (k : Fin (d+1)) (e : Sign d) (y : Pt d) :
    radial a p k (liftPt k e y) = normalFee a p k y := by
  rw [normalFee, radial, radial, lift_abs k e y k, weight_lift]

theorem tangent_lift (a : Table (d+1)) (p : ℝ) (k : Fin (d+1)) (i : Fin d)
    (e : Sign d) (y : Pt d) :
    weight a p (k.succAbove i) (liftPt k e y) = tangentFee a p k i y :=
  weight_lift a p k (k.succAbove i) e y

private theorem lift_axis (k : Fin (d+1)) (i : Fin d) (e : Sign d) (y : Pt d) :
    fderiv ℝ (liftPt k e) y (Pi.single i 1) =
      (if e i then (1:ℝ) else -1) • (Pi.single (k.succAbove i) 1 : Pt (d+1)) := by
  have hd := (liftPt_contDiff k e).differentiable one_ne_zero y
  have heq (j : Fin (d+1)) :
      fderiv ℝ (liftPt k e) y (Pi.single i 1) j =
        fderiv ℝ (fun z => liftPt k e z j) y (Pi.single i 1) := by
    rw [fderiv_apply hd]
    rfl
  apply funext
  rw [Fin.forall_iff_succAbove k]
  constructor
  · rw [heq]
    simp only [liftPt, Fin.insertNth_apply_same, (hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) y).fderiv,
      zero_apply, Pi.smul_apply, Pi.single_eq_of_ne (k.succAbove_ne i).symm, smul_zero]
  · intro j
    rw [heq]
    have hproj := hasFDerivAt_apply (𝕜 := ℝ) j y
    simp only [liftPt, Fin.insertNth_apply_succAbove, reflectPt, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, Fin.succAbove_right_inj]
    cases h : e j
    · simp only [Bool.false_eq_true, ite_false]
      change fderiv ℝ (-(fun z : Pt d => z j)) y _ = _
      rw [hproj.neg.fderiv, neg_apply, ContinuousLinearMap.proj_apply]
      by_cases he : j = i
      · subst j; simp [h]
      · simp [he]
    · simp only [ite_true]
      rw [hproj.fderiv, ContinuousLinearMap.proj_apply]
      by_cases he : j = i
      · subst j; simp [h]
      · simp [he]

theorem direction_lift (hu : ContDiff ℝ 1 u) (k : Fin (d+1)) (i : Fin d)
    (e : Sign d) (y : Pt d) :
    direction (fun z => u (liftPt k e z)) i y =
      (if e i then (1:ℝ) else -1) * direction u (k.succAbove i) (liftPt k e y) := by
  change fderiv ℝ (u ∘ liftPt k e) y (Pi.single i 1) = _
  rw [fderiv_comp y ((hu.differentiable one_ne_zero) _)
      ((liftPt_contDiff k e).differentiable one_ne_zero y),
    ContinuousLinearMap.comp_apply, lift_axis, map_smul, smul_eq_mul]
  rfl

theorem variation_lift (a : Table (d+1)) (p : ℝ) (hu : ContDiff ℝ 1 u)
    (k : Fin (d+1)) (i : Fin d) (e : Sign d) (y : Pt d) :
    variationTerm a p u (k.succAbove i) (liftPt k e y) =
      tangentFee a p k i y * |direction (fun z => u (liftPt k e z)) i y| := by
  rw [variationTerm, tangent_lift, direction_lift hu, abs_mul]
  cases h : e i <;> simp

end JointEntropy.Grid
