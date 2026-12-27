import JointEntropy.LinearDefs

/-! Widths of coordinate sections, including joint measurability in the
level and all coordinates. We use finite positive lengths on occupied
sections; no regularity of the level boundary is required. -/

noncomputable section
open MeasureTheory Set Function
open scoped ENNReal
namespace Teichmuller

variable {n : ℕ} {S : Set (Point n)} {u : Point n → ℝ} {t : ℝ} {x : Point n}

theorem openWidth_measurable (hS : IsOpen S) (i : Fin n) : Measurable (openWidth S i) := by
  have hg : MeasurableSet {p : Point n × ℝ | update p.1 i p.2 ∈ S} :=
    (hS.preimage (continuous_update i)).measurableSet
  exact (measurable_measure_prodMk_left (ν := volume) hg).ennreal_toReal

theorem openWidth_update (S : Set (Point n)) (i : Fin n) (x : Point n) (r : ℝ) :
    openWidth S i (update x i r) = openWidth S i x := by
  simp only [openWidth, update_idem]

theorem openWidth_finite (hb : Bornology.IsBounded S) (i : Fin n) (x : Point n) :
    volume {r : ℝ | update x i r ∈ S} ≠ ⊤ := by
  have hc : IsCompact ((fun y : Point n => y i) '' closure S) :=
    hb.isCompact_closure.image (continuous_apply i)
  refine measure_ne_top_of_subset ?_ hc.measure_lt_top.ne
  intro r hr
  exact ⟨update x i r, subset_closure hr, update_self ..⟩

theorem openWidth_pos (hS : IsOpen S) (hb : Bornology.IsBounded S)
    (i : Fin n) (hx : x ∈ S) : 0 < openWidth S i x := by
  have hop : IsOpen {r : ℝ | update x i r ∈ S} :=
    hS.preimage (continuous_const.update i continuous_id')
  have hne : {r : ℝ | update x i r ∈ S}.Nonempty := ⟨x i, by simpa⟩
  exact ENNReal.toReal_pos (hop.measure_pos volume hne).ne' (openWidth_finite hb i x)

theorem widthAt_update (u : Point n → ℝ) (i : Fin n) (t : ℝ) (x : Point n) (r : ℝ) :
    widthAt u i t (update x i r) = widthAt u i t x :=
  openWidth_update {z | t < u z} i x r

theorem widthAt_bounded (hc : HasCompactSupport u) (ht : 0 ≤ t) :
    Bornology.IsBounded {x | t < u x} := by
  have hh : IsCompact (tsupport u) := hc
  exact hh.isBounded.subset fun _ hx =>
    subset_tsupport u (mem_support.mpr (ht.trans_lt hx).ne')

theorem widthAt_finite (hc : HasCompactSupport u) (i : Fin n) (ht : 0 ≤ t) (x : Point n) :
    volume {r : ℝ | t < u (update x i r)} ≠ ⊤ :=
  openWidth_finite (widthAt_bounded hc ht) i x

theorem widthAt_pos_nonneg (hd : Continuous u) (hc : HasCompactSupport u)
    (i : Fin n) (ht : 0 ≤ t) (hx : t < u x) : 0 < widthAt u i t x :=
  openWidth_pos (isOpen_lt continuous_const hd) (widthAt_bounded hc ht) i hx

theorem widthAt_pos (hd : Continuous u) (hc : HasCompactSupport u)
    (i : Fin n) (ht : 0 < t) (hx : t < u x) : 0 < widthAt u i t x :=
  widthAt_pos_nonneg hd hc i ht.le hx

theorem widthAt_joint (hd : Continuous u) (i : Fin n) :
    Measurable (uncurry (widthAt u i)) := by
  have hg : MeasurableSet {p : (ℝ × Point n) × ℝ | p.1.1 < u (update p.1.2 i p.2)} :=
    (isOpen_lt continuous_fst.fst (hd.comp (continuous_fst.snd.update i continuous_snd))).measurableSet
  exact (measurable_measure_prodMk_left (ν := volume) hg).ennreal_toReal

theorem widthAt_measurable (hd : Continuous u) (i : Fin n) (t : ℝ) :
    Measurable (widthAt u i t) := openWidth_measurable (isOpen_lt (show Continuous (fun _ : Point n => t) from continuous_const) hd) i

theorem chargeAt_joint (hd : Continuous u) (i j : Fin n) :
    Measurable (uncurry (chargeAt u i j)) := by
  have hs : MeasurableSet {z : ℝ × Point n | z.1 < u z.2} :=
    (isOpen_lt continuous_fst (hd.comp continuous_snd)).measurableSet
  unfold uncurry chargeAt
  refine Measurable.ite hs (Measurable.ennreal_ofReal ?_) measurable_const
  by_cases h : i = j
  · simp only [h, ite_true]
    exact measurable_const
  · simp only [ite_eq_right h]
    exact (widthAt_joint hd j).div (measurable_const.mul (widthAt_joint hd i))

theorem projectedAt_joint (hd : Continuous u) (i j : Fin n) :
    Measurable (uncurry (projectedAt u i j)) := by
  have hs : MeasurableSet {z : ℝ × Point n | z.1 < u z.2} :=
    (isOpen_lt continuous_fst (hd.comp continuous_snd)).measurableSet
  have hj : Measurable (fun z : ℝ × Point n => |z.2 j|) :=
    ((continuous_apply j).comp continuous_snd).abs.measurable
  exact Measurable.ite hs ((measurable_const.mul hj).div (widthAt_joint hd i)).ennreal_ofReal
    measurable_const

theorem chargeAt_measurable (hd : Continuous u) (i j : Fin n) (t : ℝ) :
    Measurable (chargeAt u i j t) := (chargeAt_joint hd i j).comp (show Measurable (fun x : Point n => (t,x)) from measurable_prodMk_left)

theorem projectedAt_measurable (hd : Continuous u) (i j : Fin n) (t : ℝ) :
    Measurable (projectedAt u i j t) := (projectedAt_joint hd i j).comp (show Measurable (fun x : Point n => (t,x)) from measurable_prodMk_left)

end Teichmuller

