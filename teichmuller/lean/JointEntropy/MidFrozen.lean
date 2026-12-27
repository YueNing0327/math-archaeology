import JointEntropy.MidPriceArea

/-! Freeze the original vertical cost before replacing the physical
sections by initial intervals. The horizontal lengths are recomputed. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy

def bottomRows (I : ℝ → Set ℝ) (y : ℝ) := Ioo 0 (volume.real (I y))

def frozenTerm (r : ℝ) (U : Set ℝ) (I : ℝ → Set ℝ) (z : ℝ × ℝ) :=
  midRowPrice r (midVerticalCost (I z.1) - midCrossCost U (bottomRows I) z)

def frozenPrice (r : ℝ) (U : Set ℝ) (I : ℝ → Set ℝ) :=
  ∫ z, frozenTerm r U I z ∂sheet U (bottomRows I)

def prefixGap (l v : ℝ) := Real.log (1-v/l) + 2*Real.log 2*(v/l)

def removedCost (A : Set ℝ) : ℝ :=
  1 + midVerticalCost A + positivePrice 1.377 (midVerticalCost A)

def deleteBill (A : Set ℝ) :=
  let l := volume.real A
  let v := height 0.173 A
  v * removedCost A + (l-v)*(1.377 * prefixGap l v)

theorem bottom_graph {I : ℝ → Set ℝ}
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    MeasurableSet {z : ℝ × ℝ | z.2 ∈ bottomRows I z.1} := by
  have hm := (measurable_measure_prodMk_left (ν := volume) hI).ennreal_toReal
  exact (measurableSet_lt (show Measurable (fun _ : ℝ × ℝ => (0:ℝ)) from measurable_const) measurable_snd).inter
    (measurableSet_lt measurable_snd (hm.comp measurable_fst))

theorem bottom_bounded {I : ℝ → Set ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hs : ∀ y, I y ⊆ Ioo 0 R) (y : ℝ) : bottomRows I y ⊆ Ioo 0 R :=
  Ioo_subset_Ioo_right ((measureReal_mono (μ := volume) (hs y) measure_Ioo_lt_top.ne).trans_eq
    (by rw [Real.volume_real_Ioo, sub_zero, max_eq_left hR]))

theorem bottom_length (I : ℝ → Set ℝ) (y : ℝ) :
    volume.real (bottomRows I y) = volume.real (I y) := by
  rw [bottomRows, Real.volume_real_Ioo, sub_zero, max_eq_left measureReal_nonneg]

theorem first_sub_bottom (I : ℝ → Set ℝ) (y : ℝ) :
    firstRowsAt 0.173 I y ⊆ bottomRows I y :=
  Ioo_subset_Ioo_right (sub_le_self _ (height_at_bounds (by norm_num) _).1)

end JointEntropy

