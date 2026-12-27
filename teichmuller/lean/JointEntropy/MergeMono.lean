import JointEntropy.MergeDefs
import JointEntropy.MergeMeanBase

/-! Fixing a free coordinate at one can only increase the denominator
of every other marginal. The tilt is needed only for the diagonal part. -/
open MeasureTheory Set Function
namespace JointEntropy.Grid

variable {d : ℕ} {c : Pt (d+1)} {p : ℝ}

private theorem fixed_face_le {f : Pt (d+1) → ℝ} (hf : Continuous f) (i : Fin (d+1))
    (hw : ∀ u ∈ unit (d+1), f (update u i 1) ≤ f u) :
    (∫ x in unit d, f (i.insertNth 1 x)) ≤ ∫ u in unit (d+1), f u := by
  have hi : Continuous (fun u => f (update u i 1)) :=
    hf.comp (continuous_id'.update i continuous_const)
  have h := setIntegral_mono_on (unit_integrable hi) (unit_integrable hf)
    (unit_measurable _) hw
  rw [unit_split hi i] at h
  simpa only [Fin.update_insertNth, setIntegral_const, Real.volume_real_Ioo,
    sub_zero, max_eq_left zero_le_one, one_smul] using h

private theorem fixed_disc_le (hp : 1 < p) (hc : 0 ≤ c) (i : Fin (d+1))
    (u : Pt (d+1)) (hu : u ∈ unit (d+1)) :
    disc p (powerSum p c (update u i 1)) ≤ disc p (powerSum p c u) := by
  have h := unit_sub _ hu
  have he : u ≤ update u i 1 := by
    intro j
    by_cases hj : j = i
    · subst j; rw [update_self]; exact h.2 i
    · rw [update_of_ne hj]
  have hu' : update u i 1 ≤ (1 : Pt (d+1)) := by
    intro j
    by_cases hj : j = i
    · subst j; rw [update_self]; exact le_rfl
    · rw [update_of_ne hj]; exact h.2 j
  have hi := loss_mono hp hc h ⟨h.1.trans he, hu'⟩ he
  unfold loss at hi
  linarith only [hi]

private theorem fixed_qpart_le (hp : 1 < p) (hc : 0 ≤ c)
    (i : Fin (d+1)) (j : Fin d) (u : Pt (d+1)) (hu : u ∈ unit (d+1)) :
    qPart p c (update u i 1) (i.succAbove j) ≤ qPart p c u (i.succAbove j) := by
  rw [qPart, qPart, update_of_ne (i.succAbove_ne j)]
  exact mul_le_mul_of_nonneg_left (fixed_disc_le hp hc i u hu)
    (mul_nonneg (hc _) (Real.rpow_nonneg (abs_nonneg _) _))

/-- The discount on the unit wall is the boosted lower-dimensional
discount, corrected by the share of the original diagonal. -/
theorem disc_insert_one (p : ℝ) (hc : 0 ≤ c) (i : Fin (d+1)) (x : Pt d) :
    disc p (powerSum p c (i.insertNth 1 x)) =
      (1 - tilt c i) * (boost p c i * disc p (powerSum p (merged c i) x)) := by
  have hci : 0 < 1+c i := add_pos_of_pos_of_nonneg zero_lt_one (hc i)
  have hpos := add_nonneg zero_le_one (powerSum_nonneg p (merged_nonneg hc i) x)
  have ht : 1 - tilt c i = 1 / (1+c i) := by
    unfold tilt
    field_simp
    ring
  rw [disc, powerSum_merged p hc i x, Real.mul_rpow hci.le hpos, ht, disc, gamma, neg_sub,
    Real.rpow_sub_one hci.ne', boost]
  ring

theorem qPart_insert_one (p : ℝ) (hc : 0 ≤ c) (i : Fin (d+1)) (x : Pt d) (j : Fin d) :
    qPart p c (i.insertNth 1 x) (i.succAbove j) =
      boost p c i * qPart p (merged c i) x j := by
  have hci : 0 < 1+c i := add_pos_of_pos_of_nonneg zero_lt_one (hc i)
  have ht : 1 - tilt c i = 1 / (1+c i) := by
    unfold tilt
    field_simp
    ring
  rw [qPart, qPart, Fin.insertNth_apply_succAbove, disc_insert_one p hc, ht]
  unfold merged
  ring

/-- Only the diagonal loses the fraction tilt. All other marginals
of the merged row are bounded by the respective original marginals. -/
theorem merge_mono (hp : 1 < p) (hc : 0 ≤ c) (i : Fin (d+1)) :
    let b := merged c i
    let L := boost p c i
    (1-tilt c i)*(L*gMean p b) ≤ gMean p c ∧
      ∀ j, L*qMean p b j ≤ qMean p c (i.succAbove j) := by
  constructor
  · have h := fixed_face_le (disc_power_continuous hp hc) i (fixed_disc_le hp hc i)
    simp_rw [disc_insert_one p hc i, integral_const_mul] at h
    exact h
  · intro j
    have h := fixed_face_le (qPart_continuous hp hc (i.succAbove j)) i
      (fixed_qpart_le hp hc i j)
    simp_rw [qPart_insert_one p hc i, integral_const_mul] at h
    exact h

end JointEntropy.Grid
