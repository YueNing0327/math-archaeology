import JointEntropy.BoxParam
import JointEntropy.FaceFormula
import JointEntropy.FaceMarginal
import JointEntropy.LongSide
import JointEntropy.DerivativeUnique

/-!
Positive entries prevent normalized half-widths from tending to zero or infinity
on any box sublevel set. Thus a centered minimizer exists even before we know
whether boxes win against arbitrary competitors.
-/
noncomputable section
open MeasureTheory Set
namespace Teichmuller

variable {n : ℕ} {a : Table n} {p : ℝ} {s : Point n}

/-- Off the fixed direction the mean is exactly 1/2; the fixed coordinate
has constant absolute value 1. -/
private theorem cube_face_abs (i j : Fin n) :
    1/2 ≤ faceAvg (-1) 1 i 1 (fun x : Point n => |x j|) := by
  have hc (k : Fin n) : (-1 : Point n) k < (1 : Point n) k := by norm_num
  by_cases hij : i = j
  · subst j
    have he : (∫ x, |x i| ∂boxFace (-1 : Point n) 1 i 1) =
        (boxFace (-1 : Point n) 1 i 1).real univ := by
      calc
        _ = ∫ _x, (1:ℝ) ∂boxFace (-1 : Point n) 1 i 1 := by
          apply integral_congr_ae
          filter_upwards [boxFace_ae_eq (-1) 1 i 1] with x hx
          simp [hx]
        _ = _ := by simp
    rw [faceAvg, he, div_self (boxFace_real_pos hc i 1).ne']
    norm_num
  rw [faceAvg_one hc hij 1 (fun t => |t|) continuous_id'.abs,
    long_abs_center (hc j).le (by simp)]
  norm_num

private theorem cube_face_lower (ha : 0 ≤ a) (hp : 1 ≤ p) (hs : ∀ k, 0 < s k) (i j : Fin n) :
    (a i j)^(1/p) * s j / 2 ≤
      faceAvg (-1) 1 i 1 (fun x => weight a p i (fun k => s k * x k)) := by
  let c := (a i j)^(1/p) * s j
  have hc : 0 ≤ c := mul_nonneg (Real.rpow_nonneg (ha i j) _) (hs j).le
  have h1 : (1:ℝ) ∈ Icc ((-1 : Point n) i) ((1 : Point n) i) := by norm_num
  have hm : Continuous (fun x : Point n => c * |x j|) := by fun_prop
  have hw : Continuous (fun x : Point n => weight a p i (fun k => s k * x k)) :=
    (weight_continuous a hp i).comp (by fun_prop)
  have hi : (∫ x, c * |x j| ∂boxFace (-1) 1 i 1) ≤
      ∫ x, weight a p i (fun k => s k * x k) ∂boxFace (-1) 1 i 1 := by
    apply integral_mono (boxFace_continuous_integrable hm i h1)
      (boxFace_continuous_integrable hw i h1)
    intro x
    have h := weight_coord_le ha hp i j (fun k => s k * x k)
    rw [abs_mul, abs_of_pos (hs j), ← mul_assoc] at h
    exact h
  calc
    _ = c * (1/2) := by unfold c; ring
    _ ≤ c * faceAvg (-1) 1 i 1 (fun x => |x j|) :=
      mul_le_mul_of_nonneg_left (cube_face_abs i j) hc
    _ ≤ _ := by
      rw [faceAvg, faceAvg, ← mul_div_assoc, ← integral_const_mul]
      exact div_le_div_of_nonneg_right hi measureReal_nonneg

variable [NeZero n]

/-- Compactness argument: fix the first half-width at one. Sublevels admit
a product of positive compact intervals containing every relevant candidate. -/
private theorem normalized_minimizer (f : Point n → ℝ) (c : Table n) (hc : Positive c)
    (hf : ContinuousOn f {s | ∀ i, 0 < s i})
    (hhom : ∀ s : Point n, ∀ t : ℝ, 0 < t → f (t • s) = f s)
    (hratio : ∀ s : Point n, (∀ k, 0 < s k) → ∀ i j, c i j * s j / s i ≤ f s) :
    ∃ s : Point n, (∀ k, 0 < s k) ∧ s 0 = 1 ∧
      ∀ t : Point n, (∀ k, 0 < t k) → f s ≤ f t := by
  let C := f 1
  have hC : 0 < C := (hc 0 0).trans_le (by simpa using hratio 1 (by simp) 0 0)
  let lo : Point n := fun i => c i 0 / C
  let hi : Point n := fun i => C / c 0 i
  let S := Icc lo hi ∩ {s : Point n | s 0 = 1}
  have hmem (t : Point n) (ht : ∀ i, 0 < t i) (ht0 : t 0 = 1) (hv : f t ≤ C) : t ∈ S := by
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, ht0⟩
    · have h := (hratio t ht i 0).trans hv
      rw [ht0, mul_one, div_le_iff₀ (ht i)] at h
      exact (div_le_iff₀ hC).mpr (by rwa [mul_comm])
    · have h := (hratio t ht 0 i).trans hv
      rw [ht0, div_one] at h
      exact (le_div_iff₀ (hc 0 i)).mpr (by rwa [mul_comm])
  have hpos {t : Point n} (ht : t ∈ S) (i : Fin n) : 0 < t i :=
    (div_pos (hc i 0) hC).trans_le (ht.1.1 i)
  have hk : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_eq (continuous_apply (0:Fin n)) continuous_const)
  have hunit : (1 : Point n) ∈ S := hmem _ (by simp) rfl le_rfl
  obtain ⟨s, hs, hbest⟩ := hk.exists_isMinOn ⟨1, hunit⟩ (hf.mono (fun _ h => hpos h))
  refine ⟨s, hpos hs, hs.2, ?_⟩
  intro t ht
  rcases le_total C (f t) with h | h
  · exact (hbest hunit).trans h
  have he := hhom t _ (inv_pos.mpr (ht 0))
  have hscaled : (t 0)⁻¹ • t ∈ S := by
    apply hmem _ _ _ (he.le.trans h)
    · exact fun i => mul_pos (inv_pos.mpr (ht 0)) (ht i)
    · exact inv_mul_cancel₀ (ht 0).ne'
  exact (hbest hscaled).trans_eq he

omit [NeZero n] in
/-- A single ordered pair of coordinates controls the aspect ratio. -/
theorem boxObjective_ratio (ha : 0 ≤ a) (hp : 1 ≤ p)
    (hs : ∀ k, 0 < s k) (i j : Fin n) :
    (a i j)^(1/p) * s j / (2 * s i) ≤ boxObjective a p s := by
  rw [show (a i j)^(1/p) * s j / (2 * s i) = (a i j)^(1/p) * s j / 2 / s i by ring]
  refine (div_le_div_of_nonneg_right (cube_face_lower ha hp hs i j) (hs i).le).trans ?_
  unfold boxObjective
  refine Finset.single_le_sum (f := fun k => faceAvg (-1) 1 k 1
    (fun x => weight a p k (fun z => s z * x z)) / s k) ?_ (Finset.mem_univ i)
  intro k _
  refine div_nonneg ?_ (hs k).le
  exact (div_nonneg (mul_nonneg (Real.rpow_nonneg (ha k j) _) (hs j).le)
    (by norm_num)).trans (cube_face_lower ha hp hs k j)

/-- The minimum is attained at strictly positive half-widths, normalized by s₀=1. -/
theorem boxObjective_min (ha : Positive a) (hp : 1 ≤ p) :
    ∃ s : Point n, (∀ k, 0 < s k) ∧ s 0 = 1 ∧
      ∀ t : Point n, (∀ k, 0 < t k) → boxObjective a p s ≤ boxObjective a p t := by
  refine normalized_minimizer (boxObjective a p) (fun i j => (a i j)^(1/p) / 2)
    (fun i j => div_pos (Real.rpow_pos_of_pos (ha i j) _) (by norm_num))
    (boxObjective_continuous a hp)
    (fun t _ ht => boxObjective_smul ha.nonneg hp t ht) ?_
  intro t ht i j
  refine le_trans (le_of_eq ?_) (boxObjective_ratio ha.nonneg hp ht i j)
  ring

omit [NeZero n] in
theorem centered_box_cost (ha : 0 ≤ a) (hp : 1 ≤ p) (hs : ∀ i, 0 < s i)
    (hc : ∀ i, (-s) i < s i) :
    cost a p (boxRegion (-s) s hc) = ENNReal.ofReal (boxObjective a p s) := by
  rw [box_cost ha hp, boxObjective_centered ha hp hs]

/-- The same positive half-widths minimize among all translated and
null-set-modified boxes, with the original extended-real perimeter cost. -/
theorem best_box_centered (ha : Positive a) (hp : 1 ≤ p) :
    ∃ s : Point n, (∀ k, 0 < s k) ∧ s 0 = 1 ∧
      ∃ B : Region n, B.carrier = boxSet (-s) s ∧ IsBox B ∧
        cost a p B = ENNReal.ofReal (boxObjective a p s) ∧
        ∀ E : Region n, IsBox E → cost a p B ≤ cost a p E := by
  obtain ⟨s, hs, hs0, hbest⟩ := boxObjective_min ha hp
  have hc (i : Fin n) : (-s) i < s i := neg_lt_self (hs i)
  have hcost := centered_box_cost ha.nonneg hp hs hc
  refine ⟨s, hs, hs0, boxRegion (-s) s hc, rfl, boxRegion_isBox hc, hcost, ?_⟩
  rintro E ⟨l, u, h, hE⟩
  rw [hcost, cost_congr (C := boxRegion l u h) _ _ hE, box_cost ha.nonneg hp]
  apply ENNReal.ofReal_le_ofReal
  exact (hbest _ (fun i => half_pos (sub_pos.mpr (h i)))).trans (boxObjective_le ha.nonneg hp h)

/-- Existence among boxes alone; no assertion of optimality among all regions. -/
theorem best_box (ha : Positive a) (hp : 1 ≤ p) :
    ∃ B : Region n, IsBox B ∧ (∀ E : Region n, IsBox E → cost a p B ≤ cost a p E) := by
  obtain ⟨_, _, _, B, _, hB, _, hbest⟩ := best_box_centered ha hp
  exact ⟨B, hB, hbest⟩

/-- A failure of universal box optimality gives one region beating every
box for the same table; no interchange of infimum and strict inequality. -/
theorem not_boxWins_iff_defeat (hp : 1 ≤ p) : ¬ BoxWins n p ↔ Defeat n p := by
  refine ⟨?_, Defeat.not_boxWins⟩
  intro h
  unfold BoxWins at h
  push Not at h
  obtain ⟨a, ha, hw⟩ := h
  obtain ⟨B, hB, hbest⟩ := best_box ha hp
  obtain ⟨E, hE⟩ := hw B hB
  exact ⟨a, ha, E, fun C hC => hE.trans_le (hbest C hC)⟩

end Teichmuller

