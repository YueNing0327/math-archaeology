import JointEntropy.ThreeDefs

/-! Each cell of a two-dimensional face has nonnegative net margin.
The two consecutive wall positions differ in exactly one ambient
coordinate; use the triangle inequality before taking cell averages. -/

noncomputable section
open MeasureTheory Set Function Teichmuller
namespace JointEntropy.Grid.Three

variable {m : ℕ} {a : Table 3} {p : ℝ}

private theorem diagonal_lower (ha : Positive a) (hp : 1 ≤ p) (i : Fin 3) :
    (a i i)^(1/p) ≤ rowMean a p i := by
  have hw : ∀ j : Fin 3, (-1:Point 3) j < (1:Point 3) j := by
    intro j; change (-1:ℝ) < 1; norm_num
  have hi : Integrable (weight a p i) (boxFace (-1) 1 i 1) :=
    boxFace_weight_integrable hp i (by change (1:ℝ) ∈ Icc (-1) 1; norm_num)
  have h := integral_mono_ae (integrable_const ((a i i)^(1/p))) hi
    ((boxFace_ae_eq (-1) 1 i 1).mono fun x hx => by
      simpa only [hx, abs_one, mul_one] using weight_coord_le ha.nonneg hp i i x)
  rw [rowMean, faceAvg, le_div_iff₀ (boxFace_real_pos hw i 1), mul_comm]
  rwa [integral_const, smul_eq_mul] at h

private theorem axis_cost (ha : Positive a) (hp : 1 ≤ p) (u : Fin 3) (m : ℕ) :
    weight a p u (update (0 : Point 3) u (1/(m:ℝ))) = (a u u)^(1/p) / m := by
  have hp0 := zero_lt_one.trans_le hp
  rw [weight_update_eq]
  simp only [Pi.zero_apply, abs_zero, Real.zero_rpow hp0.ne', mul_zero,
    Finset.sum_const_zero, add_zero]
  rw [Real.mul_rpow (ha _ _).le (Real.rpow_nonneg (abs_nonneg _) _), one_div p,
    Real.rpow_rpow_inv (abs_nonneg _) hp0.ne', abs_of_nonneg (by positivity : 0 ≤ 1/(m:ℝ)),
    mul_one_div]

private theorem wall_move (k : Fin 3) (i : Fin 2) (j : Fin m) (y : Pt 2) :
    (k.insertNth 1 (update y i (edgeTop j)) : Point 3) =
      k.insertNth 1 (update y i (edgeBot j)) + update (0 : Point 3) (k.succAbove i) (1/(m:ℝ)) := by
  funext b
  revert b
  refine k.forall_iff_succAbove.mpr ⟨?_, ?_⟩
  · simp only [Pi.add_apply, Fin.insertNth_apply_same, update_of_ne (k.ne_succAbove i),
      Pi.zero_apply, add_zero]
  intro b
  simp only [Pi.add_apply, Fin.insertNth_apply_succAbove]
  by_cases h : b = i
  · subst b
    rw [update_self, update_self, update_self, edgeTop, edgeBot, add_div]
  rw [update_of_ne h, update_of_ne h, update_of_ne (Fin.succAbove_right_injective.ne h),
    Pi.zero_apply, add_zero]

private theorem cell_compare {f g : Pt 2 → ℝ} (x : Cell 2 m)
    (hf : Continuous f) (hg : Continuous g) (hle : ∀ y, f y ≤ g y) :
    avg x f ≤ avg x g := by
  have hpt : Continuous (point x) := by unfold point; fun_prop
  exact integral_mono (unit_integrable (hf.comp hpt)) (unit_integrable (hg.comp hpt))
    (fun u => hle (point x u))

private theorem cell_constant (x : Cell 2 m) (s : ℝ) : avg x (fun _ => s) = s := by
  rw [avg, setIntegral_const, measureReal_def, unit_volume, ENNReal.toReal_one, one_smul]

private theorem wall_le (ha : Positive a) (hp : 1 ≤ p) (k : Fin 3) (i : Fin 2) (x : Cell 2 m) :
    delta (tangentFee a p k i) i x ≤ rowMean a p (k.succAbove i) / m := by
  have hcont (t : ℝ) : Continuous (fun y : Pt 2 => tangentFee a p k i (update y i t)) :=
    (tangentFee_continuous a hp k i).comp (continuous_id'.update i continuous_const)
  refine le_trans ?_ (div_le_div_of_nonneg_right (diagonal_lower ha hp (k.succAbove i))
    (Nat.cast_nonneg m))
  rw [← cell_constant x ((a (k.succAbove i) (k.succAbove i))^(1/p) / m)]
  refine cell_compare x ((hcont _).sub (hcont _)) continuous_const ?_
  intro y
  unfold tangentFee
  rw [wall_move, sub_le_iff_le_add', ← axis_cost ha hp]
  exact weight_add_le ha.nonneg hp _ _ _

/-- A cell meeting an added rectangle cannot decrease the sum of margins. -/
theorem margin_nonneg [NeZero m] (ha : Positive a) (hp : 1 < p) (k : Fin 3) (x : Cell 2 m) :
    0 ≤ margin (fun y => (∑ i, rowMean a p i) - normalFee a p k y)
      (tangentFee a p k) x := by
  let L := ∑ i : Fin 2, rowMean a p (k.succAbove i)
  have hlow : L ≤ avg x (fun y => (∑ i, rowMean a p i) - normalFee a p k y) := by
    rw [← cell_constant x L]
    refine cell_compare x continuous_const (continuous_const.sub (normalFee_continuous ha hp k)) ?_
    intro y
    rw [Fin.sum_univ_succAbove _ k]
    have h : normalFee a p k y ≤ rowMean a p k :=
      (radial_le ha hp.le k _).trans (diagonal_lower ha hp.le k)
    unfold L
    linarith only [h]
  unfold margin
  apply sub_nonneg.mpr
  refine le_trans ?_ (div_le_div_of_nonneg_right hlow (Nat.cast_nonneg m))
  rw [show L = ∑ i : Fin 2, rowMean a p (k.succAbove i) from rfl, Finset.sum_div]
  exact Finset.sum_le_sum fun i _ => wall_le ha hp.le k i x

end JointEntropy.Grid.Three
end
