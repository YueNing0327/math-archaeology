import JointEntropy.StableDefs

/-!
# Equalizing directional gains by a potential

Balance preserves the sum of the gains. Pinning one coordinate removes the
constant kernel of the weighted graph Laplacian; at a maximum of a null
vector all the terms have one sign, so every off-diagonal neighbor ties it.
-/

noncomputable section
namespace Teichmuller.Mix

variable {n : ℕ} {Q : Table n}

theorem motion_sum (hb : ∀ i, (∑ j, Q i j) = ∑ j, Q j i) (v : Point n) :
    ∑ i, motion Q v i = 0 := by
  simp only [motion, mul_sub, Finset.sum_sub_distrib]
  rw [sub_eq_zero, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, hb i]

variable [NeZero n]

/-- The opposite of the motion plus a common scalar, the first potential. -/
private def pinned (Q : Table n) : Point n →ₗ[ℝ] Point n where
  toFun v i := v 0 - motion Q v i
  map_add' v w := by
    funext i
    have ha (j : Fin n) :
        Q i j * ((v j + w j) - (v i + w i)) =
          Q i j * (v j - v i) + Q i j * (w j - w i) := by ring
    simp only [Pi.add_apply, motion, ha, Finset.sum_add_distrib]
    ring
  map_smul' a v := by
    funext i
    have hs (j : Fin n) :
        Q i j * (a*v j - a*v i) = a * (Q i j * (v j - v i)) := by ring
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, motion, hs, ← Finset.mul_sum]
    ring

private lemma pinned_sum (hb : ∀ i, (∑ j, Q i j) = ∑ j, Q j i) (v : Point n) :
    (∑ i, pinned Q v i) = (n:ℝ) * v 0 := by
  change ∑ i, (v 0 - motion Q v i) = _
  rw [Finset.sum_sub_distrib, motion_sum hb, sub_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma pinned_injective (hq : ∀ i j, i ≠ j → 0 < Q i j)
    (hb : ∀ i, (∑ j, Q i j) = ∑ j, Q j i) : Function.Injective (pinned Q) := by
  apply LinearMap.ker_eq_bot.mp
  refine LinearMap.ker_eq_bot'.mpr fun v hv => ?_
  have hzero : v 0 = 0 := by
    have h := pinned_sum hb v
    rw [hv] at h
    have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    exact (mul_eq_zero.mp (by simpa using h.symm : (n:ℝ)*v 0 = 0)).resolve_left hn
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  have hi0 : motion Q v i = 0 := by
    have h : v 0 - motion Q v i = 0 := congrFun hv i
    exact (sub_eq_zero.mp h).symm.trans hzero
  have hn (j : Fin n) (hj : j ∈ Finset.univ) : Q i j * (v j - v i) ≤ 0 := by
    rcases eq_or_ne i j with rfl | h
    · simp
    exact mul_nonpos_of_nonneg_of_nonpos (hq i j h).le (sub_nonpos.mpr (hi j hj))
  have he (j : Fin n) : v j = v i := by
    rcases eq_or_ne i j with rfl | h
    · rfl
    have heq := (Finset.sum_eq_zero_iff_of_nonpos hn).mp hi0 j (Finset.mem_univ j)
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left (hq i j h).ne')
  funext j
  exact (he j).trans ((he 0).symm.trans hzero)

/-- In fact the new value at every row can be set to the arithmetic mean,
with no sign requirement on the input vector or the diagonal entries. -/
theorem equalize_gain (hq : ∀ i j, i ≠ j → 0 < Q i j)
    (hb : ∀ i, (∑ j, Q i j) = ∑ j, Q j i) (g : Point n) :
    ∃ v : Point n, ∀ i, g i + motion Q v i = (∑ j, g j) / (n:ℝ) := by
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective (pinned_injective hq hb) g
  have ht := pinned_sum hb v
  rw [hv] at ht
  refine ⟨v, fun i => ?_⟩
  have hi : v 0 - motion Q v i = g i := congrFun hv i
  rw [ht, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n)), ← hi, sub_add_cancel]

theorem exists_potential (hq : ∀ i j, i ≠ j → 0 < Q i j)
    (hb : ∀ i, (∑ j, Q i j) = ∑ j, Q j i) (g : Point n) (hg : 0 < ∑ i, g i) :
    ∃ v : Point n, ∀ i, 0 < g i + motion Q v i := by
  obtain ⟨v, hv⟩ := equalize_gain hq hb g
  refine ⟨v, fun i => ?_⟩
  rw [hv]
  exact div_pos hg (Nat.cast_pos.mpr (NeZero.pos n))

end Teichmuller.Mix
end
