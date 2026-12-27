import JointEntropy.HexEvalSlope
import JointEntropy.HexFineEnvelope

/-! Pass from the endpoint tests to the original six-dimensional
energy. The positive branch uses the actual derivative at the unshifted
label. At a negative label the zero-slope expression is exact. -/
open Real Set
namespace JointEntropy.Hex.Eval

private theorem choose_charge (s : Scene) {n : ℝ} (hn : 0 ≤ n) :
    let t := s.t
    let T := shift s.y s.u
    ∃ m : ℝ, (if s.positive then m ∈ Icc 0 M else m = 0) ∧
      (1+0.157+s.u)*M + s.u - t + n*sixD s.u s.y T +
        (1+n)*sixP sixNegative (-t) - n*sixP sixNegative (T-t) ≤
      charge s.positive n m s.u s.y t := by
  intro t T
  have hs : if s.positive then t ≤ 0 else 0 ≤ t := s.sign
  by_cases h : s.positive = true
  · rw [ite_eq_left h] at hs
    let m := positiveSlope F (-t)
    have hF : 1 ≤ F := by norm_num [F]
    have hm : m ∈ Icc 0 M := by
      rw [show M = F-1 by norm_num [F,M]]
      exact positiveSlope_mem hF (-t)
    refine ⟨m, by rwa [ite_eq_left h], ?_⟩
    have hT : 0 ≤ T := (fine_shift_bounds s.hu s.hy).1
    have hj : J m T ≤ positivePrice F (T-t)-positivePrice F (-t) := by
      rw [sub_eq_neg_add T t]
      exact pos_jump (neg_nonneg.mpr hs) hT
    have ha : positivePrice F (-t) = m*(-t)-C m := positivePrice_slope_eq hF (-t)
    have hp : sixP sixNegative (-t) = positivePrice F (-t) := by
      rw [sixP, neg_neg, sixNegative_of_nonpos hs, sub_zero]
      rfl
    have hpt : sixP sixNegative (T-t) = positivePrice F (T-t) := by
      rw [sixP, sixNegative_of_nonpos (neg_nonpos.mpr (sub_nonneg.mpr (hs.trans hT))), sub_zero]
      rfl
    rw [hp, hpt]
    simp only [charge, ite_eq_left h]
    unfold T at hj ⊢
    linarith only [ha, mul_le_mul_of_nonneg_left hj hn]
  · rw [ite_eq_right h] at hs
    refine ⟨0, by rw [ite_eq_right h], ?_⟩
    have he : sixP sixNegative (-t) = -sixNegative t := by
      rw [sixP, neg_neg, positivePrice, ite_eq_left (neg_nonpos.mpr hs), zero_sub]
    rw [he]
    simp only [charge, ite_eq_right h]
    unfold T
    exact le_of_eq (by ring)

theorem energy_of_scene {p z b : ℝ} (hH : 0 < H₁ p z) (hb : b ∈ Ioc (0:ℝ) 1)
    (h : ∀ (s : Scene) {k n m : ℝ}, 2 ≤ k → n ∈ Icc 0 9 → n ≤ k-1 →
      GoodSlope s.positive m → trueRaw s (g p z) (D p z) (S p z/H₁ p z) k n m ≤ -tax s.positive) :
    Energy p z b := by
  intro n u y ℓ k hn hnk hu hy hℓ hyℓ hk ξ
  let t := -log ℓ+u-ξ
  let positive := decide (t ≤ 0)
  have hsign : if positive then t ≤ 0 else 0 ≤ t := by
    by_cases ht : t ≤ 0
    · simp [positive,ht]
    · simpa [positive,ht] using (not_le.mp ht).le
  let s : Scene := ⟨positive,b,u,y,ℓ,ξ,hb,hu,hy,hℓ,hyℓ,hsign⟩
  obtain ⟨m,hm,hcharge⟩ := choose_charge s hn.1
  have hr := slope_reduce s (g p z) (D p z) (S p z/H₁ p z) k n
    (fun _ hm => h s hk hn hnk hm) m hm
  have hD : D p z/H₁ p z = (1+g p z)*D p z := by
    rw [g]
    field_simp
    ring
  rw [sixEnergy, hD]
  simp only [trueRaw, raw, F, s, Scene.t, Scene.Q] at hr
  simp only [s, Scene.t, M] at hcharge
  linarith only [hr,hcharge]

end JointEntropy.Hex.Eval
