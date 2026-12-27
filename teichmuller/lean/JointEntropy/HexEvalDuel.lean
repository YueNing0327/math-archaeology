import JointEntropy.HexEvalPenalty
import JointEntropy.HexEvalLabel

/-! six-small.md §§4–5. After extracting the logarithmic multiplier,
the positive-label branch leaves a nonnegative coefficient of ξ. The
two remaining extrema are taken independently on the logarithmic cap;
on the affine cap the negative exponential term can be discarded. -/

open Real Set
namespace JointEntropy.Hex.Eval

variable {g D S k K W n m R q : ℝ}

private theorem geometry_charge (s : Scene) (hm : 0 ≤ m)
    (hr : s.positive = true → R ≤ 1) :
    0 ≤ s.v m R ∧
    charge s.positive n m s.u s.y s.t + R*(s.t-log s.u-s.u) ≤
      s.geometry n R m + s.v m R*s.ξ := by
  by_cases h : s.positive = true
  · have hv := add_nonneg (sub_nonneg.mpr (hr h)) hm
    have ht : -s.t ≤ s.ξ-s.u-s.y := by
      unfold Scene.t
      linarith only [s.hyℓ]
    simp only [Scene.v, charge, Scene.geometry, ite_eq_left h, pos]
    refine ⟨hv, ?_⟩
    linarith only [mul_le_mul_of_nonneg_left ht hv]
  · simp only [Scene.v, charge, Scene.geometry, ite_eq_right h, neg]
    exact ⟨le_rfl, le_of_eq (by ring)⟩

private theorem label_duel (s : Scene) {v : ℝ} (hg : 0 < g) (hD : 0 < D)
    (hk : 2 ≤ k) (hK : K ∈ Ioc (0:ℝ) k) (hv : 0 ≤ v) (hR : 0 ≤ R)
    (hq : q ∈ Icc (0:ℝ) (2*g)) :
    bill k K g s.ξ + v*s.ξ + R*log (s.b*exp s.ξ) - D*K*(s.b*exp s.ξ) - g*Cb s.b ≤
      duel s.low k K g D R v q := by
  have hχ := mul_pos s.hb.1 (exp_pos s.ξ)
  have hDK := mul_pos hD hK.1
  have hgk := mul_le_mul_of_nonneg_left hk hg.le
  have he : log (s.b*exp s.ξ) = log s.b + s.ξ := by
    rw [log_mul s.hb.1.ne' (exp_pos _).ne', log_exp]
  cases hl : s.low with
  | true =>
    have hw : -g*k ≤ v+R := by linarith only [hg, hgk, hv, hR]
    have hlabel := bill_bound hg hk hK hw s.ξ
    have hlog := log_le_log s.hb.1 (low_size s hl).le
    rw [duel, ite_eq_left rfl, he]
    linarith only [hlabel, mul_le_mul_of_nonneg_left hlog hR,
      mul_le_mul_of_nonneg_left (cap_low s hl) hg.le, mul_nonneg hDK.le hχ.le]
  | false =>
    have hw : -g*k ≤ v-q := by linarith only [hgk, hv, hq.2]
    have hlabel := bill_bound hg hk hK hw s.ξ
    have hchi := exp_bound (add_nonneg hq.1 hR) hDK _ hχ
    have hlog := mul_le_mul_of_nonpos_right hq.2 (log_nonpos s.hb.1.le s.hb.2)
    rw [he] at hchi
    rw [duel, ite_eq_right (by decide), cap_high s hl, he]
    linarith only [hlabel, hchi, hlog]

theorem raw_bound (s : Scene) {g D S k K W n m R q : ℝ} (hg : 0 < g) (hD : 0 < D)
    (hk : 2 ≤ k) (hK : K ∈ Ioc (0:ℝ) k) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hR : 0 ≤ R) (hr : s.positive = true → R ≤ 1) (hu : s.u = 0 → R = 0)
    (hq : q ∈ Icc (0:ℝ) (2*g)) :
    raw s g D S k K W n m ≤ 2.157 + F*W - S + s.geometry n R m +
      dualFee ((1+n)*g) R + duel s.low k K g D R (s.v m R) q := by
  have hp := penalty s (mul_pos (add_pos_of_pos_of_nonneg zero_lt_one hn) hg) hR hu
  obtain ⟨hv,hc⟩ := geometry_charge (n := n) s hm hr
  have hl := label_duel s hg hD hk hK hv hR hq
  unfold bill at hl
  unfold raw
  linarith only [hp, hc, hl]

end JointEntropy.Hex.Eval

