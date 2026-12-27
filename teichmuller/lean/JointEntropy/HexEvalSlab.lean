import JointEntropy.HexEvalShear

/-! six-small.md §6.2. Interpolate the original affine majorant at a
fixed scene and label; no dual witness needs to agree across nodes.
The upper n boundary changes slope at k=10, not at the tail cutoff. -/
noncomputable section
namespace JointEntropy.Hex.Eval
open Set Real

def Node (g D S k K W : ℝ) : Prop :=
  ∀ (s : Scene) {n m : ℝ}, (n=0 ∨ n=min (k-1) 9) → GoodSlope s.positive m →
    raw s g ((1+g)*D) S k K W n m ≤ -tax s.positive

def Settled (g D S l r : ℝ) : Prop :=
  ∀ (s : Scene) {k n m : ℝ}, k ∈ Icc l r → n ∈ Icc 0 9 → n ≤ k-1 →
    GoodSlope s.positive m → trueRaw s g D S k n m ≤ -tax s.positive

variable {g D S k K W l r x : ℝ}

private theorem line_le {t a b c : ℝ} (hlr : l < r) (hk : k ∈ Icc l r)
    (ha : a ≤ t) (hb : b ≤ t)
    (he : (r-l)*c = (r-k)*a + (k-l)*b) : c ≤ t := by
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hlr)).mp
  rw [he]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hk.2))
    (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hk.1))).trans_eq (by ring)

private theorem affine (s : Scene) (g D S m : ℝ) :
    ∃ A B C U V : ℝ, ∀ k K W n : ℝ, raw s g D S k K W n m =
      A+B*k+C*K+U*W+V*n := by
  refine ⟨raw s g D S 0 0 0 0 m, g*(1+s.ξ+positivePrice F s.ξ), -(g+D*s.b)*exp s.ξ, F,
    charge s.positive 1 m s.u s.y s.t-charge s.positive 0 m s.u s.y s.t-g*s.Q, ?_⟩
  intro k K W n
  simp only [raw, charge]
  split <;> ring

private theorem Node.fill (h : Node g D S k K W) (hk : 2 ≤ k)
    (s : Scene) {n m : ℝ} (hn : n ∈ Icc 0 9) (hnk : n ≤ k-1)
    (hm : GoodSlope s.positive m) :
    raw s g ((1+g)*D) S k K W n m ≤ -tax s.positive := by
  have ht : 0 < min (k-1) 9 := lt_min (by linarith only [hk]) (by norm_num)
  have hu : n ∈ Icc 0 (min (k-1) 9) := ⟨hn.1, le_min hnk hn.2⟩
  refine line_le ht hu (h s (Or.inl rfl) hm) (h s (Or.inr rfl) hm) ?_
  obtain ⟨A,B,C,U,V,he⟩ := affine s g ((1+g)*D) S m
  rw [he, he, he]
  ring

private theorem along (hlr : l < r) (hk : k ∈ Icc l r)
    (ha : Node g D S l (stretch x l) (shear x l))
    (hb : Node g D S r (stretch x r) (shear x r))
    (s : Scene) {n m a b : ℝ} (hm : GoodSlope s.positive m)
    (hna : a=0 ∨ a=min (l-1) 9) (hnb : b=0 ∨ b=min (r-1) 9)
    (he : (r-l)*n = (r-k)*a+(k-l)*b) :
    raw s g ((1+g)*D) S k (stretch x k) (shear x k) n m ≤ -tax s.positive := by
  refine line_le hlr hk (ha s hna hm) (hb s hnb hm) ?_
  obtain ⟨A,B,C,U,V,h⟩ := affine s g ((1+g)*D) S m
  rw [h, h, h]
  simp only [stretch, shear]
  linear_combination V*he

theorem slab (hg : 0 ≤ g) (hD : 0 ≤ D) (hl : 2 ≤ l) (hlr : l < r) (hx : 2 ≤ x)
    (hcut : r ≤ 10 ∨ 10 ≤ l)
    (ha : Node g D S l (stretch x l) (shear x l))
    (hb : Node g D S r (stretch x r) (shear x r)) : Settled g D S l r := by
  intro s k n m hk hn hnk hm
  have hk' := hl.trans hk.1
  have hnode : Node g D S k (stretch x k) (shear x k) := by
    intro q j μ hj hμ
    rcases hj with rfl|rfl
    · exact along hlr hk ha hb q hμ (Or.inl rfl) (Or.inl rfl) (by ring)
    refine along hlr hk ha hb q hμ (Or.inr rfl) (Or.inr rfl) ?_
    rcases hcut with hc|hc
    · rw [min_eq_left (by linarith only [hc,hk.2] : k-1 ≤ 9),
        min_eq_left (by linarith only [hc,hlr] : l-1 ≤ 9),
        min_eq_left (by linarith only [hc] : r-1 ≤ 9)]
      ring
    · rw [min_eq_right (by linarith only [hc,hk.1] : 9 ≤ k-1),
        min_eq_right (by linarith only [hc] : 9 ≤ l-1),
        min_eq_right (by linarith only [hc,hlr] : 9 ≤ r-1)]
      ring
  refine le_trans ?_ (hnode.fill hk' s hn hnk hm)
  have hw := mul_le_mul_of_nonneg_left (wtangent hx hk') (by norm_num [F] : 0 ≤ F)
  have hc : 0 ≤ g+(1+g)*D*s.b :=
    add_nonneg hg (mul_nonneg (mul_nonneg (by positivity) hD) s.hb.1.le)
  have hK := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ktangent hx hk') hc) (exp_pos s.ξ).le
  unfold trueRaw raw
  linarith only [hw,hK]

theorem beyond (hg : 0 ≤ g) (hD : 0 ≤ D)
    (h : Node g D S 12 (12-2*log 2) (2*log 2-1)) (s : Scene) {k n m : ℝ}
    (hk : 12 ≤ k) (hn : n ∈ Icc 0 9) (hnk : n ≤ k-1) (hm : GoodSlope s.positive m) :
    trueRaw s g D S k n m ≤ -tax s.positive := by
  refine (raw_tail s hg hD hk n m S).trans (h.fill (by norm_num) s hn ?_ hm)
  rcases hk.eq_or_lt with rfl | _
  · exact hnk
  · linarith only [hn.2]

end JointEntropy.Hex.Eval
end
