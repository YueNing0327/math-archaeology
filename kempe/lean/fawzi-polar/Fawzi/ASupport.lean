import Fawzi.Support
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Contact under maximization

Only a strict improvement and an upper bound of order D are needed. This
avoids differentiating a support function, or requiring a unique maximizer
away from t = 0. The parameter c = 4 is for (3), c = 1 for (14).
-/

noncomputable section
open Filter Topology

namespace Fawzi.A

/-- If the gain at x pays for the displacement penalty then x is O(t). -/
theorem displacement_bound {D : ℕ} (hD : 4 ≤ D) {x c t : ℝ} (hc : 0 < c)
    (hx : |x| ≤ 1 / 2) (hs : (x - c * t) ^ 2 ≤ |x| ^ D) :
    |x| ≤ 2 * c * |t| := by
  have hpow : |x| ^ D ≤ |x| ^ 4 :=
    pow_le_pow_of_le_one (abs_nonneg x) (by linarith) hD
  have hs' : |x - c * t| ≤ |x| ^ 2 :=
    abs_le_of_sq_le_sq ((hs.trans hpow).trans_eq (by ring)) (sq_nonneg _)
  have htri := abs_sub_abs_le_abs_sub x (c * t)
  rw [abs_mul, abs_of_pos hc] at htri
  nlinarith only [htri, hs', mul_le_mul_of_nonneg_left hx (abs_nonneg x)]

/-- Transfer the local cost estimate to a punctured two-sided support estimate.
The lower witness uses x = c * t, whereas the upper estimate may use any
chosen maximizer. -/
theorem supportGap_bound {D : ℕ} (hD : 4 ≤ D) {c K : ℝ} (hc : 0 < c) (hK : 0 < K)
    {g Δ x u w : ℝ → ℝ}
    (hlocal : ∀ᶠ z in 𝓝 (0 : ℝ), z ^ 2 - g z ≤ |z| ^ D ∧ (z ≠ 0 → 0 < z ^ 2 - g z))
    (hx : Tendsto x (𝓝[≠] 0) (𝓝 0))
    (hlower : ∀ᶠ t in 𝓝[≠] 0, ∃ k : ℝ, 0 < k ∧ k * ((c*t)^2 - g (c*t)) ≤ Δ t)
    (hupper : ∀ᶠ t in 𝓝[≠] 0, g (x t) ≤ u t ∧ 0 < w t ∧ w t ≤ K ∧
      Δ t = w t * (x t ^ 2 - u t - (x t - c*t)^2)) :
    ∀ᶠ t in 𝓝[≠] 0, 0 < Δ t ∧ Δ t ≤ (K * (2*c)^D) * |t|^D := by
  have hct : Tendsto (fun t : ℝ => c * t) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := c)).mul
      (tendsto_nhdsWithin_of_tendsto_nhds
        (s := ({0}ᶜ : Set ℝ)) (tendsto_id (x := 𝓝 (0 : ℝ))))
  have hsmall : ∀ᶠ z in 𝓝 (0 : ℝ), |z| ≤ 1 / 2 := by
    refine Metric.eventually_nhds_iff.mpr ⟨1 / 2, by norm_num, ?_⟩
    intro z hz
    simpa [Real.dist_eq] using hz.le
  have hne : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hne, hlower, hupper, hx.eventually hlocal,
    hx.eventually hsmall, hct.eventually hlocal] with t ht hlo hup hg hxs hgain
  obtain ⟨k, hk, hk'⟩ := hlo
  obtain ⟨hu, hw, hw', heq⟩ := hup
  have hpos : 0 < Δ t := (mul_pos hk (hgain.2 (mul_ne_zero hc.ne' ht))).trans_le hk'
  have hpay := (mul_pos_iff_of_pos_left hw).mp (heq ▸ hpos :
    0 < w t * (x t ^ 2 - u t - (x t - c*t)^2))
  have hdx := displacement_bound hD hc hxs (by linarith only [hpay, hu, hg.1] :
    (x t - c*t)^2 ≤ |x t|^D)
  refine ⟨hpos, ?_⟩
  calc
    Δ t = _ := heq
    _ ≤ K * |x t| ^ D := mul_le_mul hw'
      (by linarith only [hu, hg.1, sq_nonneg (x t - c*t)]) hpay.le hK.le
    _ ≤ K * (2*c*|t|)^D := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) hdx D) hK.le
    _ = _ := by rw [mul_pow (2*c), mul_assoc]

/-- A compact set and uniqueness only at t = 0 suffice for localization of
every selection of maximizers. -/
theorem maximizing_tendsto {E : Type*} [TopologicalSpace E] {S : Set E} (hS : IsCompact S)
    {f : ℝ → E → ℝ} (hf : Continuous (fun p : ℝ × E => f p.1 p.2))
    {z : E} (hz : z ∈ S) (hstrict : ∀ y ∈ S, y ≠ z → f 0 y < f 0 z)
    {p : ℝ → E} (hp : ∀ t, p t ∈ S) (hmax : ∀ t, IsMaxOn (f t) S (p t)) :
    Tendsto p (𝓝 0) (𝓝 z) := by
  refine tendsto_def.mpr ?_
  intro U hU
  have hgood : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ S, y ∈ U ∨ f t y < f t z := by
    refine hS.eventually_forall_of_forall_eventually (P := fun t y => y ∈ U ∨ f t y < f t z) ?_
    intro y hy
    by_cases he : y = z
    · subst y
      have hmem : ∀ᶠ a : ℝ × E in 𝓝 (0, z), a.2 ∈ U :=
        (continuous_snd.tendsto (0, z)).eventually hU
      exact hmem.mono fun _ h => Or.inl h
    · have hcont : Continuous (fun a : ℝ × E => f a.1 z) :=
        hf.comp (continuous_fst.prodMk continuous_const)
      exact (hf.continuousAt.eventually_lt hcont.continuousAt
        (x₀ := (0, y)) (hstrict y hy he)).mono fun _ h => Or.inr h
  exact hgood.mono fun t ht => (ht (p t) (hp t)).resolve_right (not_lt.mpr (hmax t hz))

/-- Inverse coordinates at the exposed point. The denominator need not be
positive outside this chart. This matters for the single-block construction. -/
def chartX (c b X V : ℝ) : ℝ := c * X / (1 + (V + b))

def chartU (c b V : ℝ) : ℝ := c ^ 2 * (1 - (V + b)) / (1 + (V + b))

/-- Local hypotheses on the actual primal body in the two displayed linear
coordinates. Here V is the centered coordinate (v in (3)). -/
structure ContactChart {E : Type*} [TopologicalSpace E] (S : Set E) (X V : E → ℝ)
    (c b : ℝ) (g : ℝ → ℝ) (z : E) : Prop where
  mem : z ∈ S
  horizontal : X z = 0
  vertical : V z = 1 - b
  strict : ∀ y ∈ S, y ≠ z → V y < V z
  feasible : ∀ᶠ ξ in 𝓝 (0 : ℝ), 0 ≤ g ξ ∧ ∃ y ∈ S,
    X y = 2 * c * ξ / (c ^ 2 + g ξ) ∧ V y = (c ^ 2 - g ξ) / (c ^ 2 + g ξ) - b
  optimal : ∀ᶠ y in 𝓝 z, y ∈ S → g (chartX c b (X y) (V y)) ≤ chartU c b (V y)

/-- Both changes of coordinates give the same completion of the square. -/
theorem projected_gap {c u : ℝ} (b x t : ℝ) (h : c ^ 2 + u ≠ 0) :
    2*t*(2*c*x / (c^2+u)) + (1-t^2)*((c^2-u) / (c^2+u) - b) -
    (1+t^2 - b*(1-t^2)) = 2 / (c^2+u) * (x^2 - u - (x-c*t)^2) := by
  field_simp
  ring

/-- The same identity in terms of the local inverse. -/
theorem chart_gap {c b V : ℝ} (X t : ℝ) (hc : 0 < c) (h : 1 + (V + b) ≠ 0) :
    2*t*X + (1-t^2)*V - (1+t^2 - b*(1-t^2)) =
      (1 + (V + b)) / c^2 * ((chartX c b X V)^2 - chartU c b V -
        (chartX c b X V - c*t)^2) := by
  unfold chartX chartU
  field_simp
  ring

/-- The local chart plus a cost gain control the *global* support maximum.
No assumption about uniqueness or continuity of the optimizing choice at
nonzero parameters is used. -/
theorem contactChart_max {E : Type*} [TopologicalSpace E] {S : Set E} (hS : IsCompact S)
    {X V : E → ℝ} (hX : Continuous X) (hV : Continuous V)
    {c b : ℝ} (hc : 0 < c) {g : ℝ → ℝ} {z : E}
    (hchart : ContactChart S X V c b g z)
    {D : ℕ} (hD : 4 ≤ D)
    (hlocal : ∀ᶠ ξ in 𝓝 (0 : ℝ), ξ ^ 2 - g ξ ≤ |ξ| ^ D ∧ (ξ ≠ 0 → 0 < ξ ^ 2 - g ξ))
    {H : ℝ → ℝ} (hmajor : ∀ t, ∀ y ∈ S, 2*t*X y + (1-t^2)*V y ≤ H t)
    (hattain : ∀ t, ∃ y ∈ S, 2*t*X y + (1-t^2)*V y = H t) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < H t - (1+t^2 - b*(1-t^2)) ∧
      H t - (1+t^2 - b*(1-t^2)) ≤ (2 / c^2 * (2*c)^D) * |t|^D := by
  choose p hp he using hattain
  let f (t : ℝ) (y : E) := 2*t*X y + (1-t^2)*V y
  have hf : Continuous (fun a : ℝ × E => f a.1 a.2) := by
    unfold f
    fun_prop
  have hlim : Tendsto p (𝓝[≠] 0) (𝓝 z) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    refine maximizing_tendsto hS hf hchart.mem ?_ hp ?_
    · intro y hy hyz
      simpa [f] using hchart.strict y hy hyz
    · intro t y hy
      exact (hmajor t y hy).trans_eq (he t).symm
  have hden : 0 < 1 + (V z + b) := by rw [hchart.vertical]; linarith
  have hdcont : Continuous (fun y => 1 + (V y + b)) := by fun_prop
  let x (t : ℝ) := chartX c b (X (p t)) (V (p t))
  let u (t : ℝ) := chartU c b (V (p t))
  let w (t : ℝ) := (1 + (V (p t) + b)) / c^2
  let Δ (t : ℝ) := H t - (1+t^2 - b*(1-t^2))
  refine supportGap_bound (Δ := Δ) (x := x) (u := u) (w := w)
    hD hc (by positivity : 0 < 2 / c^2) hlocal ?_ ?_ ?_
  · have hx : ContinuousAt (fun y => chartX c b (X y) (V y)) z :=
      (continuous_const.mul hX).continuousAt.div hdcont.continuousAt hden.ne'
    have hzero : chartX c b (X z) (V z) = 0 := by simp [chartX, hchart.horizontal]
    have hx' : Tendsto x (𝓝[≠] 0) (𝓝 (chartX c b (X z) (V z))) := hx.tendsto.comp hlim
    rw [hzero] at hx'
    exact hx'
  · have hct : Tendsto (fun t : ℝ => c * t) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := c)).mul
        (tendsto_nhdsWithin_of_tendsto_nhds
          (s := ({0}ᶜ : Set ℝ)) (tendsto_id (x := 𝓝 (0 : ℝ))))
    filter_upwards [hct.eventually hchart.feasible] with t ht
    obtain ⟨hgn, y, hy, hxy, hvy⟩ := ht
    have hd : 0 < c^2 + g (c*t) := add_pos_of_pos_of_nonneg (by positivity) hgn
    refine ⟨2 / (c^2 + g (c*t)), by positivity, ?_⟩
    have hpro := projected_gap b (c*t) t hd.ne'
    rw [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hpro
    rw [← hpro, ← hxy, ← hvy]
    exact sub_le_sub_right (hmajor t y hy) _
  · have hde : ∀ᶠ y in 𝓝 z, 0 < 1 + (V y + b) :=
      continuousAt_const.eventually_lt hdcont.continuousAt hden
    filter_upwards [hlim.eventually hchart.optimal, hlim.eventually hde] with t hop hd
    have hv : V (p t) ≤ V z := by
      rcases eq_or_ne (p t) z with h | h
      · exact le_of_eq (congrArg V h)
      · exact (hchart.strict _ (hp t) h).le
    rw [hchart.vertical] at hv
    refine ⟨hop (hp t), div_pos hd (by positivity),
      div_le_div_of_nonneg_right (by linarith only [hv]) (sq_nonneg _), ?_⟩
    dsimp only [Δ]
    rw [← he t]
    exact chart_gap (X (p t)) t hc hd.ne'

/-- Unconditionally, our vector direction evaluates to the planar objective. -/
theorem direction_dot {ι : Type} [Fintype ι] (e f y : ι → ℝ) (t : ℝ) :
    dotProduct (fun i => 2*t*e i + (1-t^2)*f i) y =
      2*t*dotProduct e y + (1-t^2)*dotProduct f y := by
  change dotProduct ((2*t) • e + (1-t^2) • f) y = _
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]

/-- Transfer to the support function in the original ambient space, including
all auxiliary coordinates, not only a planar projection. -/
theorem contactChart_support {ι : Type} [Fintype ι] {S : Set (ι → ℝ)} (hS : IsCompact S)
    {e f : ι → ℝ} {c b : ℝ} (hc : 0 < c) {g : ℝ → ℝ} {z : ι → ℝ}
    (hchart : ContactChart S (dotProduct e) (dotProduct f) c b g z)
    {D : ℕ} (hD : 4 ≤ D)
    (hlocal : ∀ᶠ ξ in 𝓝 (0 : ℝ), ξ ^ 2 - g ξ ≤ |ξ| ^ D ∧ (ξ ≠ 0 → 0 < ξ ^ 2 - g ξ)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      0 < support S (fun i => 2*t*e i + (1-t^2)*f i) - (1+t^2 - b*(1-t^2)) ∧
      support S (fun i => 2*t*e i + (1-t^2)*f i) - (1+t^2 - b*(1-t^2)) ≤
        (2 / c^2 * (2*c)^D) * |t|^D := by
  refine contactChart_max hS (continuous_const.dotProduct continuous_id)
    (continuous_const.dotProduct continuous_id) hc hchart hD hlocal
    (H := fun t => support S (fun i => 2*t*e i + (1-t^2)*f i)) ?_ ?_
  · intro t y hy
    rw [← direction_dot]
    exact dotProduct_le_support hS _ hy
  · intro t
    obtain ⟨y, hy, he⟩ := support_attained hS ⟨z, hchart.mem⟩
      (fun i => 2*t*e i + (1-t^2)*f i)
    exact ⟨y, hy, (direction_dot e f y t).symm.trans he⟩

/-- An explicit arc in the true topological frontier. The comparison support
is positive near zero when b < 1, as it is in both constructions. -/
theorem contactChart_arc {ι : Type} [Fintype ι] {S : Set (ι → ℝ)} (hS : IsCompact S)
    {e f : ι → ℝ} {c b : ℝ} (hc : 0 < c) (hb : b < 1) {g : ℝ → ℝ} {z : ι → ℝ}
    (hchart : ContactChart S (dotProduct e) (dotProduct f) c b g z)
    {D : ℕ} (hD : 4 ≤ D)
    (hlocal : ∀ᶠ ξ in 𝓝 (0 : ℝ), ξ ^ 2 - g ξ ≤ |ξ| ^ D ∧ (ξ ≠ 0 → 0 < ξ ^ 2 - g ξ)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      let n := fun i => 2*t*e i + (1-t^2)*f i
      let Δ := support S n - (1+t^2 - b*(1-t^2))
      0 < support S n ∧ (fun i => n i / support S n) ∈ frontier (polar S) ∧
        Δ ≠ 0 ∧ |Δ| ≤ (2 / c^2 * (2*c)^D) * |t|^D := by
  have hcont : Continuous (fun t : ℝ => 1+t^2 - b*(1-t^2)) := by fun_prop
  have hbase : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 1+t^2 - b*(1-t^2) :=
    continuousAt_const.eventually_lt hcont.continuousAt (by simpa using sub_pos.mpr hb)
  filter_upwards [contactChart_support hS hc hchart hD hlocal,
    hbase.filter_mono nhdsWithin_le_nhds] with t ht hpos
  have hs := hpos.trans (sub_pos.mp ht.1)
  exact ⟨hs, normalize_mem_frontier_polar hS ⟨z, hchart.mem⟩ hs,
    ht.1.ne', (abs_of_pos ht.1).trans_le ht.2⟩

end Fawzi.A

