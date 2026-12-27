import Fawzi.AExpansion
import Fawzi.Support
import Fawzi.AOrder
import Mathlib.Algebra.MvPolynomial.Funext

/-! Homogenize before taking the transverse initial form. -/

open Filter Topology
namespace Fawzi.A

theorem initial_form_zero {d k : ℕ} (hk : k ≤ d) {g : ℕ → ℝ → ℝ}
    (hc : ∀ i ≤ d, ContinuousAt (g i) 0)
    (hlo : ∀ i < k, ∀ u, g i u = 0)
    (hz : ∀ᶠ u in 𝓝 (0 : ℝ), ∑ i ∈ Finset.range (d+1), g i u * u ^ i = 0) :
    g k 0 = 0 := by
  let F (i : ℕ) (u : ℝ) := g i u * u ^ (i-k)
  have ht : Tendsto (fun u => ∑ i ∈ Finset.range (d+1), F i u)
      (𝓝[≠] (0 : ℝ)) (𝓝 (∑ i ∈ Finset.range (d+1), F i 0)) := by
    apply tendsto_finsetSum
    intro i hi
    exact ((hc i (by simpa using hi)).mul (continuousAt_id.pow _)).continuousWithinAt
  have hv : (∑ i ∈ Finset.range (d+1), F i 0) = g k 0 := by
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))]
    · simp [F]
    intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · simp [F, hlo _ h]
    · simp [F, zero_pow (Nat.sub_ne_zero_of_lt h)]
  rw [hv] at ht
  apply tendsto_nhds_unique ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin, hz.filter_mono nhdsWithin_le_nhds] with u hu he
  have hu0 : u ≠ 0 := hu
  apply mul_right_cancel₀ (pow_ne_zero k hu0)
  rw [zero_mul, Finset.sum_mul, ← he]
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_or_ge i k with h | h
  · simp [F, hlo _ h]
  · simp only [F, mul_assoc, ← pow_add, Nat.sub_add_cancel h]

variable {ι : Type} [Fintype ι] {S : Set (ι → ℝ)}


/-- One transverse direction suffices. At t = 0, δ = b and τ = 1 the
unnormalized vector f + v ranges over the entire ambient space. -/
theorem transverse_order {P : MvPolynomial ι ℝ} (hP : BoundaryEquation S P)
    (hS : IsCompact S) (hne : S.Nonempty) (e f : ι → ℝ) {b : ℝ} (hb : b < 1)
    {D : ℕ} {C : ℝ}
    (hgap : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      let δ := support S (fun i => 2*t*e i + (1-t^2)*f i) - (1 + t^2 - b*(1-t^2))
      0 < δ ∧ δ ≤ C * |t| ^ D) :
    D ≤ 2 * P.totalDegree := by
  classical
  let d := P.totalDegree
  have hpt : ∃ w, MvPolynomial.eval w P ≠ 0 := by
    by_contra! hz
    exact hP.1 (MvPolynomial.funext (by intro w; rw [hz, map_zero]))
  obtain ⟨w, hw⟩ := hpt
  let v := fun i => w i - f i
  obtain ⟨c, hdeg, heval⟩ := exists_expansion P e f v b
  have hcoeff : ∃ k ≤ d, ∃ j ≤ d, c k j ≠ 0 := by
    by_contra! h
    have h1 : 1 + (0:ℝ)^2 - b*(1-0^2) + b = 1 := by ring
    have he := heval 0 b 1 (by rw [h1]; exact one_ne_zero)
    rw [h1, one_pow, one_mul] at he
    have he' : (fun i => (2*0*e i + (1-(0:ℝ)^2)*f i + 1*v i)/1) = w := by
      funext i; dsimp [v]; ring
    rw [he'] at he
    apply hw
    rw [he]
    apply Finset.sum_eq_zero
    intro k hk
    apply mul_eq_zero_of_left
    apply Finset.sum_eq_zero
    intro j hj
    simp [h k (by simpa [d] using hk) j (by simpa [d] using hj)]
  let k := Nat.find hcoeff
  have hk : k ≤ d ∧ ∃ j ≤ d, c k j ≠ 0 := Nat.find_spec hcoeff
  let n (t : ℝ) := fun i => 2*t*e i + (1-t^2)*f i
  let b₀ (t : ℝ) := 1 + t^2 - b*(1-t^2)
  let Δ (t : ℝ) := support S (n t) - b₀ t
  have hΔ : ∀ᶠ t in 𝓝[≠] (0:ℝ), 0 < Δ t ∧ Δ t ≤ C * |t| ^ D := hgap
  apply order_le_of_relation (hdeg k hk.1) hk.2 (Δ := Δ) (C := C)
  · exact hΔ.mono fun _ h => ⟨h.1.ne', by rw [abs_of_pos h.1]; exact h.2⟩
  have hb₀ : ∀ᶠ t in 𝓝 (0:ℝ), 0 < b₀ t := by
    have hc : Continuous b₀ := by unfold b₀; fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simp [b₀, hb]))
  filter_upwards [hΔ, hb₀.filter_mono nhdsWithin_le_nhds] with t ht hp
  let z (u : ℝ) := fun i => n t i + u * v i
  let s (u : ℝ) := support S (z u)
  have hs : Continuous s :=
    (continuous_support hS hne).comp (show Continuous z by unfold z; fun_prop)
  have h0 : s 0 = support S (n t) := by simp [s, z]
  have hpos : 0 < s 0 := by
    rw [h0]
    exact hp.trans (sub_pos.mp ht.1)
  let g (l : ℕ) (u : ℝ) :=
    ∑ j ∈ Finset.range (d+1), (c l j).eval t * (s u - b₀ t) ^ j
  suffices g k 0 = 0 by simpa only [g, h0, Δ] using this
  apply initial_form_zero hk.1
  · intro l _
    unfold g
    fun_prop
  · intro l hl u
    apply Finset.sum_eq_zero
    intro j hj
    have hzero : c l j = 0 := by
      by_contra hh
      exact Nat.find_min hcoeff hl ⟨hl.le.trans hk.1, j, by simpa using hj, hh⟩
    simp [hzero]
  · filter_upwards [hs.continuousAt.eventually (lt_mem_nhds hpos)] with u hu
    have hu' : 0 < s u := hu
    have he := heval t (s u - b₀ t) u
    dsimp only at he
    rw [show 1 + t^2 - b*(1-t^2) + (s u - b₀ t) = s u by unfold b₀; ring] at he
    rw [← he hu'.ne']
    exact mul_eq_zero_of_right _ (hP.2 _ (normalize_mem_frontier_polar hS hne (y := z u) hu'))

end Fawzi.A
