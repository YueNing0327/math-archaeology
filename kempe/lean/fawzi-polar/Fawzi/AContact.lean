import Fawzi.ACircleRoute

open Filter Topology
namespace Fawzi.A

/-- A transverse initial form removes the possibility that restriction to the
plane annihilates the whole polynomial. Then divide out every circle factor. -/
theorem degree_of_contact {ι : Type} [Fintype ι] {a : ℕ} (ha : 0 < a)
    {S : Set (ι → ℝ)} (hS : IsCompact S) {e f : ι → ℝ} {c b : ℝ}
    (hc : 0 < c) (hb : b < 1) {g : ℝ → ℝ} {z : ι → ℝ}
    (hchart : ContactChart S (dotProduct e) (dotProduct f) c b g z)
    (hlocal : ∀ᶠ x in 𝓝 (0 : ℝ), x ^ 2 - g x ≤ |x| ^ (2 ^ (a * a + 1)) ∧
      (x ≠ 0 → 0 < x ^ 2 - g x)) :
    DegreeBound S (target a) := by
  have hD : 4 ≤ 2 ^ (a * a + 1) := by
    have hp : 1 ≤ a * a := Nat.mul_pos ha ha
    exact Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ a*a+1 by omega)
  have hgap := contactChart_support hS hc hchart hD hlocal
  intro P hP
  have h := ambient_circle_order hS ⟨z, hchart.mem⟩ e f hb
    (D := 2 ^ (a*a + 1)) (K := 2 / c^2 * (2*c)^(2 ^ (a*a + 1))) hgap hP
  rw [pow_succ] at h
  unfold target
  rw [sq]
  omega

end Fawzi.A
