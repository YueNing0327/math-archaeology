import Fawzi.ACircle
import Fawzi.ATransverse
import Fawzi.ASupport
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Equiv

/-! Second proof of the ambient contact bound, with explicit division by the
circle equation. The transverse initial form is taken *before* the circle step. -/

open MvPolynomial Filter Topology
noncomputable section
namespace Fawzi.A

variable {ι : Type} [Fintype ι]

def linearSection (e f w : ι → ℝ) (i : ι) : MvPolynomial (Option (Fin 2)) ℝ :=
  X (some 0) * C (e i) + X (some 1) * C (f i) + X none * C (w i)

theorem section_degree (P : MvPolynomial ι ℝ) (e f w : ι → ℝ) :
    (aeval (linearSection e f w) P).totalDegree ≤ P.totalDegree := by
  have hlin (i : ι) : (linearSection e f w i).totalDegree ≤ 1 := by
    unfold linearSection
    apply (totalDegree_add _ _).trans
    refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_
    all_goals exact (totalDegree_mul _ _).trans (by simp)
  conv_lhs => rw [← support_sum_monomial_coeff P, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), algebraMap_eq]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  have h := le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (by simp)] at h
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) h
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (hlin i)).trans_eq (mul_one _))

omit [Fintype ι] in
theorem section_eval (P : MvPolynomial ι ℝ) (e f w : ι → ℝ) (p : Fin 2 → ℝ) (u : ℝ) :
    Polynomial.eval u (Polynomial.map (eval p)
      (optionEquivLeft ℝ (Fin 2) (aeval (linearSection e f w) P))) =
      eval (fun i => p 0 * e i + p 1 * f i + u * w i) P := by
  rw [← optionEquivLeft_elim_eval, ← aeval_eq_eval, comp_aeval_apply]
  simp [linearSection, aeval_eq_eval]


theorem ambient_circle_order {S : Set (ι → ℝ)}
    (hS : IsCompact S) (hne : S.Nonempty)
    (e f : ι → ℝ) {b K : ℝ} (hb : b < 1) {D : ℕ}
    (hgap : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      let δ := support S (fun i => 2*t*e i + (1-t^2)*f i) - circleDen b t
      0 < δ ∧ δ ≤ K * |t| ^ D)
    {P : MvPolynomial ι ℝ} (hP : BoundaryEquation S P) :
    D ≤ 2 * P.totalDegree := by
  have hpt : ∃ w, eval w P ≠ 0 := by
    by_contra! hz
    exact hP.1 (MvPolynomial.funext (by intro w; rw [hz, map_zero]))
  obtain ⟨w, hw⟩ := hpt
  let R := optionEquivLeft ℝ (Fin 2) (aeval (linearSection e f w) P)
  have hR : R ≠ 0 := by
    intro hr
    have he := section_eval P e f w 0 1
    change Polynomial.eval 1 (Polynomial.map (eval 0) R) = _ at he
    simp only [hr, Polynomial.map_zero, Polynomial.eval_zero,
      Pi.zero_apply, zero_mul, zero_add, one_mul] at he
    exact hw he.symm
  let k := R.natTrailingDegree
  have hk : R.coeff k ≠ 0 := Polynomial.trailingCoeff_ne_zero.mpr hR
  have hd : (R.coeff k).totalDegree ≤ P.totalDegree :=
    (totalDegree_coeff_optionEquivLeft_le ℝ (Fin 2) _ k).trans (section_degree P e f w)
  let n (t : ℝ) := fun i => 2*t*e i + (1-t^2)*f i
  refine le_trans (degree_via_circle hb (h := fun t => support S (n t)) (K := K)
    hgap hk ?_) (Nat.mul_le_mul_left 2 hd)
  filter_upwards [hgap, (circleDen_eventually_pos hb).filter_mono nhdsWithin_le_nhds]
    with t ht hb₀
  let z (u : ℝ) := fun i => n t i + u * w i
  let s (u : ℝ) := support S (z u)
  have hs : Continuous s :=
    (continuous_support hS hne).comp (show Continuous z by unfold z; fun_prop)
  have hs0 : s 0 = support S (n t) := by simp [s, z]
  have hp : 0 < s 0 := hs0.symm ▸ hb₀.trans (sub_pos.mp ht.1)
  let g (j : ℕ) (u : ℝ) := eval (polarArc t (s u)) (R.coeff j) * (s u)⁻¹ ^ j
  have hz : g k 0 = 0 := by
    apply initial_form_zero R.natTrailingDegree_le_natDegree
    · intro j _
      have ha : ContinuousAt (fun u => polarArc t (s u)) 0 := by
        apply continuousAt_pi.mpr
        intro i
        fin_cases i <;> simp [polarArc] <;> exact continuousAt_const.div hs.continuousAt hp.ne'
      exact ((continuous_eval _).continuousAt.comp ha).mul
        ((hs.continuousAt.inv₀ hp.ne').pow j)
    · intro j hj u
      have hc : R.coeff j = 0 := Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj
      simp [g, hc]
    · filter_upwards [hs.continuousAt.eventually (lt_mem_nhds hp)] with u hu
      have hh : 0 < s u := hu
      let y := polarArc t (s u)
      have he := section_eval P e f w y (u / s u)
      change Polynomial.eval _ (Polynomial.map _ R) = _ at he
      rw [Polynomial.eval_eq_sum_range'
        (Polynomial.natDegree_map_le.trans_lt (Nat.lt_succ_self R.natDegree))] at he
      have hv : (fun i => y 0 * e i + y 1 * f i + (u / s u) * w i) =
          (fun i => z u i / s u) := by
        funext i
        simp [y, polarArc, z, n]
        ring
      rw [hv, hP.2 _ (normalize_mem_frontier_polar hS hne hh)] at he
      rw [← he]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.coeff_map, div_eq_mul_inv, mul_pow]
      dsimp [g, y]
      ring
  have hz' := (mul_eq_zero.mp hz).resolve_right (pow_ne_zero k (inv_ne_zero hp.ne'))
  simpa only [hs0] using hz'

end Fawzi.A
