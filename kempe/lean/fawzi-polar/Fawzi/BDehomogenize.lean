import Mathlib.Algebra.CharZero.Infinite
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Basic.Complex.Basic

/-! B: passing from a signed projective relation to its affine chart.
The only possible degree loss is a factor of the homogenizing variable. -/

noncomputable section
open MvPolynomial
namespace Fawzi.B

variable {ι : Type*}

/-- The affine equation is F(1,-c). -/
def signedChart : MvPolynomial (Option ι) ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
  aeval fun j => j.elim 1 (fun i => -X i)

theorem eval_signedChart (F : MvPolynomial (Option ι) ℂ) (y : ι → ℂ) :
    eval y (signedChart F) = eval (fun j : Option ι => j.elim 1 (fun i => -y i)) F := by
  have h : (aeval (R := ℂ) y).comp signedChart =
      aeval fun j : Option ι => j.elim 1 (fun i => -y i) := by
    ext j
    cases j <;> simp [signedChart]
  simpa only [AlgHom.comp_apply, aeval_eq_eval] using DFunLike.congr_fun h F

/-- Multiplication by X₀ before polynomial extensionality handles z₀ = 0. -/
theorem signedChart_injective_homogeneous {F G : MvPolynomial (Option ι) ℂ} {d : ℕ}
    (hf : F.IsHomogeneous d) (hg : G.IsHomogeneous d) (h : signedChart F = signedChart G) :
    F = G := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℂ) none)
  apply MvPolynomial.funext
  intro z
  rw [map_mul, map_mul, eval_X]
  by_cases hz : z none = 0
  · rw [hz, zero_mul, zero_mul]
  let y := fun i => -z (some i) / z none
  let w := fun j : Option ι => j.elim 1 (fun i => -y i)
  have hw : z none • w = z := by
    funext j
    cases j with
    | none => simp [w]
    | some i =>
      simp only [w, y, Pi.smul_apply, smul_eq_mul, Option.elim_some, neg_div, neg_neg]
      exact mul_div_cancel₀ _ hz
  have he : eval w F = eval w G := by
    rw [← eval_signedChart F y, ← eval_signedChart G y, h]
  have hf' := hf.eval_smul (z none) w
  have hg' := hg.eval_smul (z none) w
  rw [hw, he] at hf'
  rw [hw] at hg'
  rw [hf', hg']

theorem signedChart_totalDegree_le (F : MvPolynomial (Option ι) ℂ) :
    (signedChart F).totalDegree ≤ F.totalDegree := by
  let g : Option ι → MvPolynomial ι ℂ := fun j => j.elim 1 (fun i => -X i)
  have hg (i : Option ι) : (g i).totalDegree ≤ 1 := by
    cases i <;> simp [g]
  change (eval₂ C g F).totalDegree ≤ _
  rw [eval₂_eq]
  refine totalDegree_finsetSum_le fun m hm => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum ?_).trans (le_totalDegree hm))
  intro i _
  exact (totalDegree_pow _ _).trans (by simpa only [mul_one] using Nat.mul_le_mul_left (m i) (hg i))

/-- A homogeneous lift in the actual total degree, for complex coefficients. -/
theorem exists_signedChart_lift (P : MvPolynomial ι ℂ) :
    ∃ G : MvPolynomial (Option ι) ℂ, G.IsHomogeneous P.totalDegree ∧ signedChart G = P := by
  let f : ι → MvPolynomial (Option ι) ℂ := fun i => -X (some i)
  let ψ := aeval (R := ℂ) f
  have hf : ∀ i, (f i).IsHomogeneous 1 := fun i => (isHomogeneous_X _ _).neg
  have hs : signedChart.comp ψ = AlgHom.id ℂ (MvPolynomial ι ℂ) := by
    ext i
    simp [signedChart, ψ, f]
  have hr (p : MvPolynomial ι ℂ) : signedChart (ψ p) = p := DFunLike.congr_fun hs p
  refine ⟨∑ j ∈ Finset.range (P.totalDegree+1),
    X none ^ (P.totalDegree-j) * ψ (homogeneousComponent j P), ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ ?_
    intro j hj
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hh := (homogeneousComponent_isHomogeneous j P).aeval f hf
    rw [one_mul] at hh
    have h := (isHomogeneous_X_pow (none : Option ι) (P.totalDegree-j)).mul hh
    rw [Nat.sub_add_cancel hj'] at h
    exact h
  · have hX : signedChart (X (none : Option ι)) = 1 := by simp [signedChart]
    simp only [map_sum, map_mul, map_pow, hX, one_pow, one_mul, hr]
    exact sum_homogeneousComponent P


theorem signedChart_totalDegree {F : MvPolynomial (Option ι) ℂ}
    (hf : F.IsHomogeneous F.totalDegree) (hx : ¬ X none ∣ F) :
    (signedChart F).totalDegree = F.totalDegree := by
  apply le_antisymm (signedChart_totalDegree_le F)
  by_contra! h
  obtain ⟨G, hg, he⟩ := exists_signedChart_lift (signedChart F)
  let k := F.totalDegree - (signedChart F).totalDegree
  have hk : 0 < k := Nat.sub_pos_of_lt h
  have hh := (isHomogeneous_X_pow (none : Option ι) k).mul hg
  rw [show k + (signedChart F).totalDegree = F.totalDegree from Nat.sub_add_cancel h.le] at hh
  have hX : signedChart (X (none : Option ι)) = 1 := by simp [signedChart]
  have hEq : F = X none ^ k * G :=
    signedChart_injective_homogeneous hf hh (by rw [map_mul, map_pow, hX, one_pow, one_mul, he])
  apply hx
  rw [hEq]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ hk.ne') _

theorem signedChart_irreducible {F : MvPolynomial (Option ι) ℂ}
    (hi : Irreducible F) (hf : F.IsHomogeneous F.totalDegree) (hx : ¬ X none ∣ F) :
    Irreducible (signedChart F) := by
  have hd := signedChart_totalDegree hf hx
  have hp : F.totalDegree ≠ 0 := by
    intro h
    have he := totalDegree_eq_zero_iff_eq_C.mp h
    have hc : F.coeff 0 ≠ 0 := by
      intro hz
      exact hi.ne_zero (he.trans (by rw [hz, map_zero]))
    apply hi.not_isUnit
    rw [he]
    exact (isUnit_iff_ne_zero.mpr hc).map C
  have hn : signedChart F ≠ 0 := by
    intro hz
    exact hp (hd.symm.trans (by rw [hz, totalDegree_zero]))
  constructor
  · intro hu
    have hd' := totalDegree_le_of_dvd_of_isDomain (isUnit_iff_dvd_one.mp hu) one_ne_zero
    rw [hd, totalDegree_one] at hd'
    exact hp (Nat.eq_zero_of_le_zero hd')
  intro P Q h
  obtain ⟨U, hu, he⟩ := exists_signedChart_lift P
  obtain ⟨V, hv, he'⟩ := exists_signedChart_lift Q
  rw [h] at hn hd
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hd
  have hg := hu.mul hv
  rw [hd] at hg
  have hmul : F = U * V :=
    signedChart_injective_homogeneous hf hg (by rw [map_mul, he, he', h])
  rcases hi.isUnit_or_isUnit hmul with hU | hV
  · exact Or.inl (he ▸ hU.map signedChart)
  · exact Or.inr (he' ▸ hV.map signedChart)

end Fawzi.B
