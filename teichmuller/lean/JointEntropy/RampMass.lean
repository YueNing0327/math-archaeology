import JointEntropy.RampDefs
import JointEntropy.RampWidth

/-! The physical volumes are products of the clipped widths. Omitting
an axis is implemented by reindexing the other coordinates, never by
dividing out a width that may vanish. -/

open MeasureTheory
namespace JointEntropy.Grid.Ramp

variable {d m : ℕ}

theorem mass_eq (x : Cell d m) (t : ℝ) : volume.real (productBox x t) = mass x t := by
  rw [measureReal_def, productBox, volume_pi_pi, ENNReal.toReal_prod]
  rfl

theorem mass_insert (k : Fin (d+1)) (i : Fin m) (x : Cell d m) (t : ℝ) :
    mass (k.insertNth i x) t = width i t * mass x t := by
  rw [mass, Fin.prod_univ_succAbove _ k]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mass]

theorem omit_insert (k : Fin (d+1)) (i : Fin m) (x : Cell d m) (t : ℝ) :
    omitMass (k.insertNth i x) k t = mass x t := by
  rw [omitMass, Fin.univ_succAbove d k, Finset.erase_cons, Finset.prod_map,
    Fin.coe_succAboveEmb]
  simp only [Fin.insertNth_apply_succAbove, mass]

theorem axes_eq [NeZero m] (k : Fin (d+1)) (t : ℝ) (P : Cell (d+1) m → ℝ)
    (hP : ∀ (x : Cell d m) (a b : Fin m), P (k.insertNth a x) = P (k.insertNth b x))
    (i : Fin m) :
    axes k t P = ∑ x : Cell d m, mass x t * P (k.insertNth i x) := by
  let e : Cell d m × Fin m ≃ Cell (d+1) m :=
    (Equiv.prodComm _ _).trans (Fin.insertNthEquiv (fun _ => Fin m) k)
  rw [axes, ← e.sum_comp (fun x => omitMass x k t * P x),
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change 1/(m:ℝ) * (∑ j : Fin m, omitMass (k.insertNth j x) k t * P (k.insertNth j x)) = _
  simp only [omit_insert, fun j => hP x j i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne m)), one_mul]

variable {t : ℝ} {i : Fin m}

private theorem partial_deriv (x : Cell d m) (s : Finset (Fin d)) (h : t ∈ segment i) :
    HasDerivAt (fun u => ∏ j ∈ s, width (x j) u)
      (∑ j ∈ s, if x j = i then (∏ l ∈ s.erase j, width (x l) t) else 0) t := by
  simpa only [smul_eq_mul, mul_ite, mul_one, mul_zero] using
    (HasDerivAt.fun_finsetProd (u := s) (f := fun j => width (x j))
      (f' := fun j => if x j = i then 1 else 0) fun j _ => width_deriv h (x j))

theorem mass_deriv (x : Cell d m) (h : t ∈ segment i) :
    HasDerivAt (mass x) (∑ k, if x k = i then omitMass x k t else 0) t :=
  partial_deriv x Finset.univ h

theorem omitMass_deriv (x : Cell d m) (k : Fin d) (h : t ∈ segment i) :
    HasDerivAt (omitMass x k) (∑ j ∈ Finset.univ.erase k, if x j = i then
      (∏ l ∈ (Finset.univ.erase k).erase j, width (x l) t) else 0) t :=
  partial_deriv x (Finset.univ.erase k) h

end JointEntropy.Grid.Ramp

