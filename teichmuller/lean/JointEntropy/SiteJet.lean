import JointEntropy.SiteDefs
import JointEntropy.SiteMoment
import JointEntropy.RampAxisRate

/-! Split the right rate by entering face. The direct moment on the
entering axis is counted in the new area coefficient; all other moment
prices keep their ambient labels. The area term is differentiable, so its
constant multiplier need not be nonnegative. -/
open Set Function
open scoped Classical
namespace JointEntropy.Grid.Site
open Ramp
variable {d m : ℕ} {i : Fin m} {t g : ℝ} {q : Pt (d+1)}

private theorem entering_area (E : Set (Cell (d+1) m)) (k : Fin (d+1)) (i : Fin m) (t : ℝ) :
    (∑ x, E.indicator (fun _ => (1:ℝ)) x *
      (if x k = i then omitMass x k t else 0)) = totalArea (piece E k i) t := by
  let e : Cell d m × Fin m ≃ Cell (d+1) m :=
    (Equiv.prodComm _ _).trans (Fin.insertNthEquiv (fun _ => Fin m) k)
  rw [← e.sum_comp (fun x => E.indicator (fun _ => (1:ℝ)) x *
    (if x k = i then omitMass x k t else 0)), Fintype.sum_prod_type, totalArea, weightSum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (∑ j : Fin m, E.indicator (fun _ => (1:ℝ)) (k.insertNth j x) *
    (if (k.insertNth j x : Cell (d+1) m) k = i then omitMass (k.insertNth j x) k t else 0)) = _
  simp only [Fin.insertNth_apply_same, omit_insert, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [indicator_apply, piece]

theorem totalArea_deriv (E : Set (Cell (d+1) m)) (h : t ∈ segment i) :
    HasDerivAt (totalArea E) (∑ k, totalArea (piece E k i) t) t := by
  have he : totalArea E =
      fun u => ∑ x, E.indicator (fun _ => (1:ℝ)) x * mass x u := by
    ext u
    unfold totalArea weightSum
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [indicator_apply]
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
    (mass_deriv x h).const_mul (E.indicator (fun _ => (1:ℝ)) x)
  simp only [Finset.mul_sum] at hd
  rw [Finset.sum_comm] at hd
  simp_rw [entering_area] at hd
  rw [he]
  exact hd

theorem area_diff [NeZero m] (E : Set (Cell (d+1) m)) (h : t ∈ segment i) :
    ∃ v, HasDerivWithinAt (totalArea E) v (Ici t) t :=
  ⟨_, (totalArea_deriv E h).hasDerivWithinAt⟩

private theorem axes_mul (k : Fin d) (t a : ℝ) (P : Cell d m → ℝ) :
    axes k t (fun x => a*P x) = a*axes k t P := by
  rw [axes, axes, mul_left_comm a]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem other_sum (E : Set (Cell (d+1) m)) (q : Pt (d+1)) (i : Fin m) (t : ℝ) :
    (∑ k, ∑ l, otherAxes k l i t (fun x => q k*B (line E k x) t)) =
      ∑ l, ∑ j : Fin d, q (l.succAbove j)*proj (piece E l i) j t := by
  rw [sum_otherAxes i t (fun k x => q k*B (line E k x) t)]
  have he (l : Fin (d+1)) (j : Fin d) (x : Cell d m) :
      line E (l.succAbove j) (l.insertNth i x) = line (piece E l i) j x := by
    ext a
    simp only [line, piece, mem_ofPred_eq, Fin.insertNth_update]
  simp only [he, axes_mul, proj]

private theorem direct_axis [NeZero m] (E : Set (Cell (d+1) m)) (q : Pt (d+1))
    (k : Fin (d+1)) (i : Fin m) (t : ℝ) :
    axes k t (fun x => q k*(if i ∈ line E k x then 2*t else 0)) =
      2*t*q k*totalArea (piece E k i) t := by
  rw [axes_eq _ _ _ (fun x a b => by simp only [line, Fin.update_insertNth]) i,
    totalArea, weightSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [line, mem_ofPred_eq, Fin.update_insertNth, indicator_apply, piece]
  split <;> ring

theorem value_jet [NeZero m] (hq : 0 ≤ q) (E : Set (Cell (d+1) m)) (h : t ∈ segment i) :
    Jet (value g q E) t (∑ k, faceValue g q k (piece E k i) t) := by
  have hd := jet_of_deriv ((totalArea_deriv E h).const_mul g)
  have hp := jet_sum Finset.univ fun k _ =>
    axes_jet h k (fun x => (B_jet (line E k x) h).const_mul (hq k))
  rw [Finset.sum_add_distrib, other_sum] at hp
  simp only [direct_axis, axes_mul] at hp
  have hv := hd.add hp
  simp only [faceValue, value, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    add_assoc]
  exact hv

theorem proj_diff [NeZero m] (E : Set (Cell (d+1) m)) (k : Fin (d+1)) (h : t ∈ segment i) :
    ∃ v, HasDerivWithinAt (proj E k) v (Ici t) t := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
    (omitMass_deriv x k h).mul (B_deriv (line E k x) h)
  exact ⟨_, (hd.const_mul (1/(m:ℝ))).hasDerivWithinAt⟩

end JointEntropy.Grid.Site
