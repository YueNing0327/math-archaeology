import JointEntropy.RampMass
import JointEntropy.RampJet

/-!
# A growing-grid axis and its transverse rates

The varying width has index l and the invoice axis has index k.
Restricting to the entering face deletes l, not k. The surviving axis
is the unique j with l.succAbove j = k. All products are reindexed as
products over erased finsets, without cancelling zero widths.
-/

noncomputable section
open Set
namespace JointEntropy.Grid.Ramp
variable {d m : ℕ} {i : Fin m} {t : ℝ}

def otherAxes (k l : Fin (d+1)) (i : Fin m) (t : ℝ) (P : Cell (d+1) m → ℝ) : ℝ :=
  if h : l = k then 0 else
    axes (Fin.exists_succAbove_eq (Ne.symm h)).choose t (fun x : Cell d m => P (l.insertNth i x))

@[simp] theorem otherAxes_self (k : Fin (d+1)) (i : Fin m) (t : ℝ)
    (P : Cell (d+1) m → ℝ) : otherAxes k k i t P = 0 := by simp [otherAxes]

theorem otherAxes_succAbove (l : Fin (d+1)) (j : Fin d) (i : Fin m) (t : ℝ)
    (P : Cell (d+1) m → ℝ) :
    otherAxes (l.succAbove j) l i t P = axes j t (fun x => P (l.insertNth i x)) := by
  rw [otherAxes, dite_eq_right (l.ne_succAbove j)]
  have hj := (Fin.exists_succAbove_eq (l.ne_succAbove j).symm).choose_spec
  rw [l.succAbove_right_injective hj]

theorem sum_otherAxes (i : Fin m) (t : ℝ) (P : Fin (d+1) → Cell (d+1) m → ℝ) :
    (∑ k, ∑ l, otherAxes k l i t (P k)) =
      ∑ l : Fin (d+1), ∑ j : Fin d, axes j t (fun x => P (l.succAbove j) (l.insertNth i x)) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fin.sum_univ_succAbove _ l, otherAxes_self, zero_add]
  exact Finset.sum_congr rfl fun j _ => otherAxes_succAbove _ _ _ _ _

private theorem erase_two (l : Fin (d+1)) (j : Fin d) (x : Cell d m) (a : Fin m) (t : ℝ) :
    (∏ q ∈ (Finset.univ.erase (l.succAbove j)).erase l, width ((l.insertNth a x : Cell (d+1) m) q) t) =
      omitMass x j t := by
  have hmap : (Finset.univ.erase (l.succAbove j)).erase l =
      (Finset.univ.erase j).map (Fin.succAboveEmb l) := by
    rw [Finset.erase_right_comm, Finset.map_erase, Fin.univ_succAbove d l,
      Finset.erase_cons, Fin.coe_succAboveEmb]
  rw [hmap, Finset.prod_map]
  simp only [Fin.coe_succAboveEmb, Fin.insertNth_apply_succAbove, omitMass]

private def entering (i : Fin m) (k l : Fin (d+1)) (t : ℝ) (x : Cell (d+1) m) : ℝ :=
  if x l = i then ∏ q ∈ (Finset.univ.erase k).erase l, width (x q) t else 0

private theorem entering_axis {k l : Fin (d+1)} (h : l ≠ k) (i : Fin m) (t : ℝ)
    (P : Cell (d+1) m → ℝ) :
    1/(m:ℝ) * (∑ x, entering i k l t x * P x) = otherAxes k l i t P := by
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h.symm
  let e : Cell d m × Fin m ≃ Cell (d+1) m :=
    (Equiv.prodComm _ _).trans (Fin.insertNthEquiv (fun _ => Fin m) l)
  rw [otherAxes_succAbove, axes, ← e.sum_comp (fun x => entering i (l.succAbove j) l t x * P x),
    Fintype.sum_prod_type]
  apply congrArg (1/(m:ℝ) * ·)
  refine Finset.sum_congr rfl fun x _ => ?_
  change (∑ a : Fin m, entering i (l.succAbove j) l t (l.insertNth a x) * P (l.insertNth a x)) = _
  simp only [entering, Fin.insertNth_apply_same, erase_two, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem transverse_rate (k : Fin (d+1)) (i : Fin m) (t : ℝ)
    (P : Cell (d+1) m → ℝ) :
    1/(m:ℝ) * (∑ x, (∑ l ∈ Finset.univ.erase k, entering i k l t x) * P x) =
      ∑ l, otherAxes k l i t P := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_erase (f := fun l => otherAxes k l i t P) _ (otherAxes_self k i t P)]
  exact Finset.sum_congr rfl fun l hl => entering_axis (Finset.mem_erase.mp hl).1 i t P

/-- Right rate of one axis. B is the direct rate of the price, and every
other growing coordinate supplies one lower-dimensional face. -/
theorem axes_jet {P : Cell (d+1) m → ℝ → ℝ} {B : Cell (d+1) m → ℝ}
    (h : t ∈ segment i) (k : Fin (d+1)) (hp : ∀ x, Jet (P x) t (B x)) :
    Jet (fun s => axes k s (fun x => P x s)) t
      (axes k t B + ∑ l, otherAxes k l i t (fun x => P x t)) := by
  let b (x : Cell (d+1) m) :=
    (∑ l ∈ Finset.univ.erase k, entering i k l t x) * P x t + omitMass x k t * B x
  have hj (x : Cell (d+1) m) :
      Jet (fun s => omitMass x k s * P x s) t (b x) :=
    (hp x).mul_left (omitMass_deriv x k h)
      (.of_forall fun s => Finset.prod_nonneg fun _ _ => width_nonneg _ _)
  have hsum := (jet_sum Finset.univ (fun x _ => hj x)).const_mul
    (by positivity : 0 ≤ 1/(m:ℝ))
  have he : 1/(m:ℝ) * (∑ x, b x) =
      axes k t B + ∑ l, otherAxes k l i t (fun x => P x t) := by
    unfold b
    rw [Finset.sum_add_distrib, mul_add, add_comm, transverse_rate k i t (fun x => P x t)]
    rfl
  rw [← he]
  exact hsum

/-- Equivalent compact indexing by j. In this orientation the *new*
axis k.succAbove j is removed, leaving the old k at j.predAbove k. -/
theorem axes_jet_pred {P : Cell (d+1) m → ℝ → ℝ} {B : Cell (d+1) m → ℝ}
    (h : t ∈ segment i) (k : Fin (d+1)) (hp : ∀ x, Jet (P x) t (B x)) :
    Jet (fun s => axes k s (fun x => P x s)) t
      (axes k t B + ∑ j : Fin d, axes (j.predAbove k) t
        (fun x => P ((k.succAbove j).insertNth i x) t)) := by
  have hsum := axes_jet h k hp
  rw [Fin.sum_univ_succAbove _ k, otherAxes_self, zero_add] at hsum
  have he (j : Fin d) : otherAxes k (k.succAbove j) i t (fun x => P x t) =
      axes (j.predAbove k) t (fun x => P ((k.succAbove j).insertNth i x) t) := by
    have h' := otherAxes_succAbove (k.succAbove j) (j.predAbove k) i t (fun x => P x t)
    rw [Fin.succAbove_succAbove_predAbove] at h'
    exact h'
  simp_rw [he] at hsum
  exact hsum

end JointEntropy.Grid.Ramp
