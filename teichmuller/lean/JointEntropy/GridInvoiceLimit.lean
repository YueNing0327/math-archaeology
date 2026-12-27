import JointEntropy.GridInvoiceMeas
import JointEntropy.GridPriceLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Pass from a sequence of measurable face tests to the original
normal invoice. Null exceptions in the full face pull back to null
exceptions on almost every coordinate fiber. -/
namespace JointEntropy.Grid
open Set MeasureTheory Function Filter
open scoped Topology

variable {d : ℕ} {r : ℝ}

/-- Split off coordinate k, use Fubini in the remaining variables, then
restore the unused coordinate. No pointwise assertion on a fixed fiber
is inferred from a null subset of the whole space. -/
theorem ae_update {P : Pt d → Prop} (h : ∀ᵐ x : Pt d, P x) (k : Fin d) :
    ∀ᵐ x : Pt d, ∀ᵐ t : ℝ, P (update x k t) := by
  cases d with
  | zero => exact k.elim0
  | succ d =>
    have he := volume_preserving_piFinSuccAbove (fun _ => ℝ) k
    have h₁ : ∀ᵐ z : ℝ × Pt d, P (k.insertNth z.1 z.2) :=
      (he.symm _).quasiMeasurePreserving.ae h
    have h₂ : ∀ᵐ y : Pt d, ∀ᵐ t : ℝ, P (k.insertNth t y) :=
      Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h₁)
    have h₃ : ∀ᵐ z : ℝ × Pt d, ∀ᵐ t : ℝ, P (k.insertNth t z.2) :=
      Measure.quasiMeasurePreserving_snd.ae h₂
    filter_upwards [he.quasiMeasurePreserving.ae h₃] with x hx
    filter_upwards [hx] with t ht
    change P (k.insertNth t (k.removeNth x)) at ht
    rwa [Fin.insertNth_removeNth] at ht

theorem invoice_limit (hr : 9 ≤ r) {A : ℕ → Set (Pt d)} {S : Set (Pt d)}
    (hm : ∀ n, MeasurableSet (A n)) (hs : ∀ n, A n ⊆ unit d)
    (hS : MeasurableSet S) (hsub : S ⊆ unit d)
    (hc : ∀ᵐ x : Pt d, ∀ᶠ n in atTop, x ∈ A n ↔ x ∈ S) (k : Fin d) :
    Tendsto (fun n => invoice (midB r) (A n) k) atTop (𝓝 (invoice (midB r) S k)) := by
  unfold invoice
  apply tendsto_integral_of_dominated_convergence (fun _ => (4:ℝ))
  · exact fun n => (price_measurable hr (hm n) (hs n) k).aestronglyMeasurable
  · exact integrableOn_const (by rw [unit_volume]; simp)
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact sectionPrice_bound hr (invoice_fiber_sub (hs n) k x)
  · filter_upwards [ae_restrict_of_ae (ae_update hc k)] with x hx
    exact sectionPrice_limit hr (fun n => invoice_fiber_measurable (hm n) k x)
      (fun n => invoice_fiber_sub (hs n) k x) (invoice_fiber_measurable hS k x)
      (invoice_fiber_sub hsub k x) hx

end JointEntropy.Grid
