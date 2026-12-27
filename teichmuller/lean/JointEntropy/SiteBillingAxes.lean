import JointEntropy.SiteJet
import JointEntropy.SiteLocalDefs

/-! A differentiable axis has the exact rate supplied by the right-hand
jet. Apply the existing jet inequality to both signs to reuse the
reindexing even where a clipped width is zero. -/

namespace JointEntropy.Grid.Site
open Ramp Set Filter
open scoped Topology

variable {d m : ℕ} {i : Fin m} {t : ℝ}

private theorem jet_bound {F : ℝ → ℝ} {v b : ℝ} (hj : Jet F t b)
    (hf : HasDerivAt F v t) : v ≤ b := by
  obtain ⟨G,w,hd,hw,he,hu⟩ := hj
  have hF := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
    (hf.hasDerivWithinAt (s := Ioi t))
  have hG := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
    (hd.mono Ioi_subset_Ici_self)
  refine le_trans (le_of_tendsto_of_tendsto hF hG ?_) hw
  filter_upwards [hu.filter_mono (nhdsWithin_mono t Ioi_subset_Ici_self),
    self_mem_nhdsWithin] with s hs ht
  rw [slope_def_field, slope_def_field, he]
  exact div_le_div_of_nonneg_right (sub_le_sub hs le_rfl) (sub_nonneg.mpr (mem_Ioi.mp ht).le)

private theorem axes_neg (k : Fin d) (t : ℝ) (P : Cell d m → ℝ) :
    axes k t (fun x => -P x) = -axes k t P := by
  simp only [axes, mul_neg, Finset.sum_neg_distrib]

private theorem other_neg (k l : Fin (d+1)) (i : Fin m) (t : ℝ)
    (P : Cell (d+1) m → ℝ) :
    otherAxes k l i t (fun x => -P x) = -otherAxes k l i t P := by
  unfold otherAxes
  split
  · exact neg_zero.symm
  exact axes_neg _ _ _

theorem axes_rate {P : Cell (d+1) m → ℝ → ℝ} {B : Cell (d+1) m → ℝ}
    (hi : t ∈ segment i) (k : Fin (d+1)) (hp : ∀ x, HasDerivAt (P x) (B x) t) :
    HasDerivAt (fun s => axes k s (fun x => P x s))
      (axes k t B + ∑ l, otherAxes k l i t (fun x => P x t)) t := by
  have hex : ∃ v, HasDerivAt (fun s => axes k s (fun x => P x s)) v t := by
    have hd := HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
      (omitMass_deriv x k hi).mul (hp x)
    exact ⟨_, hd.const_mul (1/(m:ℝ))⟩
  obtain ⟨v,hv⟩ := hex
  have hu := axes_jet hi k (fun x => jet_of_deriv (hp x))
  have hl := axes_jet (P := fun x s => -P x s) (B := fun x => -B x) hi k
    (fun x => jet_of_deriv (hp x).neg)
  simp only [axes_neg, other_neg, Finset.sum_neg_distrib, ← neg_add] at hl
  have he := le_antisymm (jet_bound hu hv) (neg_le_neg_iff.mp (jet_bound hl hv.neg))
  exact he ▸ hv

end JointEntropy.Grid.Site
