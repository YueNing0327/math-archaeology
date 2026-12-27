import JointEntropy.SiteDefs

/-! Right-hand upper tangents for varying coefficients. The order condition
is imposed only against the frozen values of the differentiated factors.
The cross term has zero right derivative, even when the coefficients
themselves are only right-continuous. -/

namespace JointEntropy.Grid.Site
open Ramp Set Filter
open scoped Topology

private theorem cross_deriv {a b : ℝ → ℝ} {t v : ℝ}
    (ha : ContinuousWithinAt a (Ici t) t) (hb : HasDerivWithinAt b v (Ici t) t) :
    HasDerivWithinAt (fun s => (a s-a t)*(b s-b t)) 0 (Ici t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hb ⊢
  have h : Tendsto a (𝓝[Ici t \ {t}] t) (𝓝 (a t)) :=
    ha.mono sdiff_subset
  have ht := (h.sub (tendsto_const_nhds (x := a t))).mul hb
  rw [sub_self, zero_mul] at ht
  refine ht.congr' (.of_forall fun s => ?_)
  simp only [slope_def_field, sub_self, zero_mul, sub_zero, mul_div_assoc]

/-- Freeze the second factor to test the coefficient variation. Its
continuity is redundant given the right derivative, but is kept here
for callers that supply both continuity statements. -/
theorem vary {ι : Type} [Fintype ι] {t L : ℝ} {a b : ι → ℝ → ℝ}
    (ha : ∀ i, ContinuousWithinAt (a i) (Ici t) t)
    (_hb : ∀ i, ContinuousWithinAt (b i) (Ici t) t)
    (ha' : ∀ i, ∃ v, HasDerivWithinAt (b i) v (Ici t) t)
    (hj : Jet (fun s => ∑ i, a i t*b i s) t L)
    (h : ∀ᶠ s in 𝓝[≥] t, (∑ i, a i s*b i t) ≤ ∑ i, a i t*b i t) :
    Jet (fun s => ∑ i, a i s*b i s) t L := by
  let δ (i : ι) (s : ℝ) := (a i s-a i t)*(b i s-b i t)
  have hd (i : ι) : HasDerivWithinAt (δ i) 0 (Ici t) t := by
    obtain ⟨v,hv⟩ := ha' i
    exact cross_deriv (ha i) hv
  have hsum : HasDerivWithinAt (fun s => ∑ i, δ i s) 0 (Ici t) t := by
    simpa only [Finset.sum_const_zero] using
      (HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ => hd i))
  obtain ⟨G, v, hG, hv, he, hu⟩ := hj
  refine ⟨fun s => G s + ∑ i, δ i s, v+0, hG.fun_add hsum, by simpa using hv, ?_, ?_⟩
  · simp [δ,he]
  filter_upwards [hu,h] with s hs ht
  calc
    _ = (∑ i, a i t*b i s) + ∑ i, δ i s + ((∑ i, a i s*b i t) - ∑ i, a i t*b i t) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by unfold δ; ring)
    _ ≤ _ := (add_le_of_nonpos_right (sub_nonpos.mpr ht)).trans (add_le_add_left hs _)

end JointEntropy.Grid.Site
