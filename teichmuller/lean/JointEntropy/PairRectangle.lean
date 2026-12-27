import JointEntropy.PairMargin
import JointEntropy.PairFlow

/-! Mixed finite differences: charge the error on the first increment,
not on the size of its background. -/
noncomputable section
open Set
namespace JointEntropy.Pairing
variable {P : Plan} {l d a b s t : ℝ} {f g j : ℝ → ℝ}

theorem flow_gain (hf : Profile P l f) (hg : Profile P 1 g) (hj : Profile P 1 j)
    (h0 : Valid l d) (ha : Step P a) (hb : Step P b) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hs' : Valid (l+s) (d+a*s)) (ht' : Valid (l+t) (d+b*t))
    (hv : Valid (l+s+t) (d+a*s+b*t)) :
    flow l d a f g s + flow l d b f j t ≤
      bill (l+s+t) (d+a*s+b*t) (fun z => f z + s*g z + t*j z) + bill l d f + P.μ*s := by
  let H := flow (l+t) (d+b*t) a (fun z => f z+t*j z) g
  let G := flow l d a f g
  let m (x : ℝ) := P.μ + margin (l+t+x) (d+b*t+a*x) a (fun z => f z+t*j z+x*g z) g -
    margin (l+x) (d+a*x) a (fun z => f z+x*g z) g
  have hfc := hf.attach hj ht
  have hcv := flow_continuous (a := a) hfc hg ht' hs
  have hcg := flow_continuous (a := a) hf hg h0 hs
  have hc : ContinuousOn (fun u => P.μ*u + H u - G u) (Icc 0 s) := ((continuous_const.mul continuous_id').continuousOn.add hcv).sub hcg
  have hs'' : Valid (l+t+s) (d+b*t+a*s) := by
    rwa [add_right_comm l, add_right_comm d]
  have hm : P.μ*0 + H 0 - G 0 ≤ P.μ*s + H s - G s := by
    refine Comp.right_mono (m := m) hs hc ?_ ?_
    · intro u hu
      have hd : HasDerivAt (fun x : ℝ => P.μ*x) P.μ u := by
        simpa using (hasDerivAt_id' u).const_mul P.μ
      exact (hd.fun_add (flow_deriv (add_pos_of_nonneg_of_pos hfc.nonneg hu.1)
        (ht'.mix hs'' (Ioo_subset_Icc_self hu)) ha hfc hg hu.1.le)).fun_sub
        (flow_deriv (add_pos_of_nonneg_of_pos hf.nonneg hu.1)
          (h0.mix hs' (Ioo_subset_Icc_self hu)) ha hf hg hu.1.le) |>.hasDerivWithinAt
    intro u hu
    have h₁ := h0.mix hs' (Ioo_subset_Icc_self hu)
    have h₂ := ht'.mix hs'' (Ioo_subset_Icc_self hu)
    rw [add_right_comm l, add_right_comm d] at h₂
    apply sub_nonneg.mpr
    rw [add_right_comm l, add_right_comm d,
      show (fun z => f z+t*j z+u*g z) = (fun z => f z+u*g z+t*j z) from
        funext fun z => add_right_comm _ _ _]
    rw [add_comm P.μ]
    exact margin_le (hf.attach hg hu.1.le) hg hj
      (add_pos_of_nonneg_of_pos hf.nonneg hu.1) h₁ ha hb ht h₂
  simp only [H, G, flow, mul_zero, zero_mul, add_zero] at hm
  rw [add_right_comm l t s, add_right_comm d (b*t) (a*s),
    show (fun z => f z+t*j z+s*g z) = (fun z => f z+s*g z+t*j z) from
      funext fun z => add_right_comm _ _ _] at hm
  unfold flow
  linarith only [hm]

theorem block_ineq {D : ℝ} (hf : Profile P l f) (hg : Profile P 1 g) (hj : Profile P 1 j)
    (h0 : Valid l d) (ha : Step P a) (hb : Step P b) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hs' : Valid (l+s) (d+a*s)) (ht' : Valid (l+t) (d+b*t))
    (hv : Valid (l+s+t) D) (hle : D ≤ d+a*s+b*t) :
    flow l d a f g s + flow l d b f j t ≤
      bill (l+s+t) D (fun z => f z + s*g z + t*j z) + bill l d f + P.μ*s := by
  have hu : Valid (l+s+t) (d+a*s+b*t) := by
    refine ⟨hv.1.trans hle, ?_⟩
    rw [mul_add]
    exact add_le_add hs'.2 (mul_le_mul_of_nonneg_right hb.2 ht)
  exact (flow_gain hf hg hj h0 ha hb hs ht hs' ht' hu).trans
    (add_le_add_left (add_le_add_left (bill_anti ((hf.attach hg hs).attach hj ht) hv hu hle) _) _)

end JointEntropy.Pairing



