import JointEntropy.TenCompFlow
import JointEntropy.TenCompContinuity
import JointEntropy.TenCompMargin
import JointEntropy.TenCompModel

/-! Increasing differences for two entire blocks. Use an affine
continuation from three corner fees to avoid switching prefixes. -/
noncomputable section
open Set
namespace JointEntropy.Ten.Comp

variable {l d a b s t : ℝ} {f g j : ℝ → ℝ}

theorem margin_le (hf : Profile l f) (hg : Profile 1 g) (hj : Profile 1 j)
    (hl : 0 < l) (h0 : Valid l d) (ha : Step a) (hb : Step b)
    (ht : 0 ≤ t) (hv : Valid (l+t) (d+b*t)) :
    margin l d a f g ≤ margin (l+t) (d+b*t) a (fun z => f z+t*j z) g := by
  obtain ⟨hm,h⟩ := margin_gain hf hg hj hl h0 ha hb ht hv
  exact sub_nonneg.mp ((sub_nonneg.mpr (model_mono hl h0 ha hb ht hv hm)).trans h)

theorem flow_gain (hf : Profile l f) (hg : Profile 1 g) (hj : Profile 1 j)
    (h0 : Valid l d) (ha : Step a) (hb : Step b) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hs' : Valid (l+s) (d+a*s)) (ht' : Valid (l+t) (d+b*t))
    (hv : Valid (l+s+t) (d+a*s+b*t)) :
    flow l d a f g s + flow l d b f j t ≤
      bill (l+s+t) (d+a*s+b*t) (fun z => f z + s*g z + t*j z) + bill l d f := by
  let H := flow (l+t) (d+b*t) a (fun z => f z+t*j z) g
  let G := flow l d a f g
  let m (x : ℝ) := margin (l+t+x) (d+b*t+a*x) a (fun z => f z+t*j z+x*g z) g -
    margin (l+x) (d+a*x) a (fun z => f z+x*g z) g
  have hfc := hf.attach hj ht
  have hcv := flow_continuous (a := a) hfc hg ht' hs
  have hcg := flow_continuous (a := a) hf hg h0 hs
  have hc : ContinuousOn (fun u => H u - G u) (Icc 0 s) := hcv.sub hcg
  have hs'' : Valid (l+t+s) (d+b*t+a*s) := by
    rwa [add_right_comm l, add_right_comm d]
  have hm : H 0 - G 0 ≤ H s - G s := by
    refine JointEntropy.Comp.right_mono (m := m) hs hc ?_ ?_
    · intro u hu
      exact (flow_deriv (add_pos_of_nonneg_of_pos hfc.nonneg hu.1)
        (ht'.mix hs'' (Ioo_subset_Icc_self hu)) ha hfc hg hu.1.le).fun_sub
        (flow_deriv (add_pos_of_nonneg_of_pos hf.nonneg hu.1)
          (h0.mix hs' (Ioo_subset_Icc_self hu)) ha hf hg hu.1.le)
    intro u hu
    have h₁ := h0.mix hs' (Ioo_subset_Icc_self hu)
    have h₂ := ht'.mix hs'' (Ioo_subset_Icc_self hu)
    rw [add_right_comm l, add_right_comm d] at h₂
    apply sub_nonneg.mpr
    rw [add_right_comm l, add_right_comm d,
      show (fun z => f z+t*j z+u*g z) = (fun z => f z+u*g z+t*j z) from
        funext fun z => add_right_comm _ _ _]
    exact margin_le (hf.attach hg hu.1.le) hg hj
      (add_pos_of_nonneg_of_pos hf.nonneg hu.1) h₁ ha hb ht h₂
  simp only [H, G, flow, mul_zero, zero_mul, add_zero] at hm
  rw [add_right_comm l t s, add_right_comm d (b*t) (a*s),
    show (fun z => f z+t*j z+s*g z) = (fun z => f z+s*g z+t*j z) from
      funext fun z => add_right_comm _ _ _] at hm
  unfold flow
  linarith only [hm]

theorem block_ineq {D : ℝ} (hf : Profile l f) (hg : Profile 1 g) (hj : Profile 1 j)
    (h0 : Valid l d) (ha : Step a) (hb : Step b) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hs' : Valid (l+s) (d+a*s)) (ht' : Valid (l+t) (d+b*t))
    (hv : Valid (l+s+t) D) (hle : D ≤ d+a*s+b*t) :
    flow l d a f g s + flow l d b f j t ≤
      bill (l+s+t) D (fun z => f z + s*g z + t*j z) + bill l d f := by
  have hu : Valid (l+s+t) (d+a*s+b*t) := by
    refine ⟨hv.1.trans hle, ?_⟩
    rw [mul_add]
    exact add_le_add hs'.2 (mul_le_mul_of_nonneg_right hb.2 ht)
  exact (flow_gain hf hg hj h0 ha hb hs ht hs' ht' hu).trans
    (add_le_add_left (bill_anti ((hf.attach hg hs).attach hj ht) hv hu hle) _)

end JointEntropy.Ten.Comp
