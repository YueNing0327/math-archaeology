import JointEntropy.PairRectangle
import JointEntropy.SeptFine
import JointEntropy.SeptMargin

/-! Integrating a weighted comparison of marginal prices along the first
side of a rectangle. Both paths are continuous even for an empty base. -/
noncomputable section
open Set
namespace JointEntropy.Sept
open Pairing

variable {l d a b s t ξ r v m : ℝ} {f g j : ℝ → ℝ}

private theorem weighted_flow_gain
    (hf : Profile chargePlan l f) (hg : Profile chargePlan 1 g) (hj : Profile chargePlan 1 j)
    (h0 : Valid l d) (ha : Step chargePlan a) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hs' : Valid (l+s) (d+a*s)) (ht' : Valid (l+t) (d+b*t))
    (hv : Valid (l+s+t) (d+a*s+b*t))
    (hmargin : ∀ u ∈ Ioo (0:ℝ) s, Valid (l+u) (d+a*u) → Valid (l+u+t) (d+a*u+b*t) →
      (m+v)*margin (l+u) (d+a*u) a (fun z => f z+u*g z) g ≤
        m*margin (l+u+t) (d+a*u+b*t) a (fun z => f z+u*g z+t*j z) g + fee ξ r v) :
    (m+v)*(flow l d a f g s - bill l d f) ≤
      m*(bill (l+s+t) (d+a*s+b*t) (fun z => f z+s*g z+t*j z) - flow l d b f j t) +
      fee ξ r v*s := by
  let H := flow (l+t) (d+b*t) a (fun z => f z+t*j z) g
  let G := flow l d a f g
  let slope (x : ℝ) := fee ξ r v +
    m*margin (l+t+x) (d+b*t+a*x) a (fun z => f z+t*j z+x*g z) g -
    (m+v)*margin (l+x) (d+a*x) a (fun z => f z+x*g z) g
  have hfc := hf.attach hj ht
  have hcv := flow_continuous (a := a) hfc hg ht' hs
  have hcg := flow_continuous (a := a) hf hg h0 hs
  have hc : ContinuousOn (fun u => fee ξ r v*u + m*H u - (m+v)*G u) (Icc 0 s) :=
    ((continuous_const.mul continuous_id').continuousOn.add
      (continuousOn_const.mul hcv)).sub (continuousOn_const.mul hcg)
  have hs'' : Valid (l+t+s) (d+b*t+a*s) := by
    rwa [add_right_comm l, add_right_comm d]
  have hmon : fee ξ r v*0 + m*H 0 - (m+v)*G 0 ≤ fee ξ r v*s + m*H s - (m+v)*G s := by
    refine Comp.right_mono (m := slope) hs hc ?_ ?_
    · intro u hu
      have hd : HasDerivAt (fun x : ℝ => fee ξ r v*x) (fee ξ r v) u := by
        simpa using (hasDerivAt_id' u).const_mul (fee ξ r v)
      exact (hd.fun_add ((flow_deriv (add_pos_of_nonneg_of_pos hfc.nonneg hu.1)
        (ht'.mix hs'' (Ioo_subset_Icc_self hu)) ha hfc hg hu.1.le).const_mul m)).fun_sub
        ((flow_deriv (add_pos_of_nonneg_of_pos hf.nonneg hu.1)
          (h0.mix hs' (Ioo_subset_Icc_self hu)) ha hf hg hu.1.le).const_mul (m+v))
        |>.hasDerivWithinAt
    intro u hu
    have h₁ := h0.mix hs' (Ioo_subset_Icc_self hu)
    have h₂ := ht'.mix hs'' (Ioo_subset_Icc_self hu)
    rw [add_right_comm l, add_right_comm d] at h₂
    apply sub_nonneg.mpr
    rw [add_right_comm l, add_right_comm d,
      show (fun z => f z+t*j z+u*g z) = (fun z => f z+u*g z+t*j z) from
        funext fun z => add_right_comm _ _ _, add_comm (fee ξ r v)]
    exact hmargin u hu h₁ h₂
  simp only [H, G, flow, mul_zero, zero_mul, add_zero] at hmon
  rw [add_right_comm l t s, add_right_comm d (b*t) (a*s),
    show (fun z => f z+t*j z+s*g z) = (fun z => f z+s*g z+t*j z) from
      funext fun z => add_right_comm _ _ _] at hmon
  unfold flow
  linarith only [hmon]

/-- Pay only for the length of the first increment. Submodularity may
lower the final penalty D; this increases the final bill. -/
theorem block_ineq {q D : ℝ}
    (hq : admissible q) (hf : Profile chargePlan l f) (hg : Profile chargePlan 1 g)
    (hj : Profile chargePlan 1 j) (h0 : Valid l d)
    (ha : Step chargePlan a) (hb : Step chargePlan b) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hs' : Valid (l+s) (d+a*s)) (ht' : Valid (l+t) (d+b*t))
    (hv : Valid (l+s+t) D) (hle : D ≤ d+a*s+b*t) (hcap : l+s+t ≤ 1)
    (hFine : Fine l f) (hg' : g = (fun x => Low.price (tariff hq) (x+ξ)))
    (hv0 : 0 ≤ v) (hm0 : 0 ≤ m) (hm : m ≤ r-v) (hmv : m ≤ A₀*v) (hvl : v ≤ r/2) :
    (m+v)*(flow l d a f g s - bill l d f) ≤
      m*(bill (l+s+t) D (fun z => f z+s*g z+t*j z) - flow l d b f j t) +
      fee ξ r v*s := by
  have hu : Valid (l+s+t) (d+a*s+b*t) := by
    refine ⟨hv.1.trans hle, ?_⟩
    rw [mul_add]
    exact add_le_add hs'.2 (mul_le_mul_of_nonneg_right hb.2 ht)
  have han := bill_anti ((hf.attach hg hs).attach hj ht) hv hu hle
  refine (weighted_flow_gain (ξ := ξ) (r := r) hf hg hj h0 ha hs ht hs' ht' hu ?_).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub han le_rfl) hm0) _)
  intro u hu' h₁ h₂
  have hFineG : Fine 1 g := by rw [hg']; exact price_fine hq ξ
  exact weighted_margin hq (hf.attach hg hu'.1.le) hg hj
    (add_pos_of_nonneg_of_pos hf.nonneg hu'.1) h₁ ha hb ht h₂
    (by linarith only [hu'.2, hcap]) (hFine.attach hFineG hf hg hu'.1.le)
    hg' hv0 hm0 hm hmv hvl

end JointEntropy.Sept
