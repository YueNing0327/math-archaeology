import JointEntropy.PairRectangle
import JointEntropy.HexFine
import JointEntropy.HexMargin

/-! Integrating a weighted comparison of marginal prices along the first
side of a rectangle. Both paths are continuous even for an empty base. -/
noncomputable section
open Set
namespace JointEntropy.Hex
open Pairing

variable {l d a b₁ s t v m K : ℝ} {f g₁ j : ℝ → ℝ}

private theorem weighted_flow_gain
    (hf : Profile chargePlan l f) (hg : Profile chargePlan 1 g₁) (hj : Profile chargePlan 1 j)
    (h0 : Valid l d) (ha : Step chargePlan a) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hs' : Valid (l+s) (d+a*s)) (ht' : Valid (l+t) (d+b₁*t))
    (hv : Valid (l+s+t) (d+a*s+b₁*t))
    (hmargin : ∀ u ∈ Ioo (0:ℝ) s, Valid (l+u) (d+a*u) → Valid (l+u+t) (d+a*u+b₁*t) →
      (m+v)*margin (l+u) (d+a*u) a (fun z => f z+u*g₁ z) g₁ ≤
        m*margin (l+u+t) (d+a*u+b₁*t) a (fun z => f z+u*g₁ z+t*j z) g₁ + K) :
    (m+v)*(flow l d a f g₁ s - bill l d f) ≤
      m*(bill (l+s+t) (d+a*s+b₁*t) (fun z => f z+s*g₁ z+t*j z) - flow l d b₁ f j t) +
      K*s := by
  let H := flow (l+t) (d+b₁*t) a (fun z => f z+t*j z) g₁
  let G := flow l d a f g₁
  let slope (x : ℝ) := K +
    m*margin (l+t+x) (d+b₁*t+a*x) a (fun z => f z+t*j z+x*g₁ z) g₁ -
    (m+v)*margin (l+x) (d+a*x) a (fun z => f z+x*g₁ z) g₁
  have hfc := hf.attach hj ht
  have hcv := flow_continuous (a := a) hfc hg ht' hs
  have hcg := flow_continuous (a := a) hf hg h0 hs
  have hc : ContinuousOn (fun u => K*u + m*H u - (m+v)*G u) (Icc 0 s) :=
    ((continuous_const.mul continuous_id').continuousOn.add
      (continuousOn_const.mul hcv)).sub (continuousOn_const.mul hcg)
  have hs'' : Valid (l+t+s) (d+b₁*t+a*s) := by
    rwa [add_right_comm l, add_right_comm d]
  have hmon : K*0 + m*H 0 - (m+v)*G 0 ≤ K*s + m*H s - (m+v)*G s := by
    refine Comp.right_mono (m := slope) hs hc ?_ ?_
    · intro u hu
      have hd : HasDerivAt (fun x : ℝ => K*x) K u := by
        simpa using (hasDerivAt_id' u).const_mul K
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
      show (fun z => f z+t*j z+u*g₁ z) = (fun z => f z+u*g₁ z+t*j z) from
        funext fun z => add_right_comm _ _ _, add_comm K]
    exact hmargin u hu h₁ h₂
  simp only [H, G, flow, mul_zero, zero_mul, add_zero] at hmon
  rw [add_right_comm l t s, add_right_comm d (b₁*t) (a*s),
    show (fun z => f z+t*j z+s*g₁ z) = (fun z => f z+s*g₁ z+t*j z) from
      funext fun z => add_right_comm _ _ _] at hmon
  unfold flow
  linarith only [hmon]

/-- During synchronous insertion the smaller fee lies on the line
between its endpoint values, bounded by the same original fee G plus
the permitted unfilled width. No such bound is needed on the upper row. -/
theorem block_ineq {p z b G D ξ r : ℝ}
    (hf : Profile chargePlan l f) (hg₁ : Profile chargePlan 1 g₁)
    (hj : Profile chargePlan 1 j) (h0 : Valid l d)
    (ha : Step chargePlan a) (hb₁ : Step chargePlan b₁) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hs' : Valid (l+s) (d+a*s)) (ht' : Valid (l+t) (d+b₁*t))
    (hv : Valid (l+s+t) D) (hle : D ≤ d+a*s+b₁*t) (hcap : l+s+t ≤ 1)
    (hFine : Fine l f) (hg' : g₁ = fun x => price (x+ξ))
    (hG : 0 ≤ G) (hd : d ≤ G + 0.157*b) (hd' : d+a*s ≤ G + 0.157*b)
    (hg : 0 ≤ g p z) (he : Energy p z b) (hb : b ∈ Ioc (0:ℝ) 1)
    (hv0 : 0 < v) (hm0 : 0 ≤ m) (hm : m ≤ r-v) (hmv : m ≤ 9*v) (hvl : v ≤ r/2)
    (hξ : ξ = -Real.log r + 2*Real.log 2*(v/r)) :
    (m+v)*(flow l d a f g₁ s - bill l d f - g p z*(G/b)*s) ≤
      m*(bill (l+s+t) D (fun z => f z+s*g₁ z+t*j z) - flow l d b₁ f j t) +
      allow p z b ξ r v*s := by
  have hu : Valid (l+s+t) (d+a*s+b₁*t) := by
    refine ⟨hv.1.trans hle, ?_⟩
    rw [mul_add]
    exact add_le_add hs'.2 (mul_le_mul_of_nonneg_right hb₁.2 ht)
  have han := bill_anti ((hf.attach hg₁ hs).attach hj ht) hv hu hle
  have hFineG : Fine 1 g₁ := by rw [hg']; exact price_fine ξ
  have hmain := weighted_flow_gain (m := m) (v := v)
    (K := allow p z b ξ r v + (m+v)*(g p z*(G/b))) hf hg₁ hj h0 ha hs ht hs' ht' hu (by
      intro u hu' h₁ h₂
      have hfee : d+a*u ≤ G + 0.157*b := by
        rcases le_total 0 a with hpos | hneg
        · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu'.2.le hpos)).trans hd'
        · exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hneg hu'.1.le)).trans hd
      have hprice := weighted_margin (hf.attach hg₁ hu'.1.le) hg₁ hj
        (add_pos_of_nonneg_of_pos hf.nonneg hu'.1) h₁ ha hb₁ ht h₂
        (by linarith only [hu'.2, hcap]) (hFine.attach hFineG hf hg₁ hu'.1.le)
        hg' hG hfee hg he hb hv0 hm0 hm hmv hvl hξ
      linarith only [hprice])
  linarith only [hmain, mul_le_mul_of_nonneg_left han hm0]

end JointEntropy.Hex
