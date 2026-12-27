import JointEntropy.PentShortRows

noncomputable section
open Set MeasureTheory Real
open scoped Classical
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} [NeZero m] {p x T a c : ℝ} {I J : Rows m} {opp : Bool}

variable {r L b t : ℝ}
open Filter Topology
variable {v e s u D : ℝ}

def remainder (p t v D e : ℝ) := (1-t)*(1.001*ω p v) + (3-D)*(t+e) -
  (t-v)*log (t+e) - (v+e)*log (1+e)

theorem margin_eq (hp₀ : 0 < L) (ht : 0 < t+e) (he : 0 ≤ e) :
    deficit p t e v - Qbase L (t+e) = remainder p t v (2-log L+lift 1 L) e - L := by
  rw [deficit,Qbase,remainder,log_div (by positivity) ht.ne',log_div ht.ne' hp₀.ne'];ring

def slopeR (t v D e : ℝ) := 3-D-(t-v)/(t+e) - (v+e)/(1+e) - log (1+e)

theorem tail_deriv (ht : 0 < t) (he : 0 ≤ e) :
    HasDerivAt (remainder p t v D) (slopeR t v D e) e := by
  have ht₀ := (hasDerivAt_id' e).const_add t
  have hv₀ := (hasDerivAt_id' e).const_add v
  have he₀ := (hasDerivAt_id' e).const_add 1
  unfold remainder slopeR
  convert (((ht₀.const_mul (3-D)).const_add ((1-t)*(1.001*ω p v))).sub
    ((ht₀.log (by positivity)).const_mul (t-v))).sub (hv₀.mul (he₀.log (by positivity))) using 1
  ring

theorem slope_lt (ht : 0 < t) (hv : v ∈ Icc (0:ℝ) t) (he : 0 < e) (D : ℝ) :
    slopeR t v D e < 3-D-min (v+e) 1 := by
  have hh := Real.log_lt_sub_one_of_pos (show 0 < 1/(1+e) by positivity)
    (ne_of_lt ((div_lt_one (by positivity)).mpr (by linarith)))
  rw [one_div,log_inv] at hh
  have hh₁ : e/(1+e) < log (1+e) := by
    rw [show e/(1+e) = 1-(1+e)⁻¹ by field_simp;ring];linarith
  have ha : min (v+e) 1 ≤ (v+e)/(1+e)+e/(1+e) := by
    rw [← add_div,le_div_iff₀ (by positivity)]
    linarith only [min_le_left (v+e) 1,mul_le_mul_of_nonneg_right (min_le_right (v+e) 1) he.le]
  unfold slopeR
  linarith only [hh₁,ha,div_nonneg (sub_nonneg.mpr hv.2) (by positivity : 0 ≤ t+e)]

theorem left_max {f : ℝ → ℝ} (hd : HasDerivAt f D u) (hl : a < u)
    (hm : ∀ w ∈ Icc a u, f w ≤ f u) : 0 ≤ D := by
  refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1 ?_
  filter_upwards [Ioo_mem_nhdsLT hl] with w hw
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm w ⟨hw.1.le,hw.2.le⟩)) (sub_nonpos.mpr hw.2.le)

/-- Maximize jointly in tail length and the receiving price parameter.
At a positive tail both one-sided first order inequalities must hold. -/
theorem reduce_tail {C dC : ℝ → ℝ} (ht : 0 < t) (hv : v ∈ Icc (0:ℝ) t) (he : 0 ≤ e)
    (hu : u ∈ Icc T L) (hd : ∀ w ∈ Icc T L, HasDerivAt C (dC w) w)
    (hcut : ∀ w ∈ Icc T L, ∀ a : ℝ, 0 < a →
      (w = T ∨ 1+a*dC w ≤ 0) → 3-D-min a 1 ≤ C w)
    (hz : ∀ w ∈ Icc T L, remainder p t v D 0 ≤ b+w+v*C w) :
    remainder p t v D e ≤ b+u+(v+e)*C u := by
  let F (q : ℝ × ℝ) := remainder p t v D q.1 - (b+q.2+(v+q.1)*C q.2)
  let K := Icc (0:ℝ) e ×ˢ Icc T L
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hn : (e,u) ∈ K := ⟨⟨he,le_rfl⟩,hu⟩
  have hf : ContinuousOn F K := by
    have hr : ContinuousOn (remainder p t v D) (Icc 0 e) :=
      fun z hz => (tail_deriv ht hz.1).continuousAt.continuousWithinAt
    have hc : ContinuousOn C (Icc T L) := fun z hz => (hd z hz).continuousAt.continuousWithinAt
    have h1 : MapsTo Prod.fst K (Icc 0 e) := fun _ h => h.1
    have h2 : MapsTo Prod.snd K (Icc T L) := fun _ h => h.2
    exact (hr.comp continuousOn_fst h1).sub
      ((continuousOn_const.add continuousOn_snd).add
      ((continuousOn_const.add continuousOn_fst).mul (hc.comp continuousOn_snd h2)))
  obtain ⟨⟨z,w⟩,⟨hze,hw⟩,hmax⟩ := hK.exists_isMaxOn ⟨_,hn⟩ hf
  apply sub_nonpos.mp
  refine (show F (e,u) ≤ F (z,w) from hmax hn).trans ?_
  rcases hze.1.eq_or_lt with hz₀|hz₀
  · change (0:ℝ) = z at hz₀
    subst z; simpa [F] using sub_nonpos.mpr (hz w hw)
  have hd₁ := (tail_deriv (p := p) (v := v) (D := D) ht hz₀.le).sub
    ((((hasDerivAt_id' z).const_add v).mul_const (C w)).const_add (b+w))
  have ht₁ := left_max hd₁ hz₀ (fun y hy => show F (y,w) ≤ F (z,w) from
    hmax (show (y,w) ∈ K from ⟨⟨hy.1,hy.2.trans hze.2⟩,hw⟩))
  have hw₁ : w = T ∨ 1+(v+z)*dC w ≤ 0 := by
    rcases hw.1.eq_or_lt with h|h
    · exact Or.inl h.symm
    have hd₂ := (((hasDerivAt_id' w).const_add b).add ((hd w hw).const_mul (v+z))).const_sub (remainder p t v D z)
    have hu₁ := left_max hd₂ h (fun y hy => show F (z,y) ≤ F (z,w) from
      hmax (show (z,y) ∈ K from ⟨hze,hy.1,hy.2.trans hw.2⟩))
    exact .inr (neg_nonneg.mp hu₁)
  have h := hcut w hw (v+z) (add_pos_of_nonneg_of_pos hv.1 hz₀) hw₁
  linarith only [h,ht₁,slope_lt ht hv hz₀ D]

end JointEntropy.Grid.PentProjection
