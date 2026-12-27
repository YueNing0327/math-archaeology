import JointEntropy.PentProjectionPoint

noncomputable section
open Set MeasureTheory
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} {p x : ℝ}


open scoped Classical
open Real
variable {A E : Set (Fin m)} {s d a b : ℝ}

private theorem chord (hs : 0 < s) (hd : 0 < d) (ha : a ∈ Icc (0:ℝ) d) :
    Real.log ((s+d)/s) * a ≤ d * Real.log ((s+a)/s) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (mem_Ioi.mpr (show (0:ℝ) < (s+d)/s by positivity)) (mem_Ioi.mpr zero_lt_one)
    (div_nonneg ha.1 hd.le) (sub_nonneg.mpr ((div_le_one hd).mpr ha.2))
    (add_sub_cancel (a/d) 1)
  simp only [smul_eq_mul,Real.log_one,mul_zero,add_zero,mul_one] at h
  rw [show a/d*((s+d)/s)+(1-a/d)=(s+a)/s by field_simp; ring,div_mul_eq_mul_div] at h
  linarith only [(div_le_iff₀ hd).mp h]

def logIncome (x : ℝ) (A : Set (Fin m)) := ∑ j ∈ A.toFinset, wid m x * log (rank A j/frac A)

theorem logIncome_nn (hx : 0 < x) (ha : nz A) : 0 ≤ logIncome x A := by
  refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (log_nonneg ((one_le_div ha).mpr (rank_ge _ _)))
  unfold wid
  positivity

theorem logIncome_ge (hx : 0 < x) (ha : nz A) (hd : 0 < holes (stretch x A) 1) :
    let I := stretch x A
    log ((volume.real I + holes I 1)/volume.real I) * (∫ u in Ioo 0 1 \ I, tails I u) ≤
      holes I 1 * logIncome x A := by
  intro I
  have h := stretch_track hx ha
  obtain ⟨_,hi,he⟩ := tails_swap h h
  have hu : I = ⋃ j ∈ A.toFinset, tile x j := by
    ext w
    simp [I,mem_stretch]
  have hsub (j : Fin m) (hj : j ∈ A.toFinset) : tile x j ⊆ I :=
    fun _ hy => mem_stretch.mpr ⟨j,A.mem_toFinset.mp hj,hy⟩
  have hdj : (↑A.toFinset : Set (Fin m)).PairwiseDisjoint (tile x) :=
    fun _ _ _ _ h => tile_disjoint x h
  rw [he]
  have hv : (∫ y in I, holes I (min y 1)) = ∑ j ∈ A.toFinset, ∫ y in tile x j, holes I (min y 1) := by
    exact (congrArg (fun S => ∫ y in S, holes I (min y 1)) hu).trans
      (integral_biUnion_finset _ (fun j _ => tile_meas x j) hdj (fun j hj => hi.mono_set (hsub j hj)))
  rw [hv,logIncome,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hf : volume (tile x j) ≠ ⊤ := measure_ne_top_of_subset (hsub j hj) h.finite
  rw [mul_left_comm (holes I 1),← tile_volume hx j,← smul_eq_mul (volume.real _),
    ← setIntegral_const,← integral_const_mul]
  refine setIntegral_mono_on ((hi.mono_set (hsub j hj)).const_mul _) (integrableOn_const hf)
    (tile_meas x j) fun y hy => ?_
  have hg : holes I (min y 1) ≤ holes I 1 := measureReal_mono
    (sdiff_subset_sdiff_left (Ioo_subset_Ioo_right (min_le_right _ _)))
    (measure_ne_top_of_subset sdiff_subset measure_Ioo_lt_top.ne)
  refine (chord h.pos hd ⟨measureReal_nonneg,hg⟩).trans (mul_le_mul_of_nonneg_left
    (log_le_log (div_pos (add_pos_of_pos_of_nonneg h.pos measureReal_nonneg) h.pos) ?_) hd.le)
  unfold I
  rw [stretch_volume hx]
  exact (div_le_div_of_nonneg_right (rank_lower hx (A.mem_toFinset.mp hj) hy) (div_pos ha hx).le).trans_eq
    (div_div_div_cancel_right₀ hx.ne' _ _)

theorem stretch_cover [NeZero m] (hx : 0 < x) :
    stretch x (univ : Set (Fin m)) =ᵐ[volume] Ioo 0 (1/x) := by
  have hs : stretch x (univ : Set (Fin m)) ⊆ Ioo 0 (1/x) := by
    have hd := dilate_prefix (inv_pos.mpr hx) 1
    rw [mul_one] at hd
    rw [one_div, ← hd]
    exact fun _ h => strip_sub (univ : Set (Fin m)) h
  refine ae_eq_of_subset_of_measure_ge hs ?_ (stretch_meas _ _).nullMeasurableSet measure_Ioo_lt_top.ne
  apply le_of_eq
  apply (measureReal_eq_measureReal_iff measure_Ioo_lt_top.ne (stretch_finite hx _)).mp
  rw [Real.volume_real_Ioo_of_le (by positivity), sub_zero, stretch_volume hx, nlen,
    frac, ncard_univ, Nat.card_fin, div_self (Nat.cast_ne_zero.mpr (NeZero.ne m))]

theorem late_tail (hx : 0 < x) (he : IsLowerSet E) {u : ℝ}
    (hu : u ∈ stretch x (univ : Set (Fin m))) (h : u ∉ stretch x A) (hl : u ∉ stretch x (E \ A)) :
    tails (stretch x A) u ≤ nlen x (A \ E) := by
  rw [← stretch_volume hx]
  refine measureReal_mono ?_ (stretch_finite hx _)
  obtain ⟨j,_,hj⟩ := mem_stretch.mp hu
  rintro y ⟨hy,huy⟩
  obtain ⟨i,hi,hy⟩ := mem_stretch.mp hy
  refine mem_stretch.mpr ⟨i,⟨hi,fun hei => hl (mem_stretch.mpr ⟨j,⟨he ?_ hei,
    fun hja => h (mem_stretch.mpr ⟨j,hja,hj⟩)⟩,hj⟩)⟩,hy⟩
  by_contra! hij
  have h₁ : y*x ∈ segment i := by simpa [tile,dilation] using hy
  have h₂ : u*x ∈ segment j := by simpa [tile,dilation] using hj
  have h₃ : ((i.val:ℝ)+1)/m ≤ (j.val:ℝ)/m :=
    div_le_div_of_nonneg_right (by exact_mod_cast Fin.lt_def.mp hij) (Nat.cast_nonneg _)
  exact (mul_lt_mul_of_pos_right huy hx).not_ge ((h₁.2.trans_le h₃).trans h₂.1).le

end JointEntropy.Grid.PentProjection
