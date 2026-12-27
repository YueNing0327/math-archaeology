import JointEntropy.PentProjectionRow

noncomputable section
open Set MeasureTheory
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} {p x : ℝ}


open Real
variable {A E : Set (Fin m)} {s B a c : ℝ}

/-- Flat contribution B includes the wall floor; the two supplements
are alternatives. This formulation needs no Jensen step. -/
def RowTest (p s B a c : ℝ) : Prop :=
  ∀ t e v : ℝ, t ∈ Icc (0:ℝ) 1 → 0 ≤ e → s = t+e → v ∈ Icc (0:ℝ) t →
    (1-t)*(1.001*ω p v) ≤ log ((1+e)/s)*(v+e) + B + min ((1-t)*a) ((v+e)*c)

private theorem empty_prefix (hx : 0 < x) (E A : Set (Fin m)) :
    (∫ u in Ioo 0 1 \ stretch x A, (stretch x (E \ A)).indicator (fun _ => (1:ℝ)) u) ≤ nlen x (E \ A) := by
  change (∫ u in Ioo 0 1 \ stretch x A, (stretch x (E \ A)).indicator (1 : ℝ → ℝ) u) ≤ _
  rw [integral_indicator_one (stretch_meas _ _),measureReal_restrict_apply (stretch_meas _ _),
    ← stretch_volume hx]
  exact measureReal_mono inter_subset_left (stretch_finite hx _)

theorem row_paid [NeZero m] (hp : p ∈ Ioc (1:ℝ) 9.411) (hx : x ∈ Ioc (0:ℝ) 1)
    (ha : nz A) (he : IsLowerSet E) (hB : 0 ≤ B) (hea : 0 ≤ a) (hlc : 0 ≤ c)
    (h : RowTest p (nlen x A) B a c) :
    1.001 * Cross.angle p (stretch x A) ≤
      logIncome x A + B + a*nlen x (E \ A) + c*nlen x (A \ E) := by
  let I := stretch x A
  let F := Ioo (0:ℝ) 1 \ I
  let G := stretch x (E \ A)
  let f := G.indicator (fun _ => (1:ℝ))
  let d := holes I 1
  let e := tails I 1
  let t := tailLen I 0
  let L := log ((1+e)/volume.real I)
  have hI : Track I := stretch_track hx.1 ha
  have ht : t ∈ Icc (0:ℝ) 1 := tailLen_mem hI le_rfl
  have he₀ : 0 ≤ e := measureReal_nonneg
  have hn (S : Set (Fin m)) : 0 ≤ nlen x S := div_nonneg (frac_mem _).1 hx.1.le
  have hd : 0 ≤ d := measureReal_nonneg
  have hs : volume.real I = t+e := track_total hI
  have hg : volume.real I + d = 1+e := gaps hI
  have hdt : d = 1-t := by linarith only [hg,hs]
  have hF : MeasurableSet F := measurableSet_Ioo.diff hI.meas
  have hf : volume F ≠ ⊤ := measure_ne_top_of_subset sdiff_subset measure_Ioo_lt_top.ne
  by_cases hd₀ : d = 0
  · have hz : volume F = 0 := (measureReal_eq_zero_iff hf).mp hd₀
    have hzero : Cross.angle p I = 0 := setIntegral_measure_zero _ hz
    change 1.001 * Cross.angle p I ≤ _
    rw [hzero,mul_zero]
    exact add_nonneg (add_nonneg (add_nonneg (logIncome_nn hx.1 ha) hB) (mul_nonneg hea (hn _)))
      (mul_nonneg hlc (hn _))
  have hd₁ := lt_of_le_of_ne hd (Ne.symm hd₀)
  have htI : IntegrableOn (tails I) F := (tails_swap hI hI).1
  have hω := ((angle_int hI (show p ∈ Ioc (1:ℝ) Cross.P from
    ⟨hp.1,hp.2.trans (by norm_num [Cross.P])⟩)).mono_set (show F ⊆ Ioo 0 1 from sdiff_subset))
  have hfi : IntegrableOn f F := (integrableOn_const hf).indicator (stretch_meas x (E \ A))
  have hcI : IntegrableOn (fun _ => B + c*nlen x (A \ E)) F := integrableOn_const hf
  have hbound := integral_mono_ae ((hω.const_mul (1.001:ℝ)).const_mul d)
    (((htI.const_mul L).add hcI).add (hfi.const_mul (d*a))) (by
      filter_upwards [ae_restrict_mem hF,ae_restrict_of_ae (stretch_cover (m := m) hx.1)] with u hu hcov
      have hu₀ : u ∈ stretch x (univ : Set (Fin m)) := hcov.mpr ⟨hu.1.1,hu.1.2.trans_le
        ((one_le_div hx.1).mpr hx.2)⟩
      have hv : tailLen I u ∈ Icc (0:ℝ) t := ⟨measureReal_nonneg,tailLen_anti hI hu.1.1.le⟩
      have hc := h t e (tailLen I u) ht he₀ ((stretch_volume hx.1 A).symm.trans hs) hv
      have hh : tails I u = tailLen I u + e := above_split hI hu.1.2.le
      have hL : L = log ((1+e)/nlen x A) := by unfold L I; rw [stretch_volume hx.1]
      change d*(1.001*ω p (tailLen I u)) ≤ L*tails I u + (B+c*nlen x (A \ E)) + d*a*f u
      rw [hdt,hL,hh]
      by_cases huG : u ∈ G
      · rw [show f u = 1 from indicator_of_mem huG _]
        linarith only [hc,min_le_left ((1-t)*a) ((tailLen I u+e)*c),mul_nonneg hlc (hn (A \ E))]
      · rw [show f u = 0 from indicator_of_notMem huG _]
        have hle : tailLen I u+e ≤ nlen x (A \ E) := hh.symm.trans_le (late_tail hx.1 he hu₀ hu.2 huG)
        linarith only [hc,min_le_right ((1-t)*a) ((tailLen I u+e)*c),mul_le_mul_of_nonneg_right hle hlc])
  have hiS : IntegrableOn (fun u => L*tails I u + (B + c*nlen x (A \ E))) F := (htI.const_mul L).add hcI
  simp only [Pi.add_apply] at hbound
  rw [integral_const_mul,integral_const_mul,integral_add hiS
    (hfi.const_mul (d*a)),integral_add (htI.const_mul L) hcI,integral_const_mul,setIntegral_const,
    smul_eq_mul,integral_const_mul] at hbound
  have hlog : L * (∫ u in F, tails I u) ≤ d * logIncome x A := by
    unfold L
    rw [← hg]
    exact logIncome_ge hx.1 ha hd₁
  have hfB : (∫ u in F, f u) ≤ nlen x (E \ A) := empty_prefix hx.1 E A
  change 1.001 * Cross.angle p I ≤ _
  apply le_of_mul_le_mul_left _ hd₁
  change d*(1.001*Cross.angle p I) ≤ L*(∫ u in F, tails I u) + d*(B+c*nlen x (A \ E)) +
    d*a*(∫ u in F, f u) at hbound
  linarith only [hlog,hbound,mul_le_mul_of_nonneg_left hfB (mul_nonneg hd hea)]

end JointEntropy.Grid.PentProjection
