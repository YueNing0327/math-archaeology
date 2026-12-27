import JointEntropy.CrossLineDefs
import JointEntropy.CrossHoles
import JointEntropy.CrossAngle
import JointEntropy.CrossHeight

/-! Minimum-coordinate (9), the high part of a normalized line of
length at most one. Holes are counted only below one, but an occupied
point strictly above one still pays for every such hole. -/
open MeasureTheory Set
namespace JointEntropy.Cross

variable {I : Set ℝ} {b p c : ℝ}

private theorem missing_length (h : Track I) {l r : ℝ} (hlr : l ≤ r) :
    volume.real (Ioo l r \ I) = r-l-volume.real (I ∩ Ioo l r) := by
  have he := measureReal_inter_add_sdiff (s := Ioo l r) (μ := volume)
    h.meas measure_Ioo_lt_top.ne
  rw [Real.volume_real_Ioo_of_le hlr, inter_comm] at he
  linarith only [he]

private theorem high_credit (h : Track I) (hs : volume.real I ≤ 1)
    (hc : c ∈ Icc (0:ℝ) 1) (b : ℝ) :
    let s := volume.real I
    let m := volume.real (I ∩ Ioo 0 c)
    let v := volume.real (I ∩ Ioo c 1)
    let e := volume.real (I ∩ Ioi 1)
    (∫ y in I ∩ Ioi c, allowance b s e I y) =
      (v+e)*(G b s+rate b*(c-m)) +
        rate b*(∫ w in Ioo c 1 \ I, (tailLen I w + e)) := by
  intro s m v e
  have hf : volume (I ∩ Ioi c) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left h.finite
  have hG : IntegrableOn (fun _ : ℝ => G b s) (I ∩ Ioi c) := integrableOn_const hf
  have hholes : holes I c = c-m := by
    rw [holes, missing_length h hc.1, sub_zero]
  have heq : volume.real (I ∩ Ioi c) = v+e := above_split h hc.2
  have hs' : s ≤ 1 := hs
  simp only [allowance, ite_eq_left hs']
  rw [integral_add hG ((holes_int h c).const_mul _), setIntegral_const,
    smul_eq_mul, integral_const_mul, holes_swap h hc, heq, hholes]
  unfold e
  ring

theorem upper_line (h : Track I) (hp : p ∈ Ioc (1:ℝ) P)
    (_hb : b ∈ Ioc (0:ℝ) 0.71) (hs : volume.real I ≤ 1) (hc : c ∈ Icc (0:ℝ) 1) :
    let s := volume.real I
    let m := volume.real (I ∩ Ioo 0 c)
    let v := volume.real (I ∩ Ioo c 1)
    let e := volume.real (I ∩ Ioi 1)
    (∫ w in Ioo c 1 \ I, ω p (tailLen I w)) - (∫ y in I ∩ Ioi c, allowance b s e I y) ≤
      (1-v-c)*(H (rate b) (v+e)-rate b*e)-(v+e)*(G b s+rate b*(c-m)) := by
  intro s m v e
  let A := Ioo c 1 \ I
  let K := H (rate b) (v+e) - rate b*e
  have hA : MeasurableSet A := measurableSet_Ioo.diff h.meas
  have hfin : volume A ≠ ⊤ := measure_ne_top_of_subset sdiff_subset measure_Ioo_lt_top.ne
  have hsub : A ⊆ Ioo 0 1 := sdiff_subset.trans (Ioo_subset_Ioo_left hc.1)
  have hω := (angle_int h hp).mono_set hsub
  have ht : IntegrableOn (tailLen I) A :=
    ((tailLen_anti h).intervalIntegrable (a := c) (b := 1) (μ := volume)).1.mono_set
      (sdiff_subset.trans Ioo_subset_Ioc_self)
  have hr : IntegrableOn (fun w => rate b * (tailLen I w + e)) A :=
    (ht.integrable.add (integrableOn_const (C := e) hfin)).const_mul _
  have hbound : v+e ∈ Icc (0:ℝ) 1 := by
    rw [show v+e = volume.real (I ∩ Ioi c) from (above_split h hc.2).symm]
    exact ⟨measureReal_nonneg, (measureReal_mono inter_subset_left h.finite).trans hs⟩
  have hpoint (w : ℝ) (hw : w ∈ A) :
      ω p (tailLen I w) - rate b * (tailLen I w + e) ≤ K := by
    have hw' := tailLen_mem h (hsub hw).1.le
    have hu : tailLen I w ≤ v := tailLen_anti h hw.1.1.le
    have hH := h_apply (l := rate b) hbound
      (show tailLen I w ∈ Icc 0 (v+e) from
        ⟨hw'.1, hu.trans (le_add_of_nonneg_right measureReal_nonneg)⟩)
    unfold K
    linarith only [omega_le hp hw', hH]
  have hnet : (∫ w in A, ω p (tailLen I w) - rate b * (tailLen I w + e)) ≤
      ∫ _w in A, K :=
    setIntegral_mono_on (hω.integrable.sub hr.integrable) (integrableOn_const hfin) hA hpoint
  have hv : volume.real A = 1-v-c := by
    rw [show A = Ioo c 1 \ I from rfl, missing_length h hc.2]
    unfold v
    ring
  rw [integral_sub hω hr, integral_const_mul, setIntegral_const, smul_eq_mul, hv] at hnet
  have hcredit := high_credit h hs hc b
  dsimp only at hcredit
  dsimp only [K, A, e, v, m, s] at hnet ⊢
  linarith only [hnet,hcredit]

end JointEntropy.Cross
