import JointEntropy.SeptFine
import JointEntropy.SeptRectangle
import JointEntropy.PairDelta
import JointEntropy.PairCurve
import JointEntropy.PairProfile

/-! Seven-next-small.md §§1–2. Compare the *same* constant-label filling C
against two nested backgrounds, without dividing by either mismatch length. -/
open MeasureTheory Set
namespace JointEntropy.Sept
open Pairing

variable {A B C : Set ℝ} {P : Plan} {φ w m' : ℝ → ℝ} {ξ : ℝ}

/-- A unit profile is available even for an empty added background.
Its coefficient in that case is zero. -/
private theorem unit_curve (hc : Controlled P φ m') (hA : MeasurableSet A)
    (hf : volume A ≠ ⊤) (hw : IntegrableOn w A) :
    ∃ g, Profile P 1 g ∧ ∀ x, curve φ w A x = volume.real A * g x := by
  rcases (measureReal_nonneg (μ := volume) (s := A)).eq_or_lt with h|h
  · have hzero := (measureReal_eq_zero_iff hf).mp h.symm
    have hm : volume (Ioo (0:ℝ) 1) ≠ ⊤ := measure_Ioo_lt_top.ne
    have hu := curve_profile hc measurableSet_Ioo hm (integrableOn_const (C := (0:ℝ)) hm)
    rw [Real.volume_real_Ioo, sub_zero, max_eq_left zero_le_one] at hu
    refine ⟨_, hu, fun x => ?_⟩
    rw [curve, Measure.restrict_eq_zero.mpr hzero, integral_zero_measure, ← h, zero_mul]
  · have hu := (curve_profile hc hA hf hw).smul (inv_pos.mpr h).le
    rw [inv_mul_cancel₀ h.ne'] at hu
    exact ⟨_, hu, fun x => (mul_inv_cancel_left₀ h.ne' _).symm⟩

private theorem block_data (hc : Controlled P φ m') (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hf : volume B ≠ ⊤) (hw : IntegrableOn w B) (h : A ⊆ B) :
    ∃ (a s : ℝ) (g : ℝ → ℝ), Step P a ∧ 0 ≤ s ∧ Profile P 1 g ∧
      volume.real B = volume.real A + s ∧ feeAt P.d B = feeAt P.d A + a*s ∧
      ∀ x, curve φ w B x = curve φ w A x + s*g x := by
  obtain ⟨a, ha, he⟩ := delta_step P hA hB hf h
  obtain ⟨g,hg,hg'⟩ := unit_curve hc (hB.diff hA) (measure_ne_top_of_subset sdiff_subset hf)
    (hw.mono_set sdiff_subset)
  refine ⟨a,volume.real B-volume.real A,g,ha,sub_nonneg.mpr (measureReal_mono h hf),
    hg,by ring,he,fun x => ?_⟩
  have hh : curve φ w (B \ A) x = curve φ w B x - curve φ w A x :=
    setIntegral_sdiff hA (curve_integrable hc hB hf hw x) h
  rw [hg', measureReal_sdiff h hA hf] at hh
  linarith only [hh]

private theorem fill_curve (hc : Controlled P φ m')
    (hA : MeasurableSet A) (hC : MeasurableSet C) (hd : Disjoint A C)
    (hf : volume (A ∪ C) ≠ ⊤) (hw : IntegrableOn w (A ∪ C))
    (hξ : ∀ y ∈ C, w y = ξ) :
    curve φ w (A ∪ C) = fun z => curve φ w A z + volume.real C * φ (z+ξ) := by
  funext z
  have hi := curve_integrable hc (hA.union hC) hf hw z
  have he : EqOn (fun y => φ (z + w y)) (fun _ => φ (z+ξ)) C :=
    fun y hy => by simp only [hξ y hy]
  rw [curve, setIntegral_union hd hC (hi.mono_set subset_union_left)
    (hi.mono_set subset_union_right), setIntegral_congr_fun hC he,
    setIntegral_const, smul_eq_mul]
  rfl

private theorem fill_fee (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hab : A ⊆ B) (hd : Disjoint B C)
    (hf : volume (B ∪ C) ≠ ⊤) :
    feeAt chargePlan.d (B ∪ C) + feeAt chargePlan.d A ≤
      feeAt chargePlan.d (A ∪ C) + feeAt chargePlan.d B := by
  have h := delta_submod chargePlan (hA.union hC) hB
    (measure_ne_top_of_subset (union_subset_union_left C hab) hf)
    (measure_ne_top_of_subset subset_union_left hf)
  rw [union_right_comm, union_eq_self_of_subset_left hab, union_inter_distrib_right,
    inter_eq_self_of_subset_left hab, disjoint_iff_inter_eq_empty.mp hd.symm, union_empty] at h
  exact h


/-- Compare a common constant-label increment against two nested backgrounds.
The length cap is used on the larger background *after* the insertion. -/
theorem total_pair {q r v m : ℝ} (hq : admissible q)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hab : A ⊆ B) (hdis : Disjoint B C)
    (hfin : volume (B ∪ C) ≠ ⊤) (hlen : volume.real (B ∪ C) ≤ 1)
    (hw : IntegrableOn w (B ∪ C)) (hξ : ∀ y ∈ C, w y = ξ)
    (hv : 0 ≤ v) (hm : 0 ≤ m) (hmr : m ≤ r-v) (hmA : m ≤ A₀*v) (hvr : v ≤ r/2) :
    let F := Pairing.total chargePlan (Low.price (tariff hq)) w
    (m+v)*(F (A ∪ C) - F A) ≤ m*(F (B ∪ C) - F B) + fee ξ r v*volume.real C := by
  intro F
  have hc := controlled hq
  have hac := disjoint_of_subset_left hab hdis
  have hfa := measure_ne_top_of_subset (hab.trans subset_union_left) hfin
  have hfb := measure_ne_top_of_subset subset_union_left hfin
  have hfc := measure_ne_top_of_subset subset_union_right hfin
  have hfac := measure_ne_top_of_subset (union_subset_union_left C hab) hfin
  have hwA := hw.mono_set (hab.trans subset_union_left)
  have hwB := hw.mono_set subset_union_left
  have hac' := measureReal_union hac hC hfa hfc
  have hbc' := measureReal_union hdis hC hfb hfc
  obtain ⟨a,ha,hda⟩ := delta_step chargePlan hA (hA.union hC) hfac subset_union_left
  rw [hac',add_sub_cancel_left] at hda
  obtain ⟨b,t,j,hb,ht,hj,htB,hdb,hcur⟩ := block_data hc hA hB hfb hwB hab
  have hall : volume.real (B ∪ C) = volume.real A + volume.real C + t := by
    rw [hbc',htB,add_right_comm]
  have hmax : feeAt chargePlan.d (B ∪ C) ≤
      feeAt chargePlan.d A + a * volume.real C + b * t := by
    linarith only [fill_fee hA hB hC hab hdis hfin, hda, hdb]
  have hcurA := fill_curve hc hA hC hac hfac (hw.mono_set (union_subset_union_left C hab)) hξ
  have hcurB : curve (Low.price (tariff hq)) w (B ∪ C) = fun z =>
      curve (Low.price (tariff hq)) w A z +
      volume.real C * Low.price (tariff hq) (z+ξ) + t*j z := by
    rw [fill_curve hc hB hC hdis hfin hw hξ]
    exact funext fun z => by rw [hcur z, add_right_comm]
  have hs' := delta_valid chargePlan (hA.union hC) hfac
  have ht' := delta_valid chargePlan hB hfb
  have hd := delta_valid chargePlan (hB.union hC) hfin
  rw [hac',hda] at hs'
  rw [htB,hdb] at ht'
  rw [hall] at hd hlen
  unfold F Pairing.total
  rw [hac', hda, hcurA, hall, hcurB, htB, hdb, funext hcur]
  exact Sept.block_ineq hq (curve_profile hc hA hfa hwA) (price_profile hq ξ) hj
    (delta_valid chargePlan hA hfa) ha hb measureReal_nonneg ht hs' ht' hd hmax hlen
    (curve_fine hq hA hfa hwA) rfl hv hm hmr hmA hvr

end JointEntropy.Sept
