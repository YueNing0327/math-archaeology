import JointEntropy.HexFine
import JointEntropy.HexRectangle
import JointEntropy.PairDelta
import JointEntropy.PairCurve
import JointEntropy.PairProfile

/-! six-small.md §§2–3. Compare the *same* constant-label filling C
against two nested backgrounds, without dividing by either mismatch length. -/
open MeasureTheory Set
namespace JointEntropy.Hex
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


/-- Only the lower row is required to lie in the original section S.
The estimate holds before and after the insertion, using the same b. -/
private theorem lower_fee {T S : Set ℝ} {b : ℝ}
    (hT : MeasurableSet T) (hS : MeasurableSet S) (hfs : volume S ≠ ⊤)
    (hat : A ⊆ T) (hts : T ⊆ S) (hba : volume.real (S \ A) ≤ b) :
    feeAt chargePlan.d T ≤ feeAt 0.157 S + 0.157*b := by
  have h := delta_diff chargePlan hT hS (measure_ne_top_of_subset hts hfs) hfs
  rw [sdiff_eq_empty.mpr hts, measureReal_empty, mul_zero, zero_add] at h
  have hb := (measureReal_mono (sdiff_subset_sdiff_right hat)
    (measure_ne_top_of_subset sdiff_subset hfs)).trans hba
  exact sub_le_iff_le_add'.mp (h.trans (mul_le_mul_of_nonneg_left hb chargePlan.hd.1))

/-- Compare a common constant-label increment against two nested
backgrounds. The defect of S is shared over the prescribed width b. -/
theorem total_pair {S : Set ℝ} {p z b r v m : ℝ}
    (hg : 0 ≤ g p z) (hen : Energy p z b) (hb : b ∈ Ioc (0:ℝ) 1)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hS : MeasurableSet S) (hab : A ⊆ B) (hdis : Disjoint B C)
    (has : A ∪ C ⊆ S) (hba : volume.real (S \ A) ≤ b) (hfs : volume S ≠ ⊤)
    (hfin : volume (B ∪ C) ≠ ⊤) (hlen : volume.real (B ∪ C) ≤ 1)
    (hw : IntegrableOn w (B ∪ C)) (hξ : ∀ y ∈ C, w y = ξ)
    (hxr : ξ = -Real.log r + 2*Real.log 2*(v/r))
    (hv : 0 < v) (hm : 0 ≤ m) (hmr : m ≤ r-v) (hmA : m ≤ 9*v) (hvr : v ≤ r/2) :
    let F := Pairing.total chargePlan price w
    (m+v)*(F (A ∪ C) - F A - g p z*(feeAt 0.157 S/b)*volume.real C) ≤
      m*(F (B ∪ C) - F B) + allow p z b ξ r v*volume.real C := by
  intro F
  have hc := controlled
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
  obtain ⟨b₁,t,j,hb₁,ht,hj,htB,hdb,hcur⟩ := block_data hc hA hB hfb hwB hab
  have hall : volume.real (B ∪ C) = volume.real A + volume.real C + t := by
    rw [hbc',htB,add_right_comm]
  have hmax : feeAt chargePlan.d (B ∪ C) ≤
      feeAt chargePlan.d A + a * volume.real C + b₁ * t := by
    linarith only [fill_fee hA hB hC hab hdis hfin, hda, hdb]
  have hcurA := fill_curve hc hA hC hac hfac (hw.mono_set (union_subset_union_left C hab)) hξ
  have hcurB : curve price w (B ∪ C) = fun z =>
      curve price w A z +
      volume.real C * price (z+ξ) + t*j z := by
    rw [fill_curve hc hB hC hdis hfin hw hξ]
    exact funext fun z => by rw [hcur z, add_right_comm]
  have hs' := delta_valid chargePlan (hA.union hC) hfac
  have ht' := delta_valid chargePlan hB hfb
  have hd := delta_valid chargePlan (hB.union hC) hfin
  rw [hac',hda] at hs'
  rw [htB,hdb] at ht'
  rw [hall] at hd hlen
  have hfee := lower_fee hA hS hfs (Subset.rfl) (subset_union_left.trans has) hba
  have hfee' := lower_fee (hA.union hC) hS hfs subset_union_left has hba
  rw [hda] at hfee'
  have hG : 0 ≤ feeAt 0.157 S := (delta_valid chargePlan hS hfs).1
  unfold F Pairing.total
  rw [hac', hda, hcurA, hall, hcurB, htB, hdb, funext hcur]
  exact Hex.block_ineq (curve_profile hc hA hfa hwA) (price_profile ξ) hj
    (delta_valid chargePlan hA hfa) ha hb₁ measureReal_nonneg ht hs' ht' hd hmax hlen
    (curve_fine hA hfa hwA) rfl hG hfee hfee' hg hen hb hv hm hmr hmA hvr hxr

end JointEntropy.Hex
