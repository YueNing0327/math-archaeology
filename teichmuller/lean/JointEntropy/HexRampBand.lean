import JointEntropy.HexRampDefs
import JointEntropy.HexLoss
import JointEntropy.HexRampPrice

/-! One horizontal band. At a positive stack width the terms in
log(β), δ/β and the common rebate at the incoming height cancel between the arriving cell and all old cells.
No derivative is taken at zero width. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped Classical Topology
namespace JointEntropy.Grid.Six.Ramp
open JointEntropy.Grid.Ramp hiding quote price band plane invoiceLine net prices dues demand Claim speed planeRate sliced drate
  new_price slope_price price_jet band_sum band_jet starts_sum plane_jet net_jet
  penalty penalty_bounds penalty_nonneg penalty_mono entry
variable {m : ℕ} {t h : ℝ} {i : Fin m} {f : Fin m → ℝ}

theorem band_sum (f : Fin m → ℝ) (h t : ℝ) :
    band f h t = ∑ j ∈ (stack f h).toFinset, width j t * price (stack f h) (f j) t := by
  simpa only [band, Set.coe_toFinset] using
    Finset.sum_indicator_subset (fun j => width j t * price (stack f h) (f j) t)
      (Finset.subset_univ (stack f h).toFinset)

private theorem zero_right {A : Set (Fin m)} (hi : t ∈ segment i) (hz : len A t = 0) :
    ∀ᶠ s in 𝓝[≥] t, ∀ j ∈ A, width j s = 0 := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hi)] with s hs
  intro j hj
  have hij : i ≠ j := by
    rintro rfl
    exact (width_pos hi).not_ge ((width_le_len hj t).trans_eq hz)
  have he : width j t = 0 := le_antisymm ((width_le_len hj t).trans_eq hz) (width_nonneg j t)
  have hc : width j s = width j t := by
    have hs' : s ∈ segment i := hs
    have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
    rw [width_formula,width_formula]
    rcases lt_or_gt_of_ne hij with h | h
    · have he' : ((i.val:ℝ)+1)/m ≤ (j.val:ℝ)/m :=
        div_le_div_of_nonneg_right (by exact_mod_cast Fin.lt_def.mp h) hm.le
      rw [max_eq_right (sub_nonpos.mpr ((min_le_right _ s).trans (hs'.2.le.trans he'))),
        max_eq_right (sub_nonpos.mpr ((min_le_right _ t).trans (hi.2.le.trans he')))]
    · have he' : ((j.val:ℝ)+1)/m ≤ (i.val:ℝ)/m :=
        div_le_div_of_nonneg_right (by exact_mod_cast Fin.lt_def.mp h) hm.le
      rw [min_eq_left (he'.trans hs'.1.le), min_eq_left (he'.trans hi.1.le)]
  exact hc.trans he

private theorem empty_band (hi : t ∈ segment i) (hz : len (stack f h) t = 0) :
    Jet (band f h) t (entry f i h t - lowering f h t) := by
  have hn : ¬h ≤ f i := fun h' =>
    (width_pos hi).not_ge ((width_le_len (A := stack f h) h' t).trans_eq hz)
  have hw := zero_right hi hz
  have he : lowering f h t = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    simp [(hw.self_of_nhdsWithin (mem_Ici.mpr le_rfl)) j (Set.mem_toFinset.mp hj)]
  rw [entry, ite_eq_right hn, he, sub_zero]
  refine (jet_of_deriv (hasDerivAt_const t 0)).congr ?_
  filter_upwards [hw] with s hs
  rw [band_sum]
  exact (Finset.sum_eq_zero fun j hj => by rw [hs j (Set.mem_toFinset.mp hj),zero_mul]).symm

private def shift (A : Set (Fin m)) (f : Fin m → ℝ) (i : Fin m) (t : ℝ) (j : Fin m) :=
  (if j=i then price A (f j) t else 0) +
  (if i ∈ A then width j t * ((penalty A t/len A t - Real.log (len A t/t) +
    Hex.rebate (len A t/t) (-Real.log (len A t/t) + penalty A t/len A t)
      (Real.log t - Real.log (min (f i) t)))/len A t)
    + width j t / min (min (f j) t) (min (f i) t) else 0) -
  (if t < f j then width j t / t else 0)

private theorem shift_sum (hi : t ∈ segment i) (hh : 0 < h)
    (hl : 0 < len (stack f h) t) :
    (∑ j ∈ (stack f h).toFinset, shift (stack f h) f i t j) ≤
      entry f i h t - lowering f h t := by
  let A := stack f h
  have ht := (segment_sub i hi).1
  unfold shift entry lowering
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Set.mem_toFinset]
  refine sub_le_sub ?_ le_rfl
  by_cases hx : i ∈ stack f h
  · have hj : h ≤ f i := hx
    have hm : 0 < min (f i) t := lt_min (hh.trans_le hj) ht
    simp only [hx, hj, ite_true, Finset.sum_add_distrib, ← Finset.sum_mul, ← len_toFinset]
    rw [mul_div_cancel₀ _ hl.ne']
    have hn := Hex.new_price ⟨hl,(len_bounds A ht.le).2⟩ (penalty_nonneg A t)
      ⟨hm,min_le_right _ _⟩
    change price (stack f h) (f i) t ≤ _ at hn
    dsimp only [A] at hn
    linarith only [hn]
  · have hj : ¬h ≤ f i := hx
    simp [hx,hj]

theorem band_jet (hr : Hex.Reserve) (hi : t ∈ segment i) (hh : 0 < h) (hne : t ∉ marks f) :
    Jet (band f h) t (entry f i h t - lowering f h t) := by
  rcases (len_bounds (stack f h) (segment_sub i hi).1.le).1.eq_or_lt with hz | hl
  · exact empty_band hi hz.symm
  -- Away from an incoming cell the chosen height does not enter the estimate.
  let r := min (max h (f i)) t
  have hr' : r ∈ Ioc (0:ℝ) t :=
    ⟨lt_min (hh.trans_le (le_max_left _ _)) (segment_sub i hi).1, min_le_right _ _⟩
  have hd (j : Fin m) (hj : j ∈ (stack f h).toFinset) :
      Jet (fun s => width j s * price (stack f h) (f j) s) t (shift (stack f h) f i t j) := by
    have hf : h ≤ f j := Set.mem_toFinset.mp hj
    have he : f j ≠ t := fun he => hne (Finset.mem_image.mpr ⟨j,Finset.mem_univ j,he⟩)
    have hw := (price_jet hr hi hl (hh.trans_le hf) he hr').mul_left
      (width_deriv hi j) (.of_forall (width_nonneg j))
    refine hw.mono (le_of_eq ?_)
    have hc (u : ℝ) : (1 + penalty (stack f h) t/len (stack f h) t +
        (len (stack f h) t/t-1-Real.log (len (stack f h) t/t)) + u)/len (stack f h) t =
        (penalty (stack f h) t/len (stack f h) t - Real.log (len (stack f h) t/t) + u) /
          len (stack f h) t + 1/t := by
      have ht := (segment_sub i hi).1
      field_simp
      ring
    rw [hc,shift]
    by_cases hx : i ∈ stack f h
    · have heq : r = min (f i) t := by unfold r; rw [max_eq_right (show h ≤ f i from hx)]
      rw [heq]
      split_ifs <;> ring
    · simp only [hx, ite_false]
      split_ifs <;> ring
  rw [funext (band_sum f h)]
  exact (jet_sum _ hd).mono (shift_sum hi hh hl)
end JointEntropy.Grid.Six.Ramp
