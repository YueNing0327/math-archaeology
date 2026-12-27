import JointEntropy.HexGridTest

/-! The last occupied cell and, when needed, the last hole below it
provide two distinct charged jumps. Their locations are chosen before
the weight, so the payment works for every monotone nonnegative row. -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace JointEntropy.Grid.Six

variable {m : ℕ} {S : Set (Fin m)} {i j : Fin m}

private theorem last_cell (h : 0 < volume.real (strip S)) :
    ∃ i, i ∈ S ∧ S ⊆ Iic i := by
  let T := S.toFinite.toFinset
  have hn : S.Nonempty := by
    by_contra he
    simp [not_nonempty_iff_eq_empty.mp he, strip] at h
  have ht : T.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    exact ⟨x,(S.toFinite.mem_toFinset).mpr hx⟩
  refine ⟨T.max' ht, (S.toFinite.mem_toFinset).mp (T.max'_mem ht), ?_⟩
  intro x hx
  exact T.le_max' x ((S.toFinite.mem_toFinset).mpr hx)

private theorem top_nonneg (i : Fin m) : 0 ≤ edgeTop i := by
  unfold edgeTop
  positivity

private theorem prefix_sub (hs : S ⊆ Iic i) : strip S ⊆ Ioo 0 (edgeTop i) := by
  intro z hz
  obtain ⟨k,hk,hz'⟩ := mem_strip.mp hz
  refine ⟨(strip_sub S hz).1, hz'.2.trans_le ?_⟩
  have hk' : (k.val:ℝ) ≤ (i.val:ℝ) := Nat.cast_le.mpr (hs hk)
  exact div_le_div_of_nonneg_right (by linarith only [hk']) (Nat.cast_nonneg _)

private theorem prefix_len (hs : S ⊆ Iic i) :
    volume.real (strip S) ≤ edgeTop i := by
  refine (measureReal_mono (prefix_sub hs) measure_Ioo_lt_top.ne).trans_eq ?_
  rw [Real.volume_real_Ioo, sub_zero, max_eq_left (top_nonneg i)]

private theorem gap_len (hs : S ⊆ Iic i) :
    volume.real (strip (Iic i \ S)) = edgeTop i - volume.real (strip S) := by
  rw [strip_volume, strip_volume, frac, frac, Set.ncard_sdiff hs,
    Nat.cast_sub (Set.ncard_le_ncard hs), ← Finset.coe_Iic, Set.ncard_coe_finset,
    Fin.card_Iic, Nat.cast_add, Nat.cast_one, sub_div]
  rfl

private theorem last_jump (hi : i ∈ S) (hs : S ⊆ Iic i) : jump S i = 1 := by
  unfold jump
  rw [indicator_of_mem hi]
  split
  · rename_i hm
    have hn : (⟨i.val+1,hm⟩ : Fin m) ∉ S :=
      fun h => (Nat.not_succ_le_self i.val) (hs h)
    rw [indicator_of_notMem hn]; norm_num
  · norm_num

private theorem hole_jump (hi : i ∈ S) (hj : j ∈ Iic i \ S)
    (hg : Iic i \ S ⊆ Iic j) : jump S j = 1 := by
  have hj₀ : j < i := lt_of_le_of_ne hj.1 (fun he => hj.2 (he.symm ▸ hi))
  have hm : j.val+1 < m := lt_of_le_of_lt (Fin.lt_def.mp hj₀) i.isLt
  let k : Fin m := ⟨j.val+1,hm⟩
  have hk : k ∈ S := by
    by_contra h
    have hki : k ≤ i := Fin.lt_def.mp hj₀
    exact (Nat.not_succ_le_self j.val) (hg ⟨hki,h⟩)
  rw [jump, indicator_of_notMem hj.2, dite_eq_left hm, indicator_of_mem hk]
  norm_num

/-- Evaluate the original infimum on the prefix reaching the last cell. -/
private theorem displacement_gap (hs : S ⊆ Iic i) :
    (2*Real.log 2/0.157)*height 0.157 (strip S) ≤ edgeTop i - volume.real (strip S) := by
  let c := Real.log 2
  have hc : 0 < c := Real.log_pos (by norm_num)
  let F := fun s : Ici (0:ℝ) =>
    c * volume.real (strip S \ Ioo 0 s.val) + 0.157 * volume.real (Ioo 0 s.val \ strip S)
  have hlo : BddBelow (range F) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t,rfl⟩
    exact add_nonneg (mul_nonneg hc.le measureReal_nonneg)
      (mul_nonneg (by norm_num) measureReal_nonneg)
  have h := ciInf_le hlo (⟨edgeTop i,top_nonneg i⟩ : Ici (0:ℝ))
  change (⨅ s, F s) ≤ c*volume.real (strip S \ Ioo 0 (edgeTop i)) +
    0.157*volume.real (Ioo 0 (edgeTop i) \ strip S) at h
  rw [sdiff_eq_empty.mpr (prefix_sub hs), measureReal_empty, mul_zero, zero_add,
    measureReal_sdiff (prefix_sub hs) (strip_measurable S) measure_Ioo_lt_top.ne,
    Real.volume_real_Ioo, sub_zero, max_eq_left (top_nonneg i)] at h
  change 2*c/0.157*((⨅ s, F s)/(2*c)) ≤ _
  rw [div_mul_eq_mul_div, mul_div_cancel₀ _ (by positivity : 2*c ≠ 0)]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 0.157)).mpr (by rwa [mul_comm (0.157:ℝ)] at h)

/-- The endpoint gap does not depend on the eventual charge function. -/
theorem fence_gap [NeZero m] {S : Set (Fin m)} (h : 0 < volume.real (strip S)) :
    ∃ g : ℝ, 0 ≤ g ∧ (2*Real.log 2/0.157)*height 0.157 (strip S) ≤ g ∧
      ∀ w : ℝ → ℝ, MonotoneOn w (Ici 0) → (∀ t, 0 ≤ t → 0 ≤ w t) →
        w (volume.real (strip S) + g) + (if 0 < height 0.157 (strip S) then w g else 0)
          ≤ fence S w := by
  obtain ⟨i,hi,hs⟩ := last_cell h
  let g := edgeTop i - volume.real (strip S)
  have hg : 0 ≤ g := sub_nonneg.mpr (prefix_len hs)
  have hbound := displacement_gap hs
  refine ⟨g, hg, hbound, ?_⟩
  intro w hw hw₀
  let paid := fun j => w (edgeTop j) * jump S j
  have hpaid (j : Fin m) : 0 ≤ paid j :=
    mul_nonneg (hw₀ _ (top_nonneg j)) (abs_nonneg _)
  have hi' : paid i = w (edgeTop i) := by unfold paid; rw [last_jump hi hs, mul_one]
  rw [show volume.real (strip S) + g = edgeTop i by unfold g; ring, ← hi']
  change paid i + _ ≤ ∑ j, paid j
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  apply add_le_add_right
  split
  · rename_i hv
    have hpos : 0 < volume.real (strip (Iic i \ S)) := by
      rw [gap_len hs]
      exact lt_of_lt_of_le (mul_pos (div_pos
        (mul_pos (by norm_num) (Real.log_pos (by norm_num))) (by norm_num)) hv) hbound
    obtain ⟨j,hj,ht⟩ := last_cell hpos
    have hneq : j ≠ i := fun he => hj.2 (he.symm ▸ hi)
    have hgj : g ≤ edgeTop j := (gap_len hs).symm.le.trans (prefix_len ht)
    have hj' : paid j = w (edgeTop j) := by unfold paid; rw [hole_jump hi hj ht, mul_one]
    refine le_trans ?_ (Finset.single_le_sum (f := paid) (fun k _ => hpaid k)
      (Finset.mem_erase.mpr ⟨hneq, Finset.mem_univ _⟩))
    rw [hj']
    exact hw hg (top_nonneg j) hgj
  · exact Finset.sum_nonneg (fun j _ => hpaid j)

/-- The displacement is now priced at 0.157, so the required gap
is 2·log(2)/0.157 times the physical second height. -/
def CanPay (p α A : ℝ) : Prop :=
  ∀ {Y l g v : ℝ}, 0 ≤ Y → 0 ≤ v → v ≤ l/2 → (2*Real.log 2/0.157)*v ≤ g →
    let w := endpointWeight p 1 Y
    w (l-v) + α*w (A*v) + (1-α)*w 0 ≤ w (l+g)+w g

private theorem height_bounds_fence (S : Set (Fin m)) :
    height 0.157 (strip S) ∈ Icc (0:ℝ) (volume.real (strip S) / 2) := by
  obtain ⟨hl, hu⟩ := Hex.height_bounds (strip S)
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨hl, hu.trans_eq (by field_simp)⟩

private theorem fence_nonneg (S : Set (Fin m)) {w : ℝ → ℝ} (h : ∀ t, 0 ≤ t → 0 ≤ w t) :
    0 ≤ fence S w := by
  refine Finset.sum_nonneg fun j _ => mul_nonneg (h _ ?_) (abs_nonneg _)
  unfold edgeTop
  positivity

theorem fence_count [NeZero m] (S : Set (Fin m)) :
    (if 0 < volume.real (strip S) then (1:ℝ) else 0) +
      (if 0 < height 0.157 (strip S) then (1:ℝ) else 0) ≤ fence S (fun _ => 1) := by
  by_cases hl : 0 < volume.real (strip S)
  · rw [ite_eq_left hl]
    obtain ⟨g, _, _, hgap⟩ := fence_gap (S := S) hl
    exact hgap (fun _ => 1) (fun _ _ _ _ _ => le_rfl) (fun _ _ => zero_le_one)
  · have hv : ¬0 < height 0.157 (strip S) := by
      linarith only [hl, (height_bounds_fence S).2]
    rw [ite_eq_right hl, ite_eq_right hv, add_zero]
    exact fence_nonneg S (fun _ _ => zero_le_one)

theorem fence_pay [NeZero m] {p α A Y : ℝ} (hp : 1 < p) (hpay : CanPay p α A)
    (hY : 0 ≤ Y) (S : Set (Fin m)) :
    let l := volume.real (strip S)
    let v := height 0.157 (strip S)
    let w := endpointWeight p 1 Y
    (if 0 < l then w (l-v) else 0) +
      (if 0 < v then α*w (A*v) + (1-α)*w 0 else 0) ≤ fence S w := by
  intro l v w
  have hw : MonotoneOn w (Ici 0) :=
    endpointWeight_mono hp.le zero_le_one hY
  have hw0 (t : ℝ) (ht : 0 ≤ t) : 0 ≤ w t :=
    Real.rpow_nonneg (add_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg ht _)) hY) _
  obtain ⟨hv0, hv1⟩ := height_bounds_fence S
  change 0 ≤ v at hv0
  change v ≤ l/2 at hv1
  by_cases hl : 0 < l
  · rw [ite_eq_left hl]
    obtain ⟨g, hg0, hg, hgap⟩ := fence_gap (S := S) hl
    refine le_trans ?_ (hgap w hw hw0)
    change _ ≤ w (l+g) + (if 0 < v then w g else 0)
    by_cases hv : 0 < v
    · rw [ite_eq_left hv, ite_eq_left hv]
      rw [← add_assoc]
      exact hpay hY hv0 hv1 hg
    · rw [ite_eq_right hv, ite_eq_right hv, add_zero, add_zero]
      exact hw (show 0 ≤ l-v by linarith) (show 0 ≤ l+g by linarith) (by linarith)
  · have hv : ¬0 < v := by linarith
    rw [ite_eq_right hl, ite_eq_right hv, add_zero]
    exact fence_nonneg S hw0

end JointEntropy.Grid.Six
