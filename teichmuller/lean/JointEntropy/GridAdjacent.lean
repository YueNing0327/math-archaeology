import JointEntropy.GridDefs
import JointEntropy.GridStrip

/-!
# Adjacent equal cells and the continuous prefix minimum

An optimizing cut is allowed *anywhere* in the interval, not only at
grid points. A cut outside the two cells gives exact cancellation.
For an internal cut the smaller and larger sets use the two outer
endpoints respectively. The omitted grid points are null, not part of
either of the open cells.
-/

noncomputable section
open MeasureTheory Set
namespace JointEntropy.Grid

variable {L M H E F P : Set ℝ} {c d : ℝ}

private def loss (X P : Set ℝ) (c d : ℝ) :=
  c * volume.real (X \ P) + d * volume.real (P \ X)

/-- Adding a fresh cell after the cut only increases the deletion term. -/
private theorem add_after (hL : L ⊆ Ioo 0 1) (hE : MeasurableSet E)
    (hs : E ⊆ Ioo 0 1) (hd : Disjoint E L) (hcut : Disjoint E P) (c d : ℝ) :
    loss (E ∪ L) P c d = loss L P c d + c * volume.real E := by
  have he : (E ∪ L) \ P = E ∪ (L \ P) := by
    have h : E \ P = E := Subset.antisymm sdiff_subset (fun _ hx => ⟨hx, disjoint_left.mp hcut hx⟩)
    rw [union_sdiff_distrib, h]
  have hp : P \ (E ∪ L) = P \ L := by
    ext x
    simp only [mem_sdiff, mem_union]
    exact ⟨fun h => ⟨h.1, fun hx => h.2 (.inr hx)⟩,
      fun h => ⟨h.1, fun hx => hx.elim (fun hy => disjoint_left.mp hcut hy h.1) h.2⟩⟩
  unfold loss
  rw [he, hp, measureReal_union' (hd.mono_right sdiff_subset) hE
    (measure_ne_top_of_subset hs measure_Ioo_lt_top.ne)
    (measure_ne_top_of_subset (sdiff_subset.trans hL) measure_Ioo_lt_top.ne)]
  ring

/-- Adding a fresh cell before the cut only reduces the insertion term. -/
private theorem add_before (hP : P ⊆ Ioo 0 1) (hE : MeasurableSet E)
    (hd : Disjoint E L) (hcut : E ⊆ P) (c d : ℝ) :
    loss L P c d = loss (E ∪ L) P c d + d * volume.real E := by
  have he : (E ∪ L) \ P = L \ P := by
    rw [union_sdiff_distrib, sdiff_eq_empty.mpr hcut, empty_union]
  have hp : P \ L = E ∪ (P \ (E ∪ L)) := by
    ext x
    simp only [mem_sdiff, mem_union]
    constructor
    · intro h
      by_cases hx : x ∈ E
      · exact .inl hx
      · exact .inr ⟨h.1, fun h' => h'.elim hx h.2⟩
    · rintro (h|h)
      · exact ⟨hcut h, disjoint_left.mp hd h⟩
      · exact ⟨h.1, fun hx => h.2 (.inr hx)⟩
  have hdis : Disjoint E (P \ (E ∪ L)) :=
    disjoint_left.mpr fun _ hx hy => hy.2 (.inl hx)
  unfold loss
  rw [he, hp, measureReal_union' hdis hE
    (measure_ne_top_of_subset (hcut.trans hP) measure_Ioo_lt_top.ne)
    (measure_ne_top_of_subset (sdiff_subset.trans hP) measure_Ioo_lt_top.ne)]
  ring

private theorem volume_ae_le {A B : Set ℝ} (hB : B ⊆ Ioo 0 1)
    (h : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ A → x ∈ B) : volume.real A ≤ volume.real B :=
  ENNReal.toReal_mono (measure_ne_top_of_subset hB measure_Ioo_lt_top.ne) (measure_mono_ae h)

/-- An internal cut: the new prefixes can match both modified cells exactly
up to their three boundary points. All other discrepancies are inherited. -/
private theorem internal_cut {p m q t : ℝ}
    (hm : 0 ≤ m) (hlo : p ≤ t) (hhi : t ≤ q) (ht : t ∈ Icc (0:ℝ) 1) (hM : M ⊆ Ioo 0 1)
    (hE : M = Ioo p m ∪ L) (hF : H = Ioo m q ∪ M)
    (hdE : Disjoint (Ioo p m) L) (hdF : Disjoint (Ioo m q) M)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    loss L (Ioo 0 p) c d + loss H (Ioo 0 q) c d ≤ 2 * loss M (Ioo 0 t) c d := by
  have hLM : L ⊆ M := by rw [hE]; exact subset_union_right
  have hMH : M ⊆ H := by rw [hF]; exact subset_union_right
  have hw {x : ℝ} (hxp : x ≠ p) (hxm : x ≠ m) (hp : p ≤ x) (hq : x < q) :
      x ∈ Ioo p m ∨ x ∈ Ioo m q := by
    rcases lt_or_gt_of_ne hxm with h|h
    · exact Or.inl ⟨lt_of_le_of_ne hp hxp.symm, h⟩
    · exact Or.inr ⟨h,hq⟩
  have hcost {X P : Set ℝ}
      (hdel : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ X \ P → x ∈ M \ Ioo 0 t)
      (hadd : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ P \ X → x ∈ Ioo 0 t \ M) :
      loss X P c d ≤ loss M (Ioo 0 t) c d :=
    add_le_add (mul_le_mul_of_nonneg_left (volume_ae_le (sdiff_subset.trans hM) hdel) hc)
      (mul_le_mul_of_nonneg_left (volume_ae_le
        (sdiff_subset.trans (Ioo_subset_Ioo_right ht.2)) hadd) hd)
  rw [two_mul]
  refine add_le_add (hcost ?_ ?_) (hcost ?_ ?_)
  · filter_upwards [volume.ae_ne p, volume.ae_ne m] with x hxp hxm hx
    refine ⟨hLM hx.1, fun h => ?_⟩
    have hp : p ≤ x := not_lt.mp fun h' => hx.2 ⟨h.1, h'⟩
    rcases hw hxp hxm hp (h.2.trans_le hhi) with he|hf
    · exact disjoint_left.mp hdE he hx.1
    · exact disjoint_left.mp hdF hf (hLM hx.1)
  · filter_upwards with x hx
    refine ⟨⟨hx.1.1, hx.1.2.trans_le hlo⟩, ?_⟩
    rw [hE]
    exact fun h => h.elim (fun he => (not_lt.mpr hx.1.2.le) he.1) hx.2
  · filter_upwards with x hx
    have hnot : ¬ x ∈ Ioo m q := fun h => hx.2 ⟨hm.trans_lt h.1, h.2⟩
    refine ⟨?_, fun h => hx.2 ⟨h.1, h.2.trans_le hhi⟩⟩
    have hxH := hx.1
    rw [hF] at hxH
    exact hxH.resolve_left hnot
  · filter_upwards [volume.ae_ne p, volume.ae_ne m] with x hxp hxm hx
    refine ⟨⟨hx.1.1, ?_⟩, fun h => hx.2 (hMH h)⟩
    by_contra! he
    rcases hw hxp hxm (hlo.trans he) hx.1.2 with h|h
    · exact hx.2 (hMH (by rw [hE]; exact .inl h))
    · exact hx.2 (by rw [hF]; exact .inl h)

private theorem fresh {m : ℕ} {i : Fin m} {A : Set (Fin m)} (hi : i ∉ A) :
    Disjoint (segment i) (strip A) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨j, hj, hseg⟩ := mem_strip.mp hy
  exact disjoint_left.mp (segment_disjoint (show i ≠ j by rintro rfl; exact hi hj)) hx hseg

/-- The adjacent 10 ↦ (00, 11) comparison, for arbitrary nonnegative
prices and no assumption that the minimum occurs at a grid point. -/
theorem grid_fee_adjacent {m : ℕ} (A : Set (Fin m)) (a b : Fin m)
    (hab : a.val+1=b.val) (ha : a ∈ A) (hb : b ∉ A)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    minFee (strip (A \ {a})) c d + minFee (strip (insert b A)) c d ≤
      2*minFee (strip A) c d := by
  let p := (a.val:ℝ)/m
  let k := (b.val:ℝ)/m
  let q := ((b.val:ℝ)+1)/m
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt a.isLt)
  have ha' : segment a = Ioo p k := by
    have he : (a.val:ℝ)+1 = b.val := by exact_mod_cast hab
    rw [segment, he]
  have hb' : segment b = Ioo k q := rfl
  have hp0 : 0 ≤ p := by unfold p; positivity
  have hk0 : 0 ≤ k := by unfold k; positivity
  have hq1 : q ≤ 1 := (div_le_one hm).mpr (by exact_mod_cast b.isLt)
  have hpk : p ≤ k :=
    div_le_div_of_nonneg_right (by exact_mod_cast (by omega : a.val ≤ b.val)) hm.le
  have hkq : k ≤ q := div_le_div_of_nonneg_right (by linarith) hm.le
  have hf := fresh (show a ∉ A \ {a} by simp)
  have hg := fresh hb
  have he : strip A = segment a ∪ strip (A \ {a}) := by
    rw [← strip_insert, show insert a (A \ {a}) = A by ext i; simp; grind]
  obtain ⟨t, ht, heq⟩ := minFee_attained (strip_measurable A) (strip_sub A) c d
  have test (B : Set (Fin m)) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
      minFee (strip B) c d ≤ loss (strip B) (Ioo 0 s) c d :=
    minFee_le (strip_measurable B) (strip_sub B) c d hs
  rw [heq]
  change _ ≤ 2 * loss (strip A) (Ioo 0 t) c d
  rcases le_total t p with h | h
  · refine (add_le_add (test _ ht) (test _ ht)).trans ?_
    have h₁ : Disjoint (segment a) (Ioo 0 t) := by
      rw [ha']
      exact disjoint_left.mpr fun _ hx hy => (hy.2.trans_le h).not_ge hx.1.le
    have h₂ : Disjoint (segment b) (Ioo 0 t) := by
      rw [hb']
      exact disjoint_left.mpr fun _ hx hy => (hy.2.trans_le (h.trans hpk)).not_ge hx.1.le
    rw [strip_insert, add_after (strip_sub A) (segment_measurable b) (segment_sub b) hg h₂,
      he, add_after (strip_sub _) (segment_measurable a) (segment_sub a) hf h₁,
      segment_length, segment_length]
    exact le_of_eq (by ring)
  rcases le_total q t with h' | h'
  · refine (add_le_add (test _ ht) (test _ ht)).trans ?_
    have h₁ : segment a ⊆ Ioo 0 t := by rw [ha']; exact Ioo_subset_Ioo hp0 (hkq.trans h')
    have h₂ : segment b ⊆ Ioo 0 t := by rw [hb']; exact Ioo_subset_Ioo hk0 h'
    have hP : Ioo (0:ℝ) t ⊆ Ioo 0 1 := Ioo_subset_Ioo_right ht.2
    have hl := add_before hP (segment_measurable a) hf h₁ c d
    have hr := add_before hP (segment_measurable b) hg h₂ c d
    rw [← he, segment_length] at hl
    rw [← strip_insert, segment_length] at hr
    linarith only [hl, hr]
  refine (add_le_add (test _ ⟨hp0, hpk.trans (hkq.trans hq1)⟩)
    (test _ ⟨hk0.trans hkq, hq1⟩)).trans ?_
  rw [ha'] at he hf
  rw [hb'] at hg
  exact internal_cut hk0 h h' ht (strip_sub A) he (strip_insert b A) hf hg hc hd

end JointEntropy.Grid
