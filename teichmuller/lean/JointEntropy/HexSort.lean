import JointEntropy.CompressSort

/-! Six-small §2: go from the packed column T to S ∩ T by deleting
first, then from S ∩ T to the original column S by inserting. Every
insertion is charged against this same S, never against a larger union. -/

noncomputable section
namespace JointEntropy
open MeasureTheory Set
open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Maximize the net insertion margin jointly over the smaller
background and the original column. -/
private theorem charged_prices (F : Finset ι → ℝ) (c : Finset ι → ι → ℝ)
    (good : Finset ι) (R : ι → ℝ → ℝ → Prop)
    (h : ∀ A B S i, A ⊆ B → i ∉ B → insert i A ⊆ S → Disjoint (S \ A) good →
      R i (F (insert i A)-F A-c S i) (F (insert i B)-F B))
    (hg : ∀ i ∈ good, ∀ z, R i 0 z)
    {i : ι} {U : Finset ι} (hi : i ∉ U) :
    ∃ r : ℝ × ℝ, R i r.1 r.2 ∧
      (∀ A S, A ⊆ U → insert i A ⊆ S → Disjoint (S \ A) good →
        F (insert i A)-F A-c S i ≤ r.1) ∧
      ∀ B : Finset ι, U ⊆ B → i ∉ B → r.2 ≤ F (insert i B)-F B := by
  let V := Finset.univ.filter (fun B : Finset ι => U ⊆ B ∧ i ∉ B)
  have hV : U ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl _, hi⟩
  obtain ⟨B, hB, hmin⟩ := V.exists_min_image (fun B => F (insert i B)-F B) ⟨U,hV⟩
  obtain ⟨hUB, hiB⟩ := (Finset.mem_filter.mp hB).2
  have hlarge (C : Finset ι) (hC : U ⊆ C) (hiC : i ∉ C) :=
    hmin C (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC, hiC⟩)
  by_cases hgood : i ∈ good
  · refine ⟨(0, F (insert i B)-F B), hg i hgood _, ?_, hlarge⟩
    intro A S ha hs hd
    exact (Finset.disjoint_left.mp hd
      (Finset.mem_sdiff.mpr ⟨hs (Finset.mem_insert_self _ _), fun h => hi (ha h)⟩) hgood).elim
  let W := Finset.univ.filter (fun p : Finset ι × Finset ι =>
    p.1 ⊆ U ∧ insert i p.1 ⊆ p.2 ∧ Disjoint (p.2 \ p.1) good)
  have hW : (∅, {i}) ∈ W := by simp [W, hgood]
  obtain ⟨⟨A, S⟩, hAS, hmax⟩ := W.exists_max_image
    (fun p => F (insert i p.1)-F p.1-c p.2 i) ⟨_,hW⟩
  obtain ⟨ha, hs, hd⟩ := (Finset.mem_filter.mp hAS).2
  exact ⟨(_, _), h A B S i (ha.trans hUB) hiB hs hd,
    fun A' S' ha' hs' hd' =>
      hmax (A', S') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha', hs', hd'⟩), hlarge⟩

/-- The original column S is fixed while X grows from X ∩ T to X. -/
private theorem charged_bounds (F : Finset ι → ℝ) (c : Finset ι → ι → ℝ)
    (good : Finset ι) (R : ι → ℝ → ℝ → Prop) (w : ι → ℝ)
    (h : ∀ A B S i, A ⊆ B → i ∉ B → insert i A ⊆ S → Disjoint (S \ A) good →
      R i (F (insert i A)-F A-c S i) (F (insert i B)-F B))
    (hg : ∀ i ∈ good, ∀ z, R i 0 z) (U : Finset ι) :
    ∃ r : ι → ℝ × ℝ, (∀ i ∈ U, R i (r i).1 (r i).2) ∧
      ∀ T ⊆ U, (∀ i ∈ T, ∀ j ∈ U, w i ≤ w j → j ∈ T) →
      (∀ X S : Finset ι, X ⊆ U → X ⊆ S → Disjoint (S \ (X ∩ T)) good →
        F X - F (X ∩ T) ≤ (∑ j ∈ X \ T, (r j).1) + ∑ j ∈ X \ T, c S j) ∧
      (∀ X : Finset ι, (∑ j ∈ T \ X, (r j).2) ≤ F (X ∪ T) - F X) := by
  induction U using Finset.induction_on_min_value w with
  | empty =>
    refine ⟨fun _ => 0, by simp, ?_⟩
    intro T hT _
    have hT' := Finset.subset_empty.mp hT
    subst T
    constructor
    · intro S _ hS _ _
      simp [Finset.subset_empty.mp hS]
    · intro S
      simp
  | insert i U hi hmin ih =>
    obtain ⟨r₀, hcert, hc⟩ := ih
    obtain ⟨r, hr, hsmall, hlarge⟩ := charged_prices F c good R h hg hi
    let d (j : ι) := if j = i then r else r₀ j
    have di : d i = r := ite_eq_left rfl
    have dc (j : ι) (hj : j ∈ U) : d j = r₀ j :=
      ite_eq_right (fun he : j = i => hi (he ▸ hj))
    have sum_lo (S : Finset ι) (hS : S ⊆ U) :
        ∑ j ∈ S, (d j).2 = ∑ j ∈ S, (r₀ j).2 :=
      Finset.sum_congr rfl fun j hj => by rw [dc j (hS hj)]
    have sum_hi (S : Finset ι) (hS : S ⊆ U) :
        ∑ j ∈ S, (d j).1 = ∑ j ∈ S, (r₀ j).1 :=
      Finset.sum_congr rfl fun j hj => by rw [dc j (hS hj)]
    refine ⟨d, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hmem
      · rw [di]
        exact hr
      rw [dc j hmem]
      exact hcert j hmem
    intro T hT hprefix
    by_cases hit : i ∈ T
    · have hfull : T = insert i U := by
        refine Finset.Subset.antisymm hT ?_
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hu
        · exact hit
        exact hprefix i hit j hj (hmin j hu)
      subst T
      constructor
      · intro X S hX _ _
        have he : X \ insert i U = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hX
        simp [Finset.inter_eq_left.mpr hX, he]
      · intro S
        have hold := (hc U (Finset.Subset.refl _) (fun _ _ _ hj _ => hj)).2 S
        have hsub : U \ S ⊆ U := Finset.sdiff_subset
        rw [Finset.union_insert]
        by_cases his : i ∈ S
        · rw [Finset.insert_sdiff_of_mem _ his, sum_lo _ hsub,
            Finset.insert_eq_of_mem (Finset.mem_union_left U his)]
          exact hold
        have hi' : i ∉ S ∪ U := by simp [his, hi]
        have hi'' : i ∉ U \ S := fun hmem => hi (hsub hmem)
        rw [Finset.insert_sdiff_of_notMem _ his, Finset.sum_insert hi'', di, sum_lo _ hsub]
        linarith only [hold, hlarge _ Finset.subset_union_right hi']
    · have htu := (Finset.subset_insert_iff_of_notMem hit).mp hT
      obtain ⟨hup, hlo⟩ := hc T htu
        (fun a ha j hj hw => hprefix a ha j (Finset.mem_insert_of_mem hj) hw)
      constructor
      · intro X S hx hxs hd
        by_cases hix : i ∈ X
        · have hxu := Finset.subset_insert_iff.mp hx
          have he : X.erase i ∩ T = X ∩ T := by
            ext j
            by_cases he : j = i <;> simp [he, hit]
          have hkeep : X ∩ T ⊆ X.erase i := by
            rw [← he]
            exact Finset.inter_subset_left
          have hdis := hd.mono_left (Finset.sdiff_subset_sdiff (Finset.Subset.refl S) hkeep)
          have hnew := hsmall (X.erase i) S hxu (by rw [Finset.insert_erase hix]; exact hxs) hdis
          have hold := hup (X.erase i) S hxu ((Finset.erase_subset i X).trans hxs) (by rw [he]; exact hd)
          rw [Finset.insert_erase hix] at hnew
          rw [he] at hold
          have hi' : i ∉ X.erase i \ T :=
            fun hmem => Finset.notMem_erase _ _ (Finset.sdiff_subset hmem)
          have he' : X \ T = insert i (X.erase i \ T) := by
            rw [← Finset.insert_sdiff_of_notMem _ hit, Finset.insert_erase hix]
          rw [he', Finset.sum_insert hi', Finset.sum_insert hi', di,
            sum_hi _ (Finset.sdiff_subset.trans hxu)]
          linarith only [hnew, hold]
        · have hxu := (Finset.subset_insert_iff_of_notMem hix).mp hx
          rw [sum_hi _ (Finset.sdiff_subset.trans hxu)]
          exact hup X S hxu hxs hd
      · intro S
        rw [sum_lo _ (Finset.sdiff_subset.trans htu)]
        exact hlo S

/-- Compare each actual column with its corresponding prefix. -/
private theorem charged_columns {I J : ι → Set ℝ} (F G : Finset ι → ℝ)
    (c : Finset ι → ι → ℝ) (good : Finset ι) (R : ι → ℝ → ℝ → Prop)
    (hs : ∀ S T, Disjoint (S \ T) good → (∑ i ∈ S \ T, c S i) ≤ G S)
    (h : ∀ A B S i, A ⊆ B → i ∉ B → insert i A ⊆ S → Disjoint (S \ A) good →
      R i (F (insert i A)-F A-c S i) (F (insert i B)-F B))
    (hg : ∀ i ∈ good, ∀ z, R i 0 z) (hgood : ∀ i ∈ good, I i =ᵐ[volume] J i)
    (hj : ∀ j, J j = Ioo 0 (volume.real (J j))) :
    ∃ r : ι → ℝ × ℝ, (∀ i, R i (r i).1 (r i).2) ∧
      ∀ᵐ x ∂volume, F (activeRows I x) ≤ F (activeRows J x) +
        ((∑ j ∈ activeRows (fun k => I k \ J k) x, (r j).1) -
         (∑ j ∈ activeRows (fun k => J k \ I k) x, (r j).2)) + G (activeRows I x) := by
  obtain ⟨r, hcert, hc⟩ := charged_bounds F c good R (fun j => volume.real (J j)) h hg Finset.univ
  refine ⟨r, fun i => hcert i (Finset.mem_univ _), ?_⟩
  have hall : ∀ᵐ x ∂volume, ∀ i ∈ good, x ∈ I i → x ∈ J i := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun hi => ?_
    filter_upwards [hgood i hi] with x hx using fun hy => hx.mp hy
  filter_upwards [hall] with x hx
  let S := activeRows I x
  let T := activeRows J x
  have hp : ∀ i ∈ T, ∀ j ∈ (Finset.univ : Finset ι),
      volume.real (J i) ≤ volume.real (J j) → j ∈ T := by
    intro i hi j _ hlen
    have hx : x ∈ J i := (mem_activeRows (I := J)).mp hi
    rw [hj i] at hx
    apply (mem_activeRows (I := J)).mpr
    rw [hj j]
    exact ⟨hx.1, hx.2.trans_le hlen⟩
  obtain ⟨hu, hl⟩ := hc T (Finset.subset_univ _) hp
  have hd : Disjoint (S \ T) good := by
    refine Finset.disjoint_left.mpr fun i hi hgood' => ?_
    obtain ⟨hS,hT⟩ := Finset.mem_sdiff.mp hi
    exact hT (mem_activeRows.mpr (hx i hgood' (mem_activeRows.mp hS)))
  have hplus := hu S S (Finset.subset_univ _) (Finset.Subset.refl _)
    (by rw [Finset.sdiff_inter_self_left]; exact hd)
  have hminus := hl (S ∩ T)
  rw [Finset.sdiff_inter_self_right, Finset.union_eq_right.mpr Finset.inter_subset_right] at hminus
  have h₁ : activeRows (fun k => I k \ J k) x = S \ T := by ext j; simp [S,T]
  have h₂ : activeRows (fun k => J k \ I k) x = T \ S := by ext j; simp [S,T]
  rw [h₁, h₂]
  change F S ≤ F T + ((∑ j ∈ S \ T, (r j).1) - ∑ j ∈ T \ S, (r j).2) + G S
  linarith only [hplus, hminus, hs S T hd]

/-- Charge only the excess rows of each original column, then integrate.
The good rows coincide almost everywhere and have a nonnegative budget;
no marginal inequality is imposed on them. -/
theorem charged_sort {I J : ι → Set ℝ} (F G : Finset ι → ℝ) (b : ι → ℝ)
    (c : Finset ι → ι → ℝ) (good : Finset ι) (h0 : F ∅ = 0) (hg : G ∅ = 0)
    (hs : ∀ S T, Disjoint (S \ T) good → (∑ i ∈ S \ T, c S i) ≤ G S)
    (h : ∀ A B S i, A ⊆ B → i ∉ B → insert i A ⊆ S → Disjoint (S \ A) good →
      volume.real (I i \ J i)*(F (insert i A)-F A-c S i) ≤
        volume.real (J i \ I i)*(F (insert i B)-F B) + b i)
    (hgood : ∀ i ∈ good, I i =ᵐ[volume] J i) (hb : ∀ i ∈ good, 0 ≤ b i)
    (hm : ∀ j, MeasurableSet (I j)) (hf : ∀ j, volume (I j) ≠ ⊤)
    (hj : ∀ j, J j = Ioo 0 (volume.real (J j))) :
    (∫ x, F (activeRows I x)) ≤ (∫ x, F (activeRows J x)) + (∑ j, b j) +
      ∫ x, G (activeRows I x) := by
  let E (i : ι) := I i \ J i
  let D (i : ι) := J i \ I i
  let R (i : ι) (a z : ℝ) := volume.real (E i)*a ≤ volume.real (D i)*z + b i
  have hzero (i : ι) (hi : i ∈ good) (z : ℝ) : R i 0 z := by
    have hd : volume.real (D i) = 0 := by
      unfold D
      rw [measureReal_def, (ae_eq_set.mp (hgood i hi)).2, ENNReal.toReal_zero]
    simp only [R, hd, mul_zero, zero_mul, zero_add]
    exact hb i hi
  obtain ⟨r, hcert, hcol⟩ := charged_columns (I := I) F G c good R hs h hzero hgood hj
  have hmJ (j : ι) : MeasurableSet (J j) := by rw [hj j]; exact measurableSet_Ioo
  have hfJ (j : ι) : volume (J j) ≠ ⊤ := by rw [hj j]; exact measure_Ioo_lt_top.ne
  have hmE (j : ι) : MeasurableSet (E j) := (hm j).diff (hmJ j)
  have hmD (j : ι) : MeasurableSet (D j) := (hmJ j).diff (hm j)
  have hfE (j : ι) : volume (E j) ≠ ⊤ := measure_ne_top_of_subset sdiff_subset (hf j)
  have hfD (j : ι) : volume (D j) ≠ ⊤ := measure_ne_top_of_subset sdiff_subset (hfJ j)
  have hI := activeRows_integrable F h0 hm hf
  have hJ := activeRows_integrable F h0 hmJ hfJ
  have hu := activeRows_integrable (fun S => ∑ j ∈ S, (r j).1) (by simp) hmE hfE
  have hl := activeRows_integrable (fun S => ∑ j ∈ S, (r j).2) (by simp) hmD hfD
  have hG := activeRows_integrable G hg hm hf
  refine (integral_mono_ae hI ((hJ.add (hu.sub hl)).add hG) hcol).trans ?_
  rw [integral_add' (hJ.add (hu.sub hl)) hG, integral_add' hJ (hu.sub hl), integral_sub' hu hl,
    linear_price_integral (fun j => (r j).1) hmE hfE,
    linear_price_integral (fun j => (r j).2) hmD hfD, ← Finset.sum_sub_distrib]
  refine add_le_add (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)) le_rfl
  exact sub_le_iff_le_add'.mpr (hcert i)

end JointEntropy
end
