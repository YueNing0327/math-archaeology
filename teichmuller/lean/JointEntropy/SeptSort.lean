import JointEntropy.CompressSort

/-!
# Compression with unequal row lengths

For each label use two extremal marginals: the largest on backgrounds
inside its predecessor set and the smallest on backgrounds containing
that set. A single pair of these backgrounds is nested. Thus the weighted
hypothesis applies directly even if one or both mismatch lengths are zero.
-/

noncomputable section
namespace JointEntropy
open MeasureTheory Set
open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A paired certificate without division or sign assumptions. -/
private theorem unequal_prices (F : Finset ι → ℝ) (R : ι → ℝ → ℝ → Prop)
    (h : ∀ A B i, A ⊆ B → i ∉ B → R i (F (insert i A)-F A) (F (insert i B)-F B))
    {i : ι} {U : Finset ι} (hi : i ∉ U) :
    ∃ r : ℝ × ℝ, R i r.1 r.2 ∧ (∀ A ⊆ U, F (insert i A)-F A ≤ r.1) ∧
      ∀ B : Finset ι, U ⊆ B → i ∉ B → r.2 ≤ F (insert i B)-F B := by
  let W := Finset.univ.filter (fun A : Finset ι => A ⊆ U)
  let V := Finset.univ.filter (fun B : Finset ι => U ⊆ B ∧ i ∉ B)
  have hW : U ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl _⟩
  have hV : U ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl _, hi⟩
  obtain ⟨A, hA, hmax⟩ := W.exists_max_image (fun A => F (insert i A)-F A) ⟨U,hW⟩
  obtain ⟨B, hB, hmin⟩ := V.exists_min_image (fun B => F (insert i B)-F B) ⟨U,hV⟩
  have hAU : A ⊆ U := (Finset.mem_filter.mp hA).2
  obtain ⟨hUB, hiB⟩ := (Finset.mem_filter.mp hB).2
  exact ⟨(_, _), h A B i (hAU.trans hUB) hiB,
    fun C hC => hmax C (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩),
    fun C hC hiC => hmin C (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC, hiC⟩)⟩

private theorem unequal_bounds (F : Finset ι → ℝ) (R : ι → ℝ → ℝ → Prop) (w : ι → ℝ)
    (h : ∀ A B i, A ⊆ B → i ∉ B → R i (F (insert i A)-F A) (F (insert i B)-F B))
    (U : Finset ι) :
    ∃ c : ι → ℝ × ℝ, (∀ i ∈ U, R i (c i).1 (c i).2) ∧
      ∀ T ⊆ U, (∀ i ∈ T, ∀ j ∈ U, w i ≤ w j → j ∈ T) →
      (∀ S : Finset ι, T ⊆ S → S ⊆ U →
        F S - F T ≤ ∑ j ∈ S \ T, (c j).1) ∧
      (∀ S : Finset ι, (∑ j ∈ T \ S, (c j).2) ≤ F (S ∪ T) - F S) := by
  induction U using Finset.induction_on_min_value w with
  | empty =>
    refine ⟨fun _ => 0, by simp, ?_⟩
    intro T hT _
    have hT' := Finset.subset_empty.mp hT
    subst T
    constructor
    · intro S _ hS
      simp [Finset.subset_empty.mp hS]
    · intro S
      simp
  | insert i U hi hmin ih =>
    obtain ⟨c, hcert, hc⟩ := ih
    obtain ⟨r, hr, hsmall, hlarge⟩ := unequal_prices F R h hi
    let d (j : ι) := if j = i then r else c j
    have di : d i = r := ite_eq_left rfl
    have dc (j : ι) (hj : j ∈ U) : d j = c j :=
      ite_eq_right (fun he : j = i => hi (he ▸ hj))
    have sum_lo (S : Finset ι) (hS : S ⊆ U) :
        ∑ j ∈ S, (d j).2 = ∑ j ∈ S, (c j).2 :=
      Finset.sum_congr rfl fun j hj => by rw [dc j (hS hj)]
    have sum_hi (S : Finset ι) (hS : S ⊆ U) :
        ∑ j ∈ S, (d j).1 = ∑ j ∈ S, (c j).1 :=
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
      · intro S hS hS'
        rw [Finset.Subset.antisymm hS hS']
        simp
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
      · intro S hts hs
        by_cases his : i ∈ S
        · have hsu := Finset.subset_insert_iff.mp hs
          have ht' : T ⊆ S.erase i := by
            intro j hj
            exact Finset.mem_erase.mpr ⟨fun he => hit (he ▸ hj), hts hj⟩
          have hi' : i ∉ S.erase i \ T :=
            fun hmem => Finset.notMem_erase _ _ (Finset.sdiff_subset hmem)
          have he : S \ T = insert i (S.erase i \ T) := by
            rw [← Finset.insert_sdiff_of_notMem _ hit, Finset.insert_erase his]
          rw [he, Finset.sum_insert hi', di, sum_hi _ (Finset.sdiff_subset.trans hsu)]
          have hnew := hsmall (S.erase i) hsu
          rw [Finset.insert_erase his] at hnew
          linarith only [hnew, hup _ ht' hsu]
        · have hsu := (Finset.subset_insert_iff_of_notMem his).mp hs
          rw [sum_hi _ (Finset.sdiff_subset.trans hsu)]
          exact hup _ hts hsu
      · intro S
        rw [sum_lo _ (Finset.sdiff_subset.trans htu)]
        exact hlo S

/-- The bounds hold simultaneously at every physical coordinate, using the
same pair of marginal prices for each label. The order is that of J, not I. -/
theorem unequal_columns {I J : ι → Set ℝ} (F : Finset ι → ℝ)
    (R : ι → ℝ → ℝ → Prop)
    (h : ∀ A B i, A ⊆ B → i ∉ B → R i (F (insert i A)-F A) (F (insert i B)-F B))
    (hj : ∀ j, J j = Ioo 0 (volume.real (J j))) :
    ∃ c : ι → ℝ × ℝ, (∀ i, R i (c i).1 (c i).2) ∧
      ∀ x : ℝ, F (activeRows I x) ≤ F (activeRows J x) +
        ((∑ j ∈ activeRows (fun k => I k \ J k) x, (c j).1) -
         (∑ j ∈ activeRows (fun k => J k \ I k) x, (c j).2)) := by
  obtain ⟨c, hcert, hc⟩ := unequal_bounds F R (fun j => volume.real (J j)) h Finset.univ
  refine ⟨c, fun i => hcert i (Finset.mem_univ _), fun x => ?_⟩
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
  have hplus := hu (S ∪ T) Finset.subset_union_right (Finset.subset_univ _)
  rw [Finset.union_sdiff_right] at hplus
  have h₁ : activeRows (fun k => I k \ J k) x = S \ T := by ext j; simp [S,T]
  have h₂ : activeRows (fun k => J k \ I k) x = T \ S := by ext j; simp [S,T]
  rw [h₁, h₂]
  change F S ≤ F T + ((∑ j ∈ S \ T, (c j).1) - ∑ j ∈ T \ S, (c j).2)
  linarith only [hplus, hl S]

/-- Unequal-length pairing. Only the two mismatch sets are integrated.
There is neither a common-height normalization nor a second error charge. -/
theorem unequal_sort {I J : ι → Set ℝ} (F : Finset ι → ℝ) (b : ι → ℝ)
    (h0 : F ∅ = 0)
    (h : ∀ A B i, A ⊆ B → i ∉ B →
      volume.real (I i \ J i)*(F (insert i A)-F A) ≤
        volume.real (J i \ I i)*(F (insert i B)-F B) + b i)
    (hm : ∀ j, MeasurableSet (I j)) (hf : ∀ j, volume (I j) ≠ ⊤)
    (hj : ∀ j, J j = Ioo 0 (volume.real (J j))) :
    (∫ x, F (activeRows I x)) ≤ (∫ x, F (activeRows J x)) + ∑ j, b j := by
  let E (i : ι) := I i \ J i
  let D (i : ι) := J i \ I i
  let R (i : ι) (a c : ℝ) := volume.real (E i)*a ≤ volume.real (D i)*c + b i
  obtain ⟨c, hcert, hcol⟩ := unequal_columns (I := I) F R h hj
  have hmJ (j : ι) : MeasurableSet (J j) := by rw [hj j]; exact measurableSet_Ioo
  have hfJ (j : ι) : volume (J j) ≠ ⊤ := by rw [hj j]; exact measure_Ioo_lt_top.ne
  have hmE (j : ι) : MeasurableSet (E j) := (hm j).diff (hmJ j)
  have hmD (j : ι) : MeasurableSet (D j) := (hmJ j).diff (hm j)
  have hfE (j : ι) : volume (E j) ≠ ⊤ := measure_ne_top_of_subset sdiff_subset (hf j)
  have hfD (j : ι) : volume (D j) ≠ ⊤ := measure_ne_top_of_subset sdiff_subset (hfJ j)
  have hI := activeRows_integrable F h0 hm hf
  have hJ := activeRows_integrable F h0 hmJ hfJ
  have hu := activeRows_integrable (fun S => ∑ j ∈ S, (c j).1) (by simp) hmE hfE
  have hl := activeRows_integrable (fun S => ∑ j ∈ S, (c j).2) (by simp) hmD hfD
  refine (integral_mono hI (hJ.add (hu.sub hl)) hcol).trans ?_
  rw [integral_add' hJ (hu.sub hl), integral_sub' hu hl,
    linear_price_integral (fun j => (c j).1) hmE hfE,
    linear_price_integral (fun j => (c j).2) hmD hfD, ← Finset.sum_sub_distrib]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  exact sub_le_iff_le_add'.mpr (hcert i)

end JointEntropy
end
