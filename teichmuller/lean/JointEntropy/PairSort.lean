import JointEntropy.CompressSort

/-!
# Pairing missing and excess layers (nine-marginal.md §3)

At each step choose the *minimum* marginal among the backgrounds
containing all preceding labels but not the new label. On insertion
from a smaller background this same linear price suffices up to b i.
An insertion from a larger background pays the full linear price.
The two comparisons at the common union thus charge only S minus T.
-/

noncomputable section
namespace JointEntropy
open MeasureTheory Set
open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem paired_price (F : Finset ι → ℝ) (b : ι → ℝ)
    (h : ∀ A B i, A ⊆ B → i ∉ B →
      F (insert i A)-F A ≤ F (insert i B)-F B + b i)
    {i : ι} {U : Finset ι} (hi : i ∉ U) :
    ∃ r : ℝ, (∀ A ⊆ U, F (insert i A)-F A ≤ r+b i) ∧
      ∀ B : Finset ι, U ⊆ B → i ∉ B → r ≤ F (insert i B)-F B := by
  let V := Finset.univ.filter (fun B : Finset ι => U ⊆ B ∧ i ∉ B)
  have hU : U ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl _, hi⟩
  obtain ⟨B, hB, hmin⟩ := V.exists_min_image (fun B => F (insert i B)-F B) ⟨U,hU⟩
  obtain ⟨hUB, hiB⟩ := (Finset.mem_filter.mp hB).2
  exact ⟨_, fun A hA => h A B i (hA.trans hUB) hiB,
    fun C hC hiC => hmin C (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC, hiC⟩)⟩

/-- The lower comparison allows the starting background to extend
outside U, since shorter rows may be present there already. -/
private theorem paired_bounds (F : Finset ι → ℝ) (b w : ι → ℝ)
    (h : ∀ A B i, A ⊆ B → i ∉ B →
      F (insert i A)-F A ≤ F (insert i B)-F B + b i) (U : Finset ι) :
    ∃ c : ι → ℝ, ∀ T ⊆ U, (∀ i ∈ T, ∀ j ∈ U, w i ≤ w j → j ∈ T) →
      (∀ S : Finset ι, T ⊆ S → S ⊆ U →
        F S - F T ≤ ∑ j ∈ S \ T, (c j + b j)) ∧
      (∀ S : Finset ι, (∑ j ∈ T \ S, c j) ≤ F (S ∪ T) - F S) := by
  induction U using Finset.induction_on_min_value w with
  | empty =>
    refine ⟨fun _ => 0, ?_⟩
    intro T hT _
    have hT' := Finset.subset_empty.mp hT
    subst T
    constructor
    · intro S _ hS
      simp [Finset.subset_empty.mp hS]
    · intro S
      simp
  | insert i U hi hmin ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨r, hsmall, hlarge⟩ := paired_price F b h hi
    let d (j : ι) := if j = i then r else c j
    have di : d i = r := ite_eq_left rfl
    have dc (j : ι) (hj : j ∈ U) : d j = c j :=
      ite_eq_right (fun he : j = i => hi (he ▸ hj))
    have sum_lo (S : Finset ι) (hS : S ⊆ U) :
        ∑ j ∈ S, d j = ∑ j ∈ S, c j := Finset.sum_congr rfl fun j hj => dc j (hS hj)
    have sum_hi (S : Finset ι) (hS : S ⊆ U) :
        ∑ j ∈ S, (d j + b j) = ∑ j ∈ S, (c j + b j) :=
      Finset.sum_congr rfl fun j hj => by rw [dc j (hS hj)]
    refine ⟨d, ?_⟩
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

/-- A fixed vector c works at all heights. Equal row lengths cause no
difficulty since a packed column contains either all or none of a tie. -/
theorem paired_columns (I : ι → Set ℝ) (F : Finset ι → ℝ) (b : ι → ℝ)
    (h : ∀ A B i, A ⊆ B → i ∉ B →
      F (insert i A)-F A ≤ F (insert i B)-F B + b i) :
    ∃ c : ι → ℝ, ∀ x : ℝ, F (activeRows I x) ≤ F (activeRows (packedRows I) x) +
      ((∑ j ∈ activeRows I x, c j) - (∑ j ∈ activeRows (packedRows I) x, c j)) +
      ∑ j ∈ activeRows (fun k => I k \ packedRows I k) x, b j := by
  obtain ⟨c, hc⟩ := paired_bounds F b (fun j => volume.real (I j)) h Finset.univ
  refine ⟨c, fun x => ?_⟩
  let S := activeRows I x
  let T := activeRows (packedRows I) x
  have hp : ∀ i ∈ T, ∀ j ∈ (Finset.univ : Finset ι),
      volume.real (I i) ≤ volume.real (I j) → j ∈ T := by
    intro i hi j _ hlen
    have hx : x ∈ Ioo 0 (volume.real (I i)) := (mem_activeRows (I := packedRows I)).mp hi
    exact (mem_activeRows (I := packedRows I)).mpr ⟨hx.1, hx.2.trans_le hlen⟩
  obtain ⟨hu, hl⟩ := hc T (Finset.subset_univ _) hp
  have hplus := hu (S ∪ T) Finset.subset_union_right (Finset.subset_univ _)
  rw [Finset.union_sdiff_right, Finset.sum_add_distrib] at hplus
  have hh : activeRows (fun k => I k \ packedRows I k) x = S \ T := by
    ext j
    simp [S, T]
  rw [hh]
  change F S ≤ F T + ((∑ j ∈ S, c j) - (∑ j ∈ T, c j)) + ∑ j ∈ S \ T, b j
  rw [← Finset.sum_sdiff_sub_sum_sdiff]
  linarith only [hplus, hl S]

/-- Approximate supermodular compression with a single excess-row charge.
Nonnegativity of b is redundant (take A=B in the marginal hypothesis). -/
theorem paired_sort {I : ι → Set ℝ} (F : Finset ι → ℝ) (b : ι → ℝ)
    (h0 : F ∅ = 0) (_hb : ∀ j, 0 ≤ b j)
    (h : ∀ A B i, A ⊆ B → i ∉ B →
      F (insert i A)-F A ≤ F (insert i B)-F B + b i)
    (hm : ∀ j, MeasurableSet (I j)) (hf : ∀ j, volume (I j) ≠ ⊤) :
    (∫ x, F (activeRows I x)) ≤ (∫ x, F (activeRows (packedRows I) x)) +
      ∑ j, volume.real (I j \ packedRows I j)*b j := by
  obtain ⟨c, hc⟩ := paired_columns I F b h
  let J := packedRows I
  let E := fun j => I j \ J j
  have hmJ : ∀ j, MeasurableSet (J j) := fun _ => measurableSet_Ioo
  have hfJ : ∀ j, volume (J j) ≠ ⊤ := fun _ => measure_Ioo_lt_top.ne
  have hmE : ∀ j, MeasurableSet (E j) := fun j => (hm j).diff (hmJ j)
  have hfE : ∀ j, volume (E j) ≠ ⊤ := fun j => measure_ne_top_of_subset sdiff_subset (hf j)
  have hi := activeRows_integrable F h0 hm hf
  have hj := activeRows_integrable F h0 hmJ hfJ
  have hcI := activeRows_integrable (fun S => ∑ j ∈ S, c j) (by simp) hm hf
  have hcJ := activeRows_integrable (fun S => ∑ j ∈ S, c j) (by simp) hmJ hfJ
  have hbE := activeRows_integrable (fun S => ∑ j ∈ S, b j) (by simp) hmE hfE
  refine (integral_mono hi ((hj.add (hcI.sub hcJ)).add hbE) hc).trans_eq ?_
  rw [integral_add' (hj.add (hcI.sub hcJ)) hbE, integral_add' hj (hcI.sub hcJ),
    integral_sub' hcI hcJ, linear_price_integral c hm hf, linear_price_integral c hmJ hfJ,
    linear_price_integral b hmE hfE]
  simp only [J, E, packedRows_length, sub_self, add_zero]

end JointEntropy
end
