import JointEntropy.SiteLocalDefs
import JointEntropy.GridUpperCharge

/-! Original directed normal fee. On each missing open cell the tail of
the actual strip is exactly its strictly later cells. Grid endpoints are
discarded only by an a.e. equality of the integration sets. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace JointEntropy.Grid.Site
open JointEntropy.Cross

variable {m : ℕ} {p w : ℝ} {A : Set (Fin m)} {i j : Fin m}

private theorem cells_order {x y : ℝ} (h : i < j) (hx : x ∈ segment i)
    (hy : y ∈ segment j) : x < y := by
  have hs : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast Fin.lt_def.mp h
  exact (hx.2.trans_le (div_le_div_of_nonneg_right hs (Nat.cast_nonneg m))).trans hy.1

theorem missing_tail (hj : j ∉ A) (hw : w ∈ segment j) :
    tailLen (strip A) w = frac (A ∩ Ioi j) := by
  have he : strip A ∩ Ioo w 1 = strip (A ∩ Ioi j) := by
    ext y
    constructor
    · rintro ⟨hy,hy'⟩
      obtain ⟨i,hi,hyi⟩ := mem_strip.mp hy
      have hne : i ≠ j := fun e => hj (e ▸ hi)
      have hij : j < i :=
        lt_of_not_ge fun h => (cells_order (lt_of_le_of_ne h hne) hyi hw).not_ge hy'.1.le
      exact mem_strip.mpr ⟨i,⟨hi,hij⟩,hyi⟩
    · intro hy
      obtain ⟨i,⟨hi,hji⟩,hyi⟩ := mem_strip.mp hy
      exact ⟨mem_strip.mpr ⟨i,hi,hyi⟩,cells_order hji hw hyi,(segment_sub i hyi).2⟩
  rw [tailLen, he, strip_volume]

private theorem on_cell (p : ℝ) (A : Set (Fin m)) (j : Fin m) :
    EqOn ((strip A)ᶜ.indicator (fun w => ω p (tailLen (strip A) w)))
      (fun _ => atom p A j) (segment j) := by
  intro w hw
  by_cases hj : j ∈ A
  · have h : w ∉ (strip A)ᶜ := fun e => e (mem_strip.mpr ⟨j,hj,hw⟩)
    rw [indicator_of_notMem h, atom, ite_eq_left hj]
  · have h : w ∈ (strip A)ᶜ := by
      intro hstrip
      obtain ⟨i,hi,hwi⟩ := mem_strip.mp hstrip
      exact disjoint_left.mp (segment_disjoint (show i ≠ j from fun e => hj (e ▸ hi))) hwi hw
    rw [indicator_of_mem h, missing_tail hj hw, atom, ite_eq_right hj]

theorem atom_mem (hp : 1 < p) (A : Set (Fin m)) (j : Fin m) :
    atom p A j ∈ Icc (0:ℝ) 1 := by
  rw [atom]
  split
  · exact left_mem_Icc.mpr zero_le_one
  have hp0 := zero_lt_one.trans hp
  have hv := frac_mem (A ∩ Ioi j)
  have hr := sub_nonneg.mpr hv.2
  have hx := Real.rpow_le_one hr (sub_le_self (1:ℝ) hv.1) hp0.le
  have hg : 0 ≤ 1-1/p := sub_nonneg.mpr ((div_le_one hp0).mpr hp.le)
  exact ⟨mul_nonneg hg (sub_nonneg.mpr hx),
    (mul_le_of_le_one_right hg (sub_le_self _ (Real.rpow_nonneg hr p))).trans
      (sub_le_self _ (by positivity))⟩

theorem direct_angle {m : ℕ} [NeZero m] {p : ℝ} (hp : 1 < p) (A : Set (Fin m)) :
    direct p A = angle p (strip A) := by
  let f := (strip A)ᶜ.indicator (fun w => ω p (tailLen (strip A) w))
  have hu : strip (univ : Set (Fin m)) =ᵐ[volume] Ioo (0:ℝ) 1 := by
    have hfull : IsUpperSet (univ : Set (Fin m)) := fun _ _ _ _ => mem_univ _
    have hfrac : frac (univ : Set (Fin m)) = 1 := by simp [frac]
    simpa only [hfrac, sub_self] using strip_upper hfull
  have hi (j : Fin m) : IntegrableOn f (segment j) := by
    have he : EqOn f (fun _ => atom p A j) (segment j) := on_cell p A j
    refine IntegrableOn.of_bound measure_Ioo_lt_top
      (aestronglyMeasurable_const.congr (ae_restrict_of_forall_mem (segment_measurable j)
        (fun w hw => (he hw).symm))) 1 ?_
    filter_upwards [ae_restrict_mem (segment_measurable j)] with w hw
    rw [he hw, Real.norm_of_nonneg (atom_mem hp A j).1]
    exact (atom_mem hp A j).2
  have ha : angle p (strip A) = ∫ w in Ioo (0:ℝ) 1, f w :=
    (setIntegral_indicator (strip_measurable A).compl).symm
  have he : strip (univ : Set (Fin m)) = ⋃ i : Fin m, segment i := by simp [strip]
  rw [ha, ← setIntegral_congr_set hu, he, integral_iUnion_fintype segment_measurable
    (fun _ _ h => segment_disjoint h) hi, direct, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [setIntegral_congr_fun (segment_measurable j) (on_cell p A j),
    setIntegral_const, segment_length, smul_eq_mul]
  ring

theorem direct_upper {m : ℕ} [NeZero m] {p : ℝ} (hp : 1 < p) {A : Set (Fin m)}
    (h : IsUpperSet A) : direct p A = premium p A := by
  have he (j : Fin m) :
      atom p A j = Aᶜ.indicator (fun _ => ω p (frac A)) j := by
    by_cases hj : j ∈ A
    · simp [atom, hj]
    have hsub : A ⊆ Ioi j := fun i hi =>
      lt_of_not_ge fun hij => hj (h hij hi)
    simp [atom, hj, inter_eq_self_of_subset_left hsub]
  have hs : (∑ j, atom p A j) = (Aᶜ.ncard:ℝ)*ω p (frac A) := by
    simp_rw [he]
    simpa [ncard_eq_toFinset_card'] using
      Finset.sum_indicator_subset (fun _ => ω p (frac A)) (Finset.subset_univ Aᶜ.toFinset)
  rw [premium_upper hp h, direct, hs, mul_div_right_comm]
  change frac Aᶜ * ω p (frac A) = _
  rw [frac_compl, ω, kernel]
  ring

end JointEntropy.Grid.Site
end
