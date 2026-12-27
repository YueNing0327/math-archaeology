import JointEntropy.PentPoolPhysical

noncomputable section
open Finset Set
open scoped Classical
namespace JointEntropy.Grid.Pool
variable {m : ℕ} {A B S T : Set (Fin m)}

open MeasureTheory PentProjection
variable [NeZero m] {p : ℝ}

theorem price_le (hp : 1 < p) (A : Set (Fin m)) : price p A ≤ angle p (strip A) := by
  let f := (strip A)ᶜ.indicator (inner p (strip A))
  have hu : strip (Set.univ : Set (Fin m)) =ᵐ[volume] Set.Ioo (0:ℝ) 1 := by
    have hfull : IsUpperSet (Set.univ : Set (Fin m)) := fun _ _ _ _ => Set.mem_univ _
    have hfrac : frac (Set.univ : Set (Fin m)) = 1 := by simp [frac]
    simpa only [hfrac, sub_self] using strip_upper hfull
  have hi (j : Fin m) : IntegrableOn f (segment j) := by
    refine IntegrableOn.of_bound measure_Ioo_lt_top
      ((inner_meas p (strip_measurable A)).indicator (strip_measurable A).compl).aestronglyMeasurable 1 ?_
    filter_upwards with w
    unfold f
    by_cases h : w ∈ (strip A)ᶜ
    · rw [indicator_of_mem h]; exact inner_bound hp (strip_measurable A) w
    simp [h]
  have ha : angle p (strip A) = ∫ w in Set.Ioo (0:ℝ) 1, f w :=
    (setIntegral_indicator (strip_measurable A).compl).symm
  have he : strip (Set.univ : Set (Fin m)) = ⋃ i : Fin m, segment i := by simp [strip]
  rw [ha, ← setIntegral_congr_set hu, he, integral_iUnion_fintype segment_measurable
    (fun _ _ h => segment_disjoint h) hi,price,integral_finsetSum _ (fun i _ => item_int hp A i),sum_div]
  refine sum_le_sum fun i _ => ?_
  let G := ∫ s in Set.Ioo (0:ℝ) 1, item p A i s
  have h : G / m = ∫ _ in segment i, G := by rw [setIntegral_const,segment_length,smul_eq_mul]; ring
  rw [show (∫ s in Set.Ioo (0:ℝ) 1, item p A i s) / m = _ from h]
  refine setIntegral_mono_on (integrableOn_const (measure_ne_top_of_subset (segment_sub i)
    measure_Ioo_lt_top.ne)) (hi i) (segment_measurable i) ?_
  intro w hw
  by_cases hA : i ∈ A
  · have hw' : w ∈ strip A := mem_strip.mpr ⟨i,hA,hw⟩
    simp [G,item,chargeAt,bit,hA,f,hw']
  have hw' : w ∈ (strip A)ᶜ := by
    intro hstrip
    obtain ⟨j,hj,hwj⟩ := mem_strip.mp hstrip
    exact Set.disjoint_left.mp (segment_disjoint (show j ≠ i from fun e => hA (e ▸ hj))) hwj hw
  unfold f
  rw [indicator_of_mem hw']
  have hI := strip_measurable A
  have hin : IntegrableOn (fun s => cost s (strip A) w * density p s) (Set.Ioo (0:ℝ) 1) := by
    refine (integrable_cap hp 1).mono' (Measurable.aestronglyMeasurable (Measurable.mul
      (cost_measurable (I := fun _ : ℝ => strip A) measurable_id measurable_const
        (measurable_snd hI)) ?_)) ?_
    · change Measurable (density p); unfold density; fun_prop
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun _ hs => norm_price hp hI w hs
  exact setIntegral_mono_on (item_int hp A i) hin measurableSet_Ioo fun _ hs => item_le hp hs hA hw

end JointEntropy.Grid.Pool
