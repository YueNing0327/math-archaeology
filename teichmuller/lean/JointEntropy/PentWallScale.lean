import JointEntropy.PentProjectionDiscount
import JointEntropy.SiteRated
noncomputable section
open Set MeasureTheory Filter
open scoped Classical Topology
namespace JointEntropy.Grid.PentWall
open Ramp Site MinAxis
open PentProjection (cost density)
local notation "discAngle" => PentProjection.angle
local notation "discScaled" => PentProjection.scaled
local notation "discTax" => PentProjection.tax
variable {m : ℕ} {p t : ℝ}
def Limit (p : ℝ) := ∀ {A : ℕ → Set ℝ} {I : Set ℝ},
    (∀ n, MeasurableSet (A n)) → (∀ n, A n ⊆ Ioo 0 1) → MeasurableSet I →
    (∀ᵐ y : ℝ, ∀ᶠ n in atTop, y ∈ A n ↔ y ∈ I) →
    Tendsto (fun n => discAngle p (A n)) atTop (𝓝 (discAngle p I))
theorem restrict_angle (p : ℝ) (A : Set ℝ) (hm : MeasurableSet A) :
    discAngle p (A ∩ Ioo 0 1) = discAngle p A := by
  have he : Ioo (0:ℝ) 1 \ (A ∩ Ioo 0 1) = Ioo 0 1 \ A := by ext; simp only [Set.mem_sdiff,mem_inter_iff];tauto
  rw [PentProjection.angle,PentProjection.angle,he]
  refine setIntegral_congr_fun (measurableSet_Ioo.diff hm) ?_
  intro u hu
  have hx : A ∩ Ioo 0 1 ∩ Ioo u 1 = A ∩ Ioo u 1 := by
    rw [inter_assoc,inter_eq_self_of_subset_right (Ioo_subset_Ioo_left hu.1.1.le)]
  simp only [cost,hx]
theorem cut_eq (p : ℝ) (A : Set (Fin m)) (ht : 0 < t) :
    discScaled p A t = t * discAngle p (dilation t⁻¹ (cut A t)) := by
  have he : dilation t⁻¹ (cut A t) = stretch t A ∩ Ioo 0 1 := by
    ext x
    simp only [stretch,dilation,cut,mem_ofPred_eq,mem_inter_iff,mem_Ioo,div_inv_eq_mul,
      mul_pos_iff_of_pos_right ht, mul_lt_iff_lt_one_left ht]
  rw [he,restrict_angle _ _ (stretch_meas _ _)];rfl
private theorem eventual_interval {x a b : ℝ} {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 x))
    (ha : x ≠ a) (hb : x ≠ b) : ∀ᶠ n in atTop, v n ∈ Ioo a b ↔ x ∈ Ioo a b := by
  rcases lt_or_gt_of_ne ha with h|h
  · filter_upwards [hv.eventually (gt_mem_nhds h)] with n hn
    simp only [mem_Ioo]; grind
  rcases lt_or_gt_of_ne hb with k|k
  · filter_upwards [hv.eventually (Ioo_mem_nhds h k)] with n hn
    exact iff_of_true hn ⟨h,k⟩
  filter_upwards [hv.eventually (lt_mem_nhds k)] with n hn
  simp only [mem_Ioo]; grind
theorem scaled_cont (hp : 1 < p) (lim : Limit p) (A : Set (Fin m)) :
    ContinuousOn (discScaled p A) (Ici 0) := by
  intro t ht
  rcases (mem_Ici.mp ht).eq_or_lt with he|ht0
  · subst t
    have h := Site.scaled_cont hp A 0 (mem_Ici.mpr le_rfl)
    change Tendsto _ _ _ at h ⊢
    rw [show discScaled p A 0 = 0 by simp [PentProjection.scaled]]
    rw [show Site.scaled p A 0 = 0 by simp [Site.scaled]] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (eventually_mem_nhdsWithin.mono fun _ hu => PentProjection.scaled_nonneg hp A hu)
      (eventually_mem_nhdsWithin.mono fun _ hu => PentProjection.scaled_le hp A hu)
  apply ContinuousAt.continuousWithinAt
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro v hv
  let R (u : ℝ) := stretch u A ∩ Ioo 0 1
  have hm (u) : MeasurableSet (R u) := (stretch_meas u A).inter measurableSet_Ioo
  have he : ∀ᵐ y : ℝ, ∀ᶠ n in atTop, y ∈ R (v n) ↔ y ∈ R t := by
    have h1 (i : Fin m) : ∀ᵐ y : ℝ, ∀ᶠ n in atTop, y * v n ∈ segment i ↔ y*t ∈ segment i := by
      filter_upwards [volume.ae_ne ((i.val:ℝ)/m/t),volume.ae_ne (((i.val:ℝ)+1)/m/t)] with y hy hz
      exact eventual_interval (hv.const_mul y) (fun h => hy ((eq_div_iff ht0.ne').mpr h))
        (fun h => hz ((eq_div_iff ht0.ne').mpr h))
    filter_upwards [ae_all_iff.mpr h1] with y hy
    filter_upwards [eventually_all.mpr hy] with n hn
    simp only [R,stretch,dilation,mem_inter_iff,mem_ofPred_eq,div_inv_eq_mul,mem_strip,hn]
  have hl := lim (fun n => hm (v n)) (fun _ => inter_subset_right) (hm t) he
  simpa only [R,restrict_angle _ _ (stretch_meas _ _),PentProjection.scaled,Function.comp_def] using hv.mul hl
end JointEntropy.Grid.PentWall
