import JointEntropy.PentNormalShadow
open Set Real MeasureTheory Teichmuller
open scoped Classical
noncomputable section
namespace JointEntropy.Grid.Pent
open Quart Site Ramp
variable {m : ℕ} {p L : ℝ}
variable [NeZero m]
theorem gap_moment (D J : Set (Fin m)) :
    moment J - (∫ t in strip J, len D t) ≤ extra (frac D) J + moment D - (frac D)^2/2 := by
  let L := frac D
  let g := fun t : ℝ => t-max (t-L) 0-len D t
  have hg : Continuous g := by unfold g; have := len_continuous D;fun_prop
  have hn (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : 0 ≤ g x := by
    have h := (len_bounds D hx.1.le).2
    have h' : len D x ≤ L := (len_mono D hx.2.le).trans_eq (len_one D)
    unfold g;rw [sub_nonneg,le_sub_comm];exact max_le (by linarith only [h']) (sub_nonneg.mpr h)
  have h0 := setIntegral_mono_set (show IntegrableOn g (Ioo 0 1) from hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioo hn) (Filter.Eventually.of_forall (strip_sub J))
  have hi : IntegrableOn (fun t : ℝ => t) (Ioo 0 1) := continuous_id'.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have he : Continuous (fun t : ℝ => max (t-L) 0) := by fun_prop
  have h1 : IntegrableOn (fun t : ℝ => max (t-L) 0) (Ioo 0 1) := he.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h2 : IntegrableOn (len D) (Ioo 0 1) := (len_continuous D).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have ht : (∫ t in Ioo (0:ℝ) 1,t) = 1/2 := by
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,integral_id];norm_num
  have hs : IntegrableOn (fun t : ℝ => t-max (t-L) 0) (strip J) := strip_int J (by fun_prop)
  have hs' : IntegrableOn (fun t : ℝ => t-max (t-L) 0) (Ioo 0 1) := hi.sub h1
  unfold g at h0
  rw [integral_sub hs (strip_int J (len_continuous D)),
    integral_sub (strip_int J continuous_id') (strip_int J he),integral_sub hs' h2,
    integral_sub hi h1,ht,extra_interval (frac_mem D).1 zero_le_one,
    max_eq_left (sub_nonneg.mpr (frac_mem D).2)] at h0
  unfold moment extra
  unfold L at h0
  have h3 := len_integral D;unfold moment at h3
  linarith only [h0,h3]

theorem moment_floor (D : Set (Fin m)) : frac D^2 ≤ Site.B D 1 := by
  have h := gap_moment D ∅
  rw [B_one]
  simp [moment,extra,strip] at h
  unfold moment strip;linarith only [h]

theorem plane_floor (hp : 1 < p) (I : Rows m) :
    let D := deck I
    let J := deck (col I)
    (frac D)^2+(frac (poor I))^2-frac D*frac J+sheetArea I-extra (frac D) J ≤ planePrice p I := by
  intro D J
  have h : ∀ x y, x ∈ I y ↔ y ∈ col I x := fun _ _ => Iff.rfl
  have hs := shadow_sum I (col I) h
  have hc := shadow_cap hp I (col I) h
  have hu := shadow_upper (col I) I (fun x y => (h y x).symm)
  have hr := rect_sum D J
  have hg := gap_moment D J
  unfold planePrice
  rw [B_one (deck I)]
  change shadow (col I) ≤ ∫ t in strip D, len J t at hu
  change moneyAngle p I+shadow I ≤ moment J at hc
  change _ ≤ moment D+frac D^2/2+B (poor I) 1-moneyAngle p I
  linarith only [hs,hc,hu,hr,hg,moment_floor (poor I)]

end JointEntropy.Grid.Pent
