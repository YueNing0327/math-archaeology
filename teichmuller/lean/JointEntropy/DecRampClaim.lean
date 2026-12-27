import JointEntropy.DecNormal
import JointEntropy.DecRampDemand
import JointEntropy.DecRampCap
import JointEntropy.DecRampProject
import JointEntropy.DecRampPlane
import JointEntropy.DecRampBase

/-! Apply the dimension-free clipping argument at the ten-dimensional
tariff. All geometry, in particular the mixed rows, is unchanged. -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace JointEntropy.Grid.Dec.Ramp
open JointEntropy.Grid.Ramp hiding quote price band plane invoiceLine net prices dues demand Claim speed planeRate sliced drate scaled_dues scaled_normal wall_bound total_rate
  step_claim clipped_claim first_of_claim prices_cap base_claim demand_continuous demand_zero
  prices_one demand_eq sliced_eq demand_jet net_jet

variable {d m : ℕ} {p r t : ℝ} {c : Pt d}

private theorem boxes_integral (D : Set (Cell d m)) (ht : 0 < t) {g : Pt d → ℝ}
    (hg : IntegrableOn g (shrinkRegion D t)) :
    (∫ y in shrinkRegion D t, g y) =
      ∑ x ∈ D.toFinset, ∫ y in shrinkBox x t, g y := by
  have he : shrinkRegion D t = ⋃ x ∈ D.toFinset, shrinkBox x t := by simp [shrinkRegion]
  rw [he]
  refine integral_biUnion_finset _ (fun x _ => shrink_box_meas x t)
    (fun _ _ _ _ h => shrink_disjoint ht h) fun x hx => hg.mono_set ?_
  exact fun _ hu => mem_shrinkRegion.mpr ⟨x, Set.mem_toFinset.mp hx, hu⟩

private theorem scaled_integral (D : Set (Cell d m)) (ht : 0 < t) {g : Pt d → ℝ}
    (hg : IntegrableOn g (shrinkRegion D t)) :
    t^d * (∫ y in shrinkRegion D t, g y) =
      weightSum (fun x => ∫ y in productBox x t, g (fun j => y j/t)) D := by
  rw [boxes_integral D ht hg, weightSum_eq, Set.Finite.toFinset_eq_toFinset, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => (shrink_integral ht x g).symm

private theorem scaled_section [NeZero m] (D : Set (Cell d m)) (ht : 0 < t)
    (k : Fin d) (F : Set ℝ → ℝ)
    (hg : IntegrableOn (fun x => F (fiber (shrinkRegion D t) k x)) (shrinkRegion D t)) :
    t^d * (∫ x in shrinkRegion D t, F (fiber (shrinkRegion D t) k x)) =
      axes k t (fun x => len (line D k x) t * F (dilation t⁻¹ (cut (line D k x) t))) := by
  rw [boxes_integral D ht hg, axes_weighted D k t (fun S => F (dilation t⁻¹ (cut S t))),
    weightSum_eq, Set.Finite.toFinset_eq_toFinset, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : EqOn (fun y => F (fiber (shrinkRegion D t) k y))
      (fun _ => F (dilation t⁻¹ (cut (line D k x) t))) (shrinkBox x t) :=
    fun _ hy => congrArg F (shrink_fiber D ht k hy)
  have hmass := shrink_integral ht x (fun _ => (1:ℝ))
  simp only [setIntegral_const, smul_eq_mul, mul_one, mass_eq] at hmass
  rw [setIntegral_congr_fun (shrink_box_meas x t) he, setIntegral_const, smul_eq_mul,
    ← mul_assoc, ← hmass]

theorem scaled_dues [NeZero m] (hr : Ten.admissible r) (D : Set (Cell d m)) (ht : 0 < t) (k : Fin d) :
    t^d * (∫ x in shrinkRegion D t, unitCost (Ten.B r) (fiber (shrinkRegion D t) k x)) =
      dues r D k t :=
  scaled_section D ht k _ (Dec.invoice_eq hr (shrink_region_meas D t) (shrink_sub D ht) k).1

theorem scaled_normal [NeZero m] (hn : NormalTest p c (Ten.B r)) (hr : Ten.admissible r)
    (hp : 1 < p) (hc : 0 ≤ c) (D : Set (Cell d m)) (ht : 0 < t) :
    gMean p c * totalArea D t - normal p c D t ≤
      ∑ k, qHat p c k * dues r D k t := by
  have hsub := shrink_sub D ht
  have h := hn (shrinkRegion D t) (shrink_region_meas D t) hsub
  have hi := (unit_integrable (disc_power_continuous hp hc)).mono_set hsub
  have hg := (unit_integrable (continuous_const (y := gMean p c))).mono_set hsub
  rw [integral_sub hg hi, setIntegral_const, smul_eq_mul] at h
  have h' := mul_le_mul_of_nonneg_left h (pow_pos ht d).le
  rw [mul_sub, ← mul_assoc, scaled_area D ht, mul_comm _ (gMean p c),
    scaled_integral D ht hi, Finset.mul_sum] at h'
  simp_rw [mul_left_comm (t^d) (qHat p c _), scaled_dues hr D ht] at h'
  exact h'

section
variable {d m : ℕ} [NeZero m] {c : Pt (d+1)} {p r t : ℝ}

theorem wall_bound (hr : Ten.admissible r) (hp : 1 < p) (hc : 0 ≤ c) (ih : Claim d m p r)
    (k : Fin (d+1)) {f : Cell d m → ℝ} (hf : ∀ x, 0 ≤ f x) (ht : t ∈ Ioc (0:ℝ) 1) :
    gMean p c * bulk f t + 2*qMean p c k*(t*totalArea (active f 0) t) +
      sliced p r c k f t ≤ onWall p c k f t := by
  have hθ := tilt_mem hc k
  have hb := merged_nonneg hc k
  have hmono := merge_mono hp hc k
  have hbal := rebate_balance hθ (merge_mean hp hc k) hmono.1 hmono.2
    (merge_rebate hp hc k) (bulk_bound hf ht.1) (prices_cap hr hf ht.1.le)
    (tiling_bound (active f 0) ht.1.le)
  have h₁ := ih (merged c k) hb f hf t ⟨ht.1.le, ht.2⟩
  rw [demand_eq] at h₁
  have h₂ := scaled_pure hp hb (active f 0) ht.1
  have hmix := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hθ.2))
    (mul_le_mul_of_nonneg_left h₂ hθ.1)) (boost_pos p hc k).le
  rw [sliced_eq]
  refine hbal.trans ((le_trans (le_of_eq ?_) hmix).trans (wall_mix hp hc k hf ht.1))
  simp only [mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem total_rate (hr : Ten.admissible r) (hp : 1 < p) (hc : 0 ≤ c) (ih : Claim d m p r)
    (hn : NormalTest p c (Ten.B r)) {f : Cell (d+1) m → ℝ} (hf : ∀ x, 0 ≤ f x)
    (i : Fin m) (ht : t ∈ Ioc (0:ℝ) 1) :
    gMean p c * (totalArea (active f t) t + ∑ k, bulk (onFace f k i) t) +
      drate p r c f i t ≤ normal p c (active f t) t +
        ∑ k, onWall p c k (onFace f k i) t := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
    wall_bound hr hp hc ih k (f := onFace f k i) (fun _ => hf _) ht
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [drate, Finset.sum_add_distrib]
  linarith only [h, scaled_normal hn hr hp hc (active f t) ht.1]

end
section
variable [NeZero m]
theorem step_claim (hr : Ten.admissible r) (hp : 1 < p)
    (hn : ∀ c : Pt (d+1), 0 ≤ c → NormalTest p c (Ten.B r))
    (ih : Claim d m p r) : Claim (d+1) m p r := by
  intro c hc f hf u hu
  let F (s : ℝ) := gMean p c * bulk f s + demand p r c f s + -pay p c (active f 0) f s
  have hcont : ContinuousOn F (Icc 0 1) :=
    ((continuous_const.mul (bulk_continuous f)).continuousOn.add
      (demand_continuous p hr c hf)).add (pay_continuous hp c _ f).neg.continuousOn
  have hdec : AntitoneOn F (Icc 0 1) := by
    apply jet_mono hcont (knots f)
    intro t ht he
    obtain ⟨⟨i,hi⟩,hne⟩ := away ht he
    have hj := demand_jet (f := f) (c := c) (p := p) (r := r) hi (fun k x =>
      net_jet hp hc k hr (fun _ => hf _) hi (f := strand f k x) (by
        intro hm
        obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hm
        exact hne _ hj))
    have h₁ := jet_of_deriv ((bulk_deriv hi hne).const_mul (gMean p c))
    have h₂ := jet_of_deriv (pay_deriv hp hc hf hi hne).neg
    refine ((h₁.add hj).add h₂).mono ?_
    rw [← sub_eq_add_neg]
    exact sub_nonpos.mpr (total_rate hr hp hc ih (hn c hc) hf i ⟨ht.1,ht.2.le⟩)
  have hz := hdec (left_mem_Icc.mpr zero_le_one) hu hu.1
  dsimp only [F] at hz
  rw [bulk_zero hf, demand_zero p r c hf, pay_zero, mul_zero, neg_zero, add_zero,
    add_zero, ← sub_eq_add_neg] at hz
  exact sub_nonpos.mp hz

theorem clipped_claim (hr : Ten.admissible r) (hp : 1 < p)
    (hn : ∀ {e : ℕ} (c : Pt e), 0 ≤ c → NormalTest p c (Ten.B r)) :
    Claim d m p r := by
  induction d with
  | zero => exact base_claim hp r
  | succ d ih => exact step_claim hr hp (fun c => hn c) ih

theorem first_of_claim (h : Claim d m p r) : FirstProjection d m r p := by
  intro c hc D f hf hf1 hd
  have he : D = active f 0 := Set.ext hd
  subst D
  have hu := mul_le_mul_of_nonneg_left (h c hc f hf 1 (right_mem_Icc.mpr zero_le_one))
    (pow_nonneg (Nat.cast_nonneg m) d)
  rw [mul_add, mul_left_comm, bulk_one hf hf1, pay_one p c _ hf1, demand_eq, Finset.mul_sum] at hu
  have hmul (q x : ℝ) : (m:ℝ)^d * (q*x) = q*((m:ℝ)^d*x) := mul_left_comm _ _ _
  simp only [mul_sub, hmul, projection_one, prices_one r hf hf1] at hu
  simpa only [mul_sub] using hu

end

theorem first_projection {c : ℝ} (hg : Ten.governs c p) (hp : 1 < p)
    (d m : ℕ) [NeZero m] : FirstProjection d m c p :=
  first_of_claim (clipped_claim hg.1 hp (fun _ hc => ten_normal hg hp hc))

end JointEntropy.Grid.Dec.Ramp
