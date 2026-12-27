import JointEntropy.PentWallBilling
noncomputable section
open Set MeasureTheory Function
open scoped Classical
namespace JointEntropy.Grid.PentWall
open Ramp Site
def Normal (p : ℝ) := ∀ {d : ℕ} {c : Pt d} {S : Set (Pt d)}, 0 ≤ c → MeasurableSet S → S ⊆ unit d →
    (∫ x in S, gMean p c - disc p (powerSum p c x)) ≤
      ∑ k, qHat p c k * ∫ x in unit d, PentProjection.angle p (fiber S k x)
variable {d m : ℕ} {p t : ℝ} {c : Pt d}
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


theorem normal_face [NeZero m] (hp : 1<p) (hn : Normal p) (hc : 0≤c)
    (D : Set (Cell d m)) (ht : t ∈ Ioc (0:ℝ) 1) :
    gMean p c * totalArea D t - normal p c D t ≤
      ∑ k, qHat p c k * axes k t (fun x => PentProjection.scaled p (line D k x) t) := by
  have hsub := shrink_sub D ht.1
  have h := hn hc (shrink_region_meas D t) hsub
  have hi := (unit_integrable (disc_power_continuous hp hc)).mono_set hsub
  have hg := (unit_integrable (continuous_const (y := gMean p c))).mono_set hsub
  rw [integral_sub hg hi, setIntegral_const, smul_eq_mul] at h
  have h' := mul_le_mul_of_nonneg_left h (pow_pos ht.1 d).le
  rw [mul_sub, ← mul_assoc, scaled_area D ht.1, mul_comm _ (gMean p c),
    scaled_integral D ht.1 hi, Finset.mul_sum] at h'
  simp_rw [mul_left_comm (t^d) (qHat p c _),scale_line D _ (PentProjection.angle p) ht] at h'
  simp_rw [cut_eq p _ ht.1]
  exact h'
variable [NeZero m] {c : Pt (d+1)}
theorem zero_virtual (m : ℕ) [NeZero m] (hp : 1 < p) : Virtual 0 m p := by
  intro c _ D f hf t ht
  have hg : gMean p c = 1 := by
    simp [gMean, disc, powerSum, measureReal_def, unit_volume]
  simp only [bill, hg, one_mul, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  unfold widthSum virtual weightSum
  refine le_of_eq (Finset.sum_congr rfl fun x _ => ?_)
  rw [show mass x t = 1 by simp [mass], one_mul]
  by_cases hx : x ∈ D
  · have hb : productBox x t = unit 0 := by ext y; simp [productBox, unit]
    rw [indicator_of_mem hx, hb]
    simp_rw [tab, zero_join hp c _ _ ht.1]
    simp [measureReal_def, unit_volume]
  · simp [hx, hf x hx, len,cut,strip]
def sliceBill (p : ℝ) (c : Pt (d+1)) (k : Fin (d+1))
    (D : Set (Cell d m)) (f : Fibres d m) (t : ℝ) :=
  ∑ j, (qMean p c (k.succAbove j)*proj D j t - qHat p c (k.succAbove j)*lossCost p f j t)

theorem side (hp : 1 < p) (hc : 0 ≤ c) (ih : Virtual d m p)
    (k : Fin (d+1)) {D : Set (Cell d m)} {f : Fibres d m} (hf : stands D f)
    (ht : t ∈ Ioc (0:ℝ) 1) :
    gMean p c * widthSum f t + 2*qMean p c k*(t*totalArea D t) +
      sliceBill p c k D f t ≤ realWall p c k D f t := by
  have hθ := tilt_mem hc k
  have hb := merged_nonneg hc k
  have hmono := merge_mono hp hc k
  have hbal := rebate_balance (C := fun j => proj D j t - lossCost p f j t)
    hθ (merge_mean hp hc k) hmono.1 hmono.2 (merge_rebate hp hc k) (width_le hf ht.1.le)
    (fun j => sub_le_self _ (cost_nonneg hp f j ht.1.le)) (fun j => proj_le D j ht.1.le)
  simp only [sub_sub_cancel] at hbal
  have h₁ := ih (merged c k) hb D f hf t ⟨ht.1.le,ht.2⟩
  have h₂ := flat_t hp hb D ht
  have hmix := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hθ.2))
    (mul_le_mul_of_nonneg_left h₂ hθ.1)) (boost_pos p hc k).le
  refine hbal.trans ((le_trans (le_of_eq ?_) hmix).trans (Site.mix_wall hp hc k D f ht.1))
  simp only [bill,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

theorem side_sum (hp : 1 < p) (hc : 0 ≤ c) (ih : Virtual d m p)
    {D : Set (Cell (d+1) m)} {f : Fibres (d+1) m} (hf : stands D f) (i : Fin m)
    (ht : t ∈ Ioc (0:ℝ) 1) :
    gMean p c * (∑ k, widthSum (border f k i) t) +
      (∑ k, faceValue 0 (qMean p c) k (piece D k i) t) -
      (∑ k, ∑ j, qHat p c (k.succAbove j)*lossCost p (border f k i) j t) ≤
      ∑ k, realWall p c k (piece D k i) (border f k i) t := by
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have he : stands (piece D k i) (border f k i) := fun _ h => hf _ h
  have h := side hp hc ih k he ht
  simp only [sliceBill,Finset.sum_sub_distrib] at h
  unfold faceValue value
  linarith only [h]
theorem virtual_step (hp : 1<p) (lim : Limit p) (hn : Normal p) (ih : Virtual d m p) : Virtual (d+1) m p := by
  intro c hc D f hf u hu
  let F (s : ℝ) := gMean p c * widthSum f s + value 0 (qMean p c) D s +
      -(∑ k, qHat p c k * lossCost p f k s) + -virtual p c D f s
  have hv : Continuous (value 0 (qMean p c) D) :=
    (continuous_const.mul (area_cont D)).add
      (continuous_finsetSum _ fun k _ => continuous_const.mul (proj_cont D k))
  have hcont : Continuous F :=
    (((continuous_const.mul (width_cont f)).add hv).add
      (continuous_finsetSum _ fun k _ => continuous_const.mul (cost_cont hp lim f k)).neg).add
        (virtual_cont hp c D f).neg
  have hmono : AntitoneOn F (Icc 0 1) := by
    refine jet_mono hcont.continuousOn (knots (fun _ : Cell (d+1) m => 0)) ?_
    intro t ht he
    obtain ⟨⟨i,hi⟩,_⟩ := away ht he
    have h₁ := jet_of_deriv ((width_deriv_all f hi).const_mul (gMean p c))
    have h₂ := value_jet (g := 0) (q := qMean p c) (qMean_pos p hc) D hi
    have h₃ := jet_of_deriv (cost_sum_deriv hp lim f (qHat p c) hi).neg
    have h₄ := jet_of_deriv (virtual_deriv hp hc hf hi).neg
    refine (((h₁.add h₂).add h₃).add h₄).mono ?_
    have hts : t ∈ Ioc (0:ℝ) 1 := ⟨ht.1,ht.2.le⟩
    linarith only [normal_face hp hn hc (sectionAt f i) hts,side_sum hp hc ih hf i hts]
  have h := hmono (left_mem_Icc.mpr zero_le_one) hu hu.1
  simp only [F,value,zero_mul,zero_add,proj_zero,cost_zero,virtual_zero,width_zero,
    mul_zero,Finset.sum_const_zero,neg_zero,add_zero] at h
  rw [bill,Finset.sum_sub_distrib]
  linarith only [h]

theorem original_projection (hp : 1<p) (lim : Limit p) (hn : Normal p) : Virtual d m p := by
  induction d with
  | zero => exact zero_virtual m hp
  | succ d ih => exact virtual_step hp lim hn ih
theorem rated (hp : 1<p) (lim : Limit p) (hn : Normal p) (hc : 0≤c) (k : Fin (d+1))
    {D : Set (Cell d m)} {f : Fibres d m} (hf : stands D f) :
    gMean p c * ((m:ℝ)^d * widthSum f 1) + 2*qMean p c k * seats D +
      ∑ j, (qMean p c (k.succAbove j) * position D j -
        qHat p c (k.succAbove j) * ((m:ℝ)^d * lossCost p f j 1)) ≤
    seatsPay p c k D f := by
  have h := mul_le_mul_of_nonneg_left (side hp hc (original_projection hp lim hn) k hf
    (show (1:ℝ) ∈ Ioc 0 1 by norm_num)) (pow_nonneg (Nat.cast_nonneg m) d)
  rw [wall_one, mul_add,mul_add,mul_left_comm _ (gMean p c),one_mul,
    mul_left_comm _ (2*qMean p c k), area_one,sliceBill,Finset.mul_sum] at h
  simp only [mul_sub,mul_left_comm ((m:ℝ)^d) (qMean p c _),
    mul_left_comm ((m:ℝ)^d) (qHat p c _),proj,axes_one] at h
  exact h

theorem strong_side (hp : 1<p) (lim : Limit p) (hn : Normal p) (hc : 0≤c) (k : Fin (d+1))
    (A : Set (Cell (d+1) m)) (i : Fin (d+1)) :
    gMean p c * Quart.V A + 2*qMean p c k * seats (foot A i) +
      ∑ j, (qMean p c (k.succAbove j) * position (foot A i) j -
        qHat p c (k.succAbove j) * PentProjection.angular p A i j) ≤
    seatsPay p c k (foot A i) (slices A i) := by
  have h := rated hp lim hn hc k (stands_slices A i)
  rw [width_one_slices,Quart.volume_eq] at h
  simp only [lossCost,axes_one] at h
  exact h
end JointEntropy.Grid.PentWall
