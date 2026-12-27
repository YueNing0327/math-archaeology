import JointEntropy.NarrowRampNormal
import JointEntropy.NarrowRampDemand
import JointEntropy.NarrowRampCap
import JointEntropy.NarrowRampProject
import JointEntropy.NarrowRampPlane
import JointEntropy.NarrowRampBase

open Set
open scoped Classical
namespace JointEntropy.Grid.Narrow.Ramp
open JointEntropy.Grid.Ramp hiding quote price band plane invoiceLine net prices dues demand Claim speed planeRate sliced drate penalty scaled_dues scaled_normal wall_bound total_rate
  step_claim clipped_claim first_of_claim prices_cap base_claim demand_continuous demand_zero
  prices_one demand_eq sliced_eq demand_jet net_jet
variable {d m : ℕ} {p : ℝ} {r : Low.Tariff}
section
variable {d m : ℕ} [NeZero m] {c : Pt (d+1)} {t : ℝ}

theorem wall_bound (hp : 1 < p) (hc : 0 ≤ c) (ih : Claim d m p r)
    (k : Fin (d+1)) {f : Cell d m → ℝ} (hf : ∀ x, 0 ≤ f x) (ht : t ∈ Ioc (0:ℝ) 1) :
    gMean p c * bulk f t + 2*qMean p c k*(t*totalArea (active f 0) t) +
      sliced p r c k f t ≤ onWall p c k f t := by
  have hθ := tilt_mem hc k
  have hb := merged_nonneg hc k
  have hmono := merge_mono hp hc k
  have hbal := rebate_balance hθ (merge_mean hp hc k) hmono.1 hmono.2
    (merge_rebate hp hc k) (bulk_bound hf ht.1) (prices_cap r hf ht.1.le)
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

theorem total_rate (hp : 1 < p) (hc : 0 ≤ c) (ih : Claim d m p r)
    (hn : NormalTest p c r) {f : Cell (d+1) m → ℝ} (hf : ∀ x, 0 ≤ f x)
    (i : Fin m) (ht : t ∈ Ioc (0:ℝ) 1) :
    gMean p c * (totalArea (active f t) t + ∑ k, bulk (onFace f k i) t) +
      drate p r c f i t ≤ JointEntropy.Grid.Ramp.normal p c (active f t) t +
        ∑ k, onWall p c k (onFace f k i) t := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
    wall_bound (r := r) hp hc ih k (f := onFace f k i) (fun _ => hf _) ht
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [drate, Finset.sum_add_distrib]
  linarith only [h, scaled_normal hn hp hc (active f t) ht.1]

end
section
variable [NeZero m]
set_option maxHeartbeats 650000 in
theorem step_claim (hr : Low.Reserve r) (hp : 1 < p)
    (hn : ∀ c : Pt (d+1), 0 ≤ c → NormalTest p c r)
    (ih : Claim d m p r) : Claim (d+1) m p r := by
  intro c hc f hf u hu
  let F (s : ℝ) := gMean p c * bulk f s + demand p r c f s + -pay p c (active f 0) f s
  have hcont : ContinuousOn F (Icc 0 1) :=
    ((continuous_const.mul (bulk_continuous f)).continuousOn.add
      (demand_continuous p r c hf)).add (pay_continuous hp c _ f).neg.continuousOn
  have hdec : AntitoneOn F (Icc 0 1) := by
    apply jet_mono hcont (knots f)
    intro t ht he
    obtain ⟨⟨i,hi⟩,hne⟩ := away ht he
    have hj := demand_jet (f := f) (c := c) (p := p) (P := r) hi (fun k x =>
      net_jet hp hc k hr (fun _ => hf _) hi (f := strand f k x) (by
        intro hm
        obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hm
        exact hne _ hj))
    have h₁ := jet_of_deriv ((bulk_deriv hi hne).const_mul (gMean p c))
    have h₂ := jet_of_deriv (pay_deriv hp hc hf hi hne).neg
    refine ((h₁.add hj).add h₂).mono ?_
    rw [← sub_eq_add_neg]
    exact sub_nonpos.mpr (total_rate hp hc ih (hn c hc) hf i ⟨ht.1,ht.2.le⟩)
  have hz := hdec (left_mem_Icc.mpr zero_le_one) hu hu.1
  dsimp only [F] at hz
  rw [bulk_zero hf, demand_zero p r c hf, pay_zero, mul_zero, neg_zero, add_zero,
    add_zero, ← sub_eq_add_neg] at hz
  exact sub_nonpos.mp hz

theorem clipped_claim (hr : Low.Reserve r) (hp : 1 < p)
    (hn : ∀ {e : ℕ} (c : Pt e), 0 ≤ c → NormalTest p c r) :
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


theorem first_projection {P : Low.Tariff} (hr : Low.Reserve P)
    (hg : Low.LineTest P p) (hp : 1 < p) (d m : ℕ) [NeZero m] :
    FirstProjection d m P p :=
  first_of_claim (clipped_claim hr hp (fun _ hc => Narrow.normal hg hp hc))

end JointEntropy.Grid.Narrow.Ramp
