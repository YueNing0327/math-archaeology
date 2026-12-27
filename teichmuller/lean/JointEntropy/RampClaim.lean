import JointEntropy.RampBase
import JointEntropy.RampDini
import JointEntropy.RampPlane
import JointEntropy.RampPay
import JointEntropy.RampWall

/-! Increase the common radius rather than choosing one derivative
at each switch. The exceptional set consists only of mesh endpoints
and heights of finitely many columns. -/
noncomputable section
open Set
open scoped Classical
namespace JointEntropy.Grid.Ramp
variable {m d : ℕ} [NeZero m] {p r : ℝ}

def knots (f : Cell d m → ℝ) :=
  Finset.univ.image f ∪ Finset.univ.image (fun i : Fin m => (i.val:ℝ)/m)

theorem away {f : Cell d m → ℝ} {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (he : t ∉ knots f) :
    (∃ i : Fin m, t ∈ segment i) ∧ ∀ x, f x ≠ t := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hn := mul_nonneg ht.1.le hm.le
  let i : Fin m := ⟨⌊t*m⌋₊, (Nat.floor_lt hn).mpr ((mul_lt_mul_of_pos_right ht.2 hm).trans_eq
    (one_mul _))⟩
  have h0 : (i.val:ℝ)/m ≤ t := (div_le_iff₀ hm).mpr (Nat.floor_le hn)
  have h1 : (i.val:ℝ)/m ≠ t := fun heq => he (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,heq⟩))
  exact ⟨⟨i,lt_of_le_of_ne h0 h1,(lt_div_iff₀ hm).mpr (Nat.lt_floor_add_one _)⟩,
    fun x hx => he (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ x,hx⟩))⟩

theorem step_claim (hr : 9 ≤ r) (hp : 1 < p)
    (hn : ∀ c : Pt (d+1), 0 ≤ c → NormalTest p c (midB r))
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

theorem clipped_claim (hr : 9 ≤ r) (hp : 1 < p)
    (hn : ∀ {e : ℕ} (c : Pt e), 0 ≤ c → NormalTest p c (midB r)) :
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

end JointEntropy.Grid.Ramp
