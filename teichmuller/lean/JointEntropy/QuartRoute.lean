import JointEntropy.QuartPotential

/-! The balanced part of the three free rows is tested on A. Only the
remainder is tested on C. The pivot has no remaining internal outflow. -/
open Set Teichmuller
namespace JointEntropy.Grid.Quart

def Local (A : Table 3) : Prop :=
  (∀ i, A i i = 0) ∧ (∀ i j, i≠j → 0 ≤ A i j + A j i) ∧
    (∀ i j k, i≠j → j≠k → k≠i → 0 ≤ A i j + A j k + A k i)
def Links (C : Table 3) (N D E : Pt 3) : Prop :=
  (∀ i, C i i = 0) ∧ (∀ i j, i≠j → 0 ≤ C i j + C j i) ∧
    (∀ i j, i≠j → N i ≤ C i j + D j) ∧
    (∀ i j, i≠j → D i ≤ C i j + E j) ∧
    (∀ i, N i ≤ E i) ∧ (∀ i, D i ≤ E i)

variable {Q A C : Table 3} {X Y N D E W : Pt 3}

private theorem motion (Q : Table 3) (u : Pt 3)
    (hb : ∀ i, Y i + (∑ j, Q i j) = X i + ∑ j, Q j i) :
    (∑ i, Mix.motion Q u i) = ∑ i, (Y i-X i)*u i := by
  simp only [Mix.motion,mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => Q i j * u j), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul,← Finset.sum_mul]
  linarith only [congrArg (fun t => t*u i) (hb i)]

theorem route (hq : ∀ i j, i≠j → 0 < Q i j)
    (hz : ∀ i, Q i i = 0) (hx : ∀ i, 0 ≤ X i) (hy : ∀ i, 0 ≤ Y i)
    (hb : ∀ i, Y i + (∑ j, Q i j) = X i + ∑ j, Q j i)
    (ha : Local A) (hc : Links C N D E)
    (ha' : ∀ i, ∑ j, Q i j * A i j ≤ W i)
    (hc' : ∀ i, ∑ j, Q i j * C i j ≤ W i) :
    (∑ i, X i*N i) ≤ ∑ i, (Y i*E i + W i) := by
  obtain ⟨r,k,hr,hk,he⟩ := drain Q hq
  obtain ⟨u,hu⟩ := internal A ha.1 ha.2.1 ha.2.2
  obtain ⟨hd,hp,h₁,h₂,h₃,h₄⟩ := hc
  obtain ⟨v,hv,ht⟩ := sink k C N D E hd hp h₁ h₂ h₃ h₄
  have h0 (i j) : 0 ≤ Q i j := by
    by_cases h : i = j
    · subst j; exact (hz i).ge
    exact (hq i j h).le
  have hcost (i) : -(Mix.motion Q v i) + r i * Mix.motion Q v i -
      r i * Mix.motion Q u i ≤ W i := by
    have bound (a : Pt 3) (B : Table 3) (h : ∀ j, a i ≤ B i j + a j)
        (hr : ∑ j, Q i j * B i j ≤ W i) : -Mix.motion Q a i ≤ W i := by
      refine le_trans ?_ hr
      rw [Mix.motion,← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith only [h j]) (h0 i j)
    have hA := bound u A (hu i) (ha' i)
    by_cases h : k=i
    · subst i; simpa [hk] using hA
    have hC := bound v C (fun j => ht i j h) (hc' i)
    linarith only [mul_le_mul_of_nonneg_left hA (hr i).1,
      mul_le_mul_of_nonneg_left hC (sub_nonneg.mpr (hr i).2)]
  have hn := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcost i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    Mix.stationary_motion_zero he u, Mix.stationary_motion_zero he v, motion Q v hb] at hn
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => add_le_add (mul_le_mul_of_nonneg_left (hv i).1 (hx i))
      (mul_le_mul_of_nonneg_left (hv i).2 (hy i)))
  simp only [sub_mul, Finset.sum_add_distrib,Finset.sum_sub_distrib] at hn hsum ⊢
  linarith only [hn,hsum]

end JointEntropy.Grid.Quart
