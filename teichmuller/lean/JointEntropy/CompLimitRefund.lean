import JointEntropy.CompPhi

/-! The compensation term is continuous along valid profiles, even when
the limiting row disappears and its normalized displacement need not converge. -/

open Filter Set
open scoped Topology
namespace JointEntropy.Comp

theorem refund_limit {l d : ℕ → ℝ} {L D : ℝ}
    (hl : Tendsto l atTop (𝓝 L)) (hd : Tendsto d atTop (𝓝 D))
    (hn : ∀ n, 0 ≤ l n) (hv : ∀ n, Valid (l n) (d n)) :
    Tendsto (fun n => refund (l n) (d n)) atTop (𝓝 (refund L D)) := by
  rcases eq_or_ne L 0 with hL | hL
  · subst L
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := Real.log 2)).exists_bound_of_continuousOn
      phi_continuous.continuousOn
    have hratio (n : ℕ) : d n / l n ∈ Icc 0 (Real.log 2) := by
      refine ⟨div_nonneg (hv n).1 (hn n), ?_⟩
      rcases (hn n).eq_or_lt with h | h
      · rw [← h, div_zero]
        exact Real.log_nonneg (by norm_num)
      · exact (div_le_iff₀ h).mpr (hv n).2
    have hb (n : ℕ) : |refund (l n) (d n)| ≤ l n * C := by
      rw [refund, abs_mul, abs_of_nonneg (hn n)]
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hC _ (hratio n)) (hn n)
    have hu := hl.mul_const C
    rw [zero_mul] at hu
    have hd' := hu.neg
    rw [neg_zero] at hd'
    rw [show refund 0 D = 0 by simp [refund]]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hd' hu
      (fun n => (abs_le.mp (hb n)).1) (fun n => (abs_le.mp (hb n)).2)
  · exact hl.mul (phi_continuous.continuousAt.tendsto.comp (hd.div hl hL))

end JointEntropy.Comp
