import JointEntropy.KernelFront
import JointEntropy.KernelRank
import JointEntropy.KernelSymm
import JointEntropy.KernelTensor
import JointEntropy.KernelLaplace
import JointEntropy.GridNormalScore

/-! Finite permutation averaging replaces the random-clock lemma for
equal cells. The rectangle inequality extends first to products of
decreasing weights and then to the inverse power by a Gamma integral. -/
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid

variable {d m : ℕ}

theorem prefix_comparison (E : Set (Cell d m))
    (Q : Fin d → Set (Fin m)) (hQ : ∀ j, IsLowerSet (Q j)) :
    BoxComparison E (monoTensor (fun j => (Q j).indicator (fun _ => 1))) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun σ _ => rank_bound E Q σ
  simp_rw [weightSum_eq] at h
  rw [Finset.sum_comm, Finset.sum_comm (f := fun σ x => win (enlarged E Q x) σ x)] at h
  simp_rw [win_avg, ← Finset.mul_sum] at h
  have hp : 0 < (Fintype.card (Rank d m) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h' := le_of_mul_le_mul_left h hp
  have h'' := mul_le_mul_of_nonneg_left h'
    (show 0 ≤ ∏ j, ((Q j).ncard:ℝ) by positivity)
  simp only [Finset.mul_sum, ← Finset.prod_mul_distrib] at h''
  rw [BoxComparison, weightSum_eq, weightSum_eq]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
    (h''.trans (Finset.sum_le_sum fun x hx => ?_))
  · refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hx : x j ∈ Q j
    · have hq : ((Q j).ncard:ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr ((ncard_pos (toFinite _)).mpr ⟨x j,hx⟩)).ne'
      simp [hx,hq]
    · simp [hx]
  · rw [boxMean_tensor]
    have he : x ∈ E := E.toFinite.mem_toFinset.mp hx
    have hm (j : Fin d) : x j ∈ line E j x := by simpa [line] using he
    have hu (j : Fin d) : x j ∈ enlarged E Q x j := Or.inl (hm j)
    simp_rw [indicator_of_mem (hu _)]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
      (fun j _ => firstMean_indicator (hQ j) ⟨_,hm j⟩)

theorem kernel_disc [NeZero m] {p : ℝ} {c : Pt d} (E : Set (Cell d m))
    (hp : 1 < p) (hc : 0 ≤ c) {u : Pt d} (hu : u ∈ unit d) :
    BoxComparison E (fun x => disc p (powerSum p c (point x u))) :=
  disc_comparison (comparison_of_prefixes (prefix_comparison E)) hp hc hu

end JointEntropy.Grid

