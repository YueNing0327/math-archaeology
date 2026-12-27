import JointEntropy.StablePotential
import JointEntropy.StableStationary
import JointEntropy.StableFaces
import JointEntropy.StableReprice
import JointEntropy.StableDefeat

/-! An alternative to the spanning-tree randomization in threshold.md.
Choose a potential so that *every* row has positive adjusted gain. Then
each row may be replaced separately. Restore stationarity only at the
end, by deterministic positive multipliers. -/
open MeasureTheory Set
namespace Teichmuller.Mix
variable {n : ℕ} {p : ℝ} {s v : Point n} {E : Region n}

theorem adjusted_defeat [NeZero n] (hp : 1 < p) (h : Defeat n p) :
    ∃ (a : Table n) (s v : Point n) (E : Region n), Positive a ∧ (∀ i, 0 < s i) ∧
      E.FiniteMoment ∧ ∀ i, 0 < gain a p s v E i := by
  obtain ⟨a,s,E,ha,hs,hE,hb,hg⟩ := defeat_data hp h
  have hq := scaled_positive ha p hs
  obtain ⟨v,hv⟩ := exists_potential (fun _ _ hij => marginal_pos hq hp hij) hb
    (flowPay a p s E) hg
  exact ⟨a,s,v,E,ha,hs,hE,hv⟩

theorem gain_congr {a b : Table n} (p : ℝ) (s v : Point n) (E : Region n)
    {i : Fin n} (h : a i = b i) :
    gain a p s v E i = gain b p s v E i := by
  have hw : weight (scaledTable a p s) p i = weight (scaledTable b p s) p i := by
    funext x
    simp only [weight, scaledTable, h]
  have he (j : Fin n) : edgeValue (scaledTable a p s) p i j =
      edgeValue (scaledTable b p s) p i j := by
    funext x
    simp only [edgeValue, hw, scaledTable, h]
  have h0 : weight a p i = weight b p i := by funext x; simp only [weight,h]
  simp only [gain, flowPay, motion, rowMean, marginal, edgeMean, hw, he, h0]

theorem defeat_rows [NeZero n] (hp : 1 < p) (hs : ∀ i, 0 < s i) (hE : E.FiniteMoment)
    (h : ∀ i, ∃ a : Table n, Positive a ∧ 0 < gain a p s v E i) : Defeat n p := by
  choose b hb hb' using h
  let a : Table n := fun i => b i i
  have ha : Positive a := fun i j => hb i i j
  have hg (i : Fin n) : 0 < gain a p s v E i :=
    (hb' i).trans_eq (gain_congr p s v E rfl)
  have hq := scaled_positive ha p hs
  obtain ⟨u,hu,hbal⟩ := stationary (fun _ _ hij => marginal_pos hq hp hij)
  have hbal' : InBalance (scaledTable (reprice a p u) p s) p := by
    intro i
    simp_rw [reprice_marginal ha hp hs hu]
    exact hbal i
  refine defeat_of_data hp (reprice_pos ha p hu) hs hE hbal' ?_
  have hsum := Finset.sum_pos (s := Finset.univ) (fun i _ => mul_pos (hu i) (hg i))
    Finset.univ_nonempty
  simp only [gain, mul_add, Finset.sum_add_distrib, stationary_motion_zero hbal, add_zero] at hsum
  simp_rw [reprice_pay ha hp hs hu]
  exact hsum

end Teichmuller.Mix
