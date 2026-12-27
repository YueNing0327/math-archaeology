import JointEntropy.BestBox
import JointEntropy.Upper
import JointEntropy.Continuity

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Teichmuller

variable {n : ℕ}

private theorem width_coeff_le {a p : ℝ} (ha : 0 < a) (hp : 1 ≤ p) :
    min a 1 ≤ a ^ (1 / p) := by
  rcases le_total a 1 with h | h
  · have hq : 1 / p ≤ 1 := by simpa using one_div_le_one_div_of_le zero_lt_one hp
    exact (min_le_left _ _).trans
      ((Real.rpow_one a).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge ha h hq))
  · exact (min_le_right _ _).trans
      (Real.one_le_rpow h (div_nonneg zero_le_one (zero_le_one.trans hp)))

variable [NeZero n] {a : Table n} {p : ℝ}

private theorem normalized_winner (ha : Positive a) (hp : 1 ≤ p)
    (hw : BoxWins n p) :
    ∃ s : Point n, (∀ i, 0 < s i) ∧ s 0 = 1 ∧
      boxObjective a p s ≤ boxObjective a p 1 ∧
      ∀ E : Region n, ENNReal.ofReal (boxObjective a p s) ≤ cost a p E := by
  obtain ⟨s, hs, hs0, B, _, _, hB, hbest⟩ := best_box_centered ha hp
  obtain ⟨C, hC, hwin⟩ := hw a ha
  have hwin' : ∀ E : Region n, ENNReal.ofReal (boxObjective a p s) ≤ cost a p E :=
    fun E => hB.symm.le.trans ((hbest C hC).trans (hwin E))
  refine ⟨s, hs, hs0, ?_, hwin'⟩
  have hunit (i : Fin n) : (-(1 : Point n)) i < (1 : Point n) i := by norm_num
  have hbound := hwin' (boxRegion (-1) 1 hunit)
  rw [centered_box_cost ha.nonneg hp (by simp) hunit] at hbound
  have hu : 0 ≤ boxObjective a p 1 := by
    refine le_trans ?_ (boxObjective_ratio ha.nonneg hp (by simp) 0 0)
    simp only [Pi.one_apply]
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (ha 0 0).le _) zero_le_one) (by norm_num)
  exact (ENNReal.ofReal_le_ofReal_iff hu).mp hbound

/-- One compact set works for every exponent p ≥ 1, once the objective is
bounded above. The lower edge stays strictly positive in every coordinate. -/
theorem normalized_box_sublevel (ha : Positive a) {C : ℝ} (hC : 0 < C) :
    ∃ K : Set (Point n), IsCompact K ∧ (∀ s ∈ K, ∀ i, 0 < s i) ∧
      ∀ q : ℝ, 1 ≤ q → ∀ s : Point n, (∀ i, 0 < s i) → s 0 = 1 →
        boxObjective a q s ≤ C → s ∈ K := by
  let c : Table n := fun i j => min (a i j) 1
  have hc (i j : Fin n) : 0 < c i j := lt_min (ha i j) zero_lt_one
  let lo : Point n := fun i => c i 0 / (2*C)
  let hi : Point n := fun i => 2*C / c 0 i
  refine ⟨Icc lo hi, isCompact_Icc, ?_, ?_⟩
  · exact fun s hs i => (div_pos (hc i 0) (by positivity : 0 < 2*C)).trans_le (hs.1 i)
  intro q hq s hs h0 hu
  have hratio (i j : Fin n) : c i j * s j ≤ C * (2 * s i) := by
    have h := (boxObjective_ratio ha.nonneg hq hs i j).trans hu
    exact (mul_le_mul_of_nonneg_right (width_coeff_le (ha i j) hq) (hs j).le).trans
      ((div_le_iff₀ (mul_pos (by norm_num) (hs i))).mp h)
  constructor
  · intro i
    have h := hratio i 0
    rw [h0, mul_one] at h
    exact (div_le_iff₀ (by positivity : 0 < 2*C)).mpr (by linarith only [h])
  · intro i
    have h := hratio 0 i
    rw [h0, mul_one] at h
    exact (le_div_iff₀ (hc 0 i)).mpr (by linarith only [h])

/-- For one fixed positive table we may take a convergent subsequence of
the normalized winners. This subsequence works against *every* competitor;
it does not depend on a subsequent choice of E. -/
private theorem limit_winner_for_table
    {q : ℕ → ℝ} (hq : ∀ k, 1 ≤ q k ∧ BoxWins n (q k))
    (hp : 1 ≤ p) (ht : Tendsto q atTop (𝓝 p)) (ha : Positive a) :
    ∃ B : Region n, IsBox B ∧ ∀ E : Region n, cost a p B ≤ cost a p E := by
  choose s hpos hnorm hunit hwin using fun k => normalized_winner ha (hq k).1 (hq k).2
  have hunitlim : Tendsto (fun k => boxObjective a (q k) 1) atTop
      (𝓝 (boxObjective a p 1)) := boxObjective_tendsto (s := 1) (r := fun _ => 1) a hp (by simp) ht tendsto_const_nhds
  obtain ⟨C, hC⟩ := hunitlim.bddAbove_range
  obtain ⟨K, hk, hKpos, hK⟩ := normalized_box_sublevel ha
    (lt_of_lt_of_le zero_lt_one (le_max_left (1:ℝ) C))
  have hm (k : ℕ) : s k ∈ K :=
    hK (q k) (hq k).1 _ (hpos k) (hnorm k)
      ((hunit k).trans ((hC (mem_range_self k)).trans (le_max_right _ _)))
  obtain ⟨u, hu, φ, hφ, hs⟩ := hk.tendsto_subseq hm
  have hpos' := hKpos u hu
  have hbox (i : Fin n) : (-u) i < u i := neg_lt_self (hpos' i)
  refine ⟨boxRegion (-u) u hbox, boxRegion_isBox hbox, ?_⟩
  have hp' := ht.comp hφ.tendsto_atTop
  have hlim : Tendsto (fun k => boxObjective a (q (φ k)) (s (φ k))) atTop
      (𝓝 (boxObjective a p u)) :=
    boxObjective_tendsto (q := q ∘ φ) (r := s ∘ φ) a hp hpos' hp' hs
  intro E
  rw [centered_box_cost ha.nonneg hp hpos' hbox]
  have hp'' : Tendsto (q ∘ φ) atTop (𝓝[Ici (1:ℝ)] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨hp', .of_forall fun k => (hq (φ k)).1⟩
  have hE := (cost_continuous_exponent ha E p hp).tendsto.comp hp''
  exact le_of_tendsto_of_tendsto' (ENNReal.tendsto_ofReal hlim) hE fun k => hwin (φ k) E

/-- The closedness step does not require an a priori bound on p. -/
theorem boxWins_closed_of_neZero (n : ℕ) [NeZero n] :
    IsClosed {p : ℝ | 1 ≤ p ∧ BoxWins n p} := by
  apply IsSeqClosed.isClosed
  intro q p hq ht
  have hp : 1 ≤ p := ge_of_tendsto ht (.of_forall fun k => (hq k).1)
  exact ⟨hp, fun a ha => limit_winner_for_table hq hp ht ha⟩

omit [NeZero n] in
theorem boxWins_closed (hn : 3 ≤ n) :
    IsClosed {p : ℝ | 1 ≤ p ∧ BoxWins n p} := by
  have : NeZero n := ⟨by omega⟩
  exact boxWins_closed_of_neZero n

omit [NeZero n] in
theorem boxWins_bddAbove (hn : 3 ≤ n) :
    BddAbove {p : ℝ | 1 ≤ p ∧ BoxWins n p} :=
  ⟨R n, fun _ hp => boxWins_le_rectangle hn hp.2⟩

omit [NeZero n] in
theorem pStar_mem (hn : 3 ≤ n) (hne : {p : ℝ | 1 ≤ p ∧ BoxWins n p}.Nonempty) :
    1 ≤ pStar n ∧ BoxWins n (pStar n) :=
  (boxWins_closed hn).csSup_mem hne (boxWins_bddAbove hn)

omit [NeZero n] in
theorem pStar_greatest (hn : 3 ≤ n) (hne : {p : ℝ | 1 ≤ p ∧ BoxWins n p}.Nonempty) :
    IsGreatest {p : ℝ | 1 ≤ p ∧ BoxWins n p} (pStar n) :=
  ⟨pStar_mem hn hne, fun _ hp => le_csSup (boxWins_bddAbove hn) hp⟩

end Teichmuller
