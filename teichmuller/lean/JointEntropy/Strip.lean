import JointEntropy.RectWidths
import JointEntropy.FaceDefs
import JointEntropy.LongSide
import JointEntropy.LongTop
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Charge of a single raised strip

The strip starts on the positive face x₀ = 1. Its x₁ interval is (1-v,1);
the other transverse intervals are centered at zero. The return edge of the
cycle therefore sees the mean of x₀ on (1,1+d), not just the value 1.
-/

noncomputable section
namespace Teichmuller

variable {n : ℕ} [NeZero n] {p c v d : ℝ} {β : ℕ → ℝ}

private lemma strip_one_val (hn : 3 ≤ n) : (1 : Fin n).val = 1 := by
  rw [Fin.val_one']
  exact Nat.mod_eq_of_lt (by omega)

private lemma strip_one_ne_zero (hn : 3 ≤ n) : (1 : Fin n) ≠ 0 :=
  Fin.ne_of_val_ne (by rw [strip_one_val hn, Fin.val_zero]; decide)

private lemma strip_center {i : Fin n} (hn : 3 ≤ n) (hi : 2 ≤ i.val) (v d : ℝ) (β : ℕ → ℝ) :
    stripLo n v β i = -β i.val ∧ stripHi n d β i = β i.val := by
  have hi0 : i ≠ 0 := Fin.ne_of_val_ne (by rw [Fin.val_zero]; omega)
  have hi1 : i ≠ 1 := Fin.ne_of_val_ne (by rw [strip_one_val hn]; omega)
  simp [stripLo, stripHi, hi0, hi1]

theorem strip_geometry (hn : 3 ≤ n) (hv : v ∈ Set.Ioo (0:ℝ) 1) (hd : 0 < d)
    (hβ : ∀ j ∈ Finset.Icc 2 (n-1), β j ∈ Set.Ioc (0:ℝ) 1) :
    let l := stripLo n v β
    let u := stripHi n d β
    (∀ i, l i < u i) ∧ l 0 = 1 ∧ (∀ i, i ≠ 0 → -1 ≤ l i ∧ u i ≤ 1) := by
  intro l u
  have h (i : Fin n) (hi : i ≠ 0) : l i < u i ∧ -1 ≤ l i ∧ u i ≤ 1 := by
    by_cases h1 : i = 1
    · simp only [l, u, stripLo, stripHi, ite_eq_right hi, ite_eq_left h1]
      constructor
      · linarith only [hv.1]
      · exact ⟨by linarith only [hv.2], le_rfl⟩
    have hi0 : i.val ≠ 0 := fun he => hi (Fin.ext he)
    have hi1 : i.val ≠ 1 := fun he => h1 (Fin.ext (he.trans (strip_one_val hn).symm))
    have hj : 2 ≤ i.val := by omega
    have hx := hβ i.val (Finset.mem_Icc.mpr ⟨hj, by omega⟩)
    obtain ⟨hl, hu⟩ := strip_center hn hj v d β
    unfold l u
    rw [hl, hu]
    exact ⟨by linarith only [hx.1], neg_le_neg hx.2, hx.2⟩
  refine ⟨fun i => ?_, by simp [l, stripLo], fun i hi => (h i hi).2⟩
  rcases eq_or_ne i 0 with rfl | hi
  · simpa [l, u, stripLo, stripHi] using hd
  exact (h i hi).1

/-- Split the cyclic Fin indices into the first wall, interior ratios, and
the return wall. For n=3 the interior interval is empty. -/
private lemma strip_side_sum (hn : 3 ≤ n) {f : Fin n → ℝ} {A B : ℝ} {g : ℕ → ℝ}
    (hfirst : f 1 = A)
    (hmid : ∀ i : Fin n, 2 ≤ i.val → i.val < n-1 → f i = g i.val)
    (hlast : ∀ i : Fin n, i.val = n-1 → f i = B) :
    ∑ i ∈ Finset.univ.erase (0 : Fin n), f i =
      A + (∑ j ∈ Finset.Ico 2 (n-1), g j) + B := by
  let h := fun j : ℕ => if j = 1 then A else if j = n-1 then B else g j
  have he : ∑ i ∈ Finset.univ.erase (0 : Fin n), f i = ∑ j ∈ Finset.Ico 1 n, h j := by
    refine Finset.sum_nbij Fin.val ?_ (fun _ _ _ _ h => Fin.ext h) ?_ ?_
    · intro i hi
      have h0 := (Finset.mem_erase.mp hi).1
      have h0' : i.val ≠ 0 := fun he => h0 (Fin.ext he)
      exact Finset.mem_Ico.mpr ⟨by omega, i.isLt⟩
    · intro j hj
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
      refine ⟨⟨j, h2⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
      exact Fin.ne_of_val_ne (by simp only [Fin.val_zero]; omega)
    · intro i hi
      have h0 := (Finset.mem_erase.mp hi).1
      have h0' : i.val ≠ 0 := fun he => h0 (Fin.ext he)
      unfold h
      split
      next h1 =>
        have hi1 : i = 1 := Fin.ext (h1.trans (strip_one_val hn).symm)
        rw [hi1, hfirst]
      next h1 =>
        split
        next hlast' => exact hlast i hlast'
        next hlast' => exact hmid i (by omega) (by omega)
  have ht := Finset.sum_Ico_succ_top (by omega : 1 ≤ n-1) h
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at ht
  rw [he, ht, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < n-1)]
  have h1 : h 1 = A := by simp [h]
  have hn1 : h (n-1) = B := by simp [h, show n-1 ≠ 1 by omega]
  rw [h1, hn1]
  congr 2
  exact Finset.sum_congr rfl fun j hj => by
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hj
    simp [h, show j ≠ 1 by omega, hu.ne]

private lemma strip_return_integral (hd : 0 < d) :
    (∫ r in (1:ℝ)..(1+d), |r|) = ((1+d)^2 - 1)/2 := by
  calc
    _ = ∫ r in (1:ℝ)..(1+d), r := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by linarith : (1:ℝ) ≤ 1+d)] at hx
      exact abs_of_nonneg (zero_le_one.trans hx.1)
    _ = _ := by rw [integral_id, one_pow]

/-- Evaluate the sum from the two one-wall formulas: a centered successor,
or the successor on the raised axis, where the integral is not centered. -/
private theorem strip_wall_sum (hn : 3 ≤ n) (hp : 1 < p) (hc : 0 < c)
    (hv : v ∈ Set.Ioo (0:ℝ) 1) (hd : 0 < d)
    (hβ : ∀ j ∈ Finset.Icc 2 (n-1), β j ∈ Set.Ioc (0:ℝ) 1) :
    (∑ i ∈ Finset.univ.erase (0 : Fin n),
      rowCharge (longTable n p c) p (stripLo n v β) (stripHi n d β) i) =
      edgeRate p c * (2*β 2/v + (∑ j ∈ Finset.Ico 2 (n-1), β (j+1)/β j) + (2+d)/β (n-1)) := by
  have h := (strip_geometry hn hv hd hβ).1
  rw [mul_add, mul_add, Finset.mul_sum]
  refine strip_side_sum hn ?_ ?_ ?_
  · have hval : ((1:Fin n)+1).val = 2 := by
      rw [Fin.val_add_one_of_lt' (by rw [strip_one_val hn]; omega), strip_one_val hn]
    obtain ⟨hlo, hhi⟩ := strip_center hn hval.ge v d β
    rw [long_side_center hn hp hc h (strip_one_ne_zero hn) (by rw [hlo, hhi]), hlo, hhi, hval]
    simp only [stripLo, stripHi, strip_one_ne_zero hn, ite_false, ite_true]
    rw [show (1:ℝ)-(1-v) = v by ring]
    ring
  · intro i hi hj
    have hi0 : i ≠ 0 := Fin.ne_of_val_ne (by rw [Fin.val_zero]; omega)
    have hjv : (i+1).val = i.val+1 := Fin.val_add_one_of_lt' (by omega)
    obtain ⟨hlo, hhi⟩ := strip_center hn (show 2 ≤ (i+1).val by omega) v d β
    obtain ⟨hlo', hhi'⟩ := strip_center hn hi v d β
    rw [long_side_center hn hp hc h hi0 (by rw [hlo, hhi]), hlo, hhi, hlo', hhi', hjv]
    have hb := (hβ i.val (Finset.mem_Icc.mpr ⟨hi, hj.le⟩)).1
    rw [show β i.val - -β i.val = 2*β i.val by ring]
    field_simp
    ring
  · intro i hi
    have hi0 : i ≠ 0 := Fin.ne_of_val_ne (by rw [Fin.val_zero]; omega)
    have hwrap : i+1 = 0 := by
      apply Fin.ext
      rw [Fin.val_add, hi, strip_one_val hn, Nat.sub_add_cancel (by omega : 1 ≤ n),
        Nat.mod_self, Fin.val_zero]
    obtain ⟨hlo, hhi⟩ := strip_center hn (show 2 ≤ i.val by omega) v d β
    rw [long_side hn hp hc h hi0, hwrap, hlo, hhi, hi,
      show stripLo n v β 0 = 1 by simp [stripLo],
      show stripHi n d β 0 = 1+d by simp [stripHi], strip_return_integral hd]
    have hb := (hβ (n-1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).1
    rw [show (1:ℝ)+d-1 = d by ring, show β (n-1) - -β (n-1) = 2*β (n-1) by ring]
    field_simp
    ring

/-- Exact finite-height charge, accounting for both the old face that
disappears and the nonzero thickness d seen by the last side wall. -/
theorem strip_charge (hn : 3 ≤ n) (hp : 1 < p) (hc : 0 < c)
    (hv : v ∈ Set.Ioo (0:ℝ) 1) (hd : 0 < d)
    (hβ : ∀ j ∈ Finset.Icc 2 (n-1), β j ∈ Set.Ioc (0:ℝ) 1) :
    let B := 2*β 2/v + (∑ j ∈ Finset.Ico 2 (n-1), β (j+1)/β j) +
      2/β (n-1) - (n:ℝ)
    extraCharge (longTable n p c) p (stripLo n v β) (stripHi n d β) 0 =
      baseRate n p c + stepExcess p c v B (β (n-1)) d := by
  have h := (strip_geometry hn hv hd hβ).1
  have hcont (t : ℝ) : Continuous (pole p c t) := by
    have hp0 := zero_lt_one.trans hp
    unfold pole
    exact (continuous_const.add (continuous_const.mul
      (continuous_id'.abs.rpow_const (fun _ => .inr hp0.le)))).rpow_const
        (fun _ => .inr (by positivity))
  dsimp only
  rw [extraCharge, strip_wall_sum hn hp hc hv hd hβ,
    long_top_face hn hp hc h, long_top_face hn hp hc h, stepExcess, baseRate,
    intervalIntegral.integral_sub ((hcont (1+d)).intervalIntegrable _ _)
      ((hcont 1).intervalIntegrable _ _)]
  simp only [stripLo, stripHi, strip_one_ne_zero hn, ite_false, ite_true,
    show (1:ℝ) - (1-v) = v by ring, show (1:ℝ) + d - 1 = d by ring]
  ring

end Teichmuller
end
