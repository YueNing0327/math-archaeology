import JointEntropy.ThreeDefs

/-! Strip charges on a two-dimensional face. The exterior value past the
last cell is zero. Summation by parts leaves an initial charge, and
each upward jump makes an additional contribution of twice its weight. -/
noncomputable section
open Set Function
open scoped Classical
namespace JointEntropy.Grid.Three

variable {m : ℕ} {S X : Set (Fin m)} {w : ℝ → ℝ}

private def occ (S : Set (Fin m)) (j : Fin m) : ℝ :=
  S.indicator (fun _ => 1) j

private def nextOcc (S : Set (Fin m)) (j : Fin m) : ℝ :=
  if h : j.val+1 < m then occ S ⟨j.val+1,h⟩ else 0

private def inward (S : Set (Fin m)) (w : ℝ → ℝ) (j : Fin m) :=
  w (edgeTop j) * (|occ S j - nextOcc S j| - (occ S j - nextOcc S j))

private theorem shift_sum [NeZero m] (S : Set (Fin m)) (w : ℝ → ℝ) :
    (∑ j, w (edgeBot j) * occ S j) =
      w 0 * occ S 0 + ∑ j, w (edgeTop j) * nextOcc S j := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun j => w (edgeTop j) * nextOcc S j)]
    have hlast : nextOcc S (Fin.last n) = 0 := by simp [nextOcc]
    have hfirst : edgeBot (0 : Fin (n+1)) = 0 := by simp [edgeBot]
    rw [hlast, hfirst, mul_zero, add_zero]
    refine congrArg (w 0 * occ S 0 + ·) (Finset.sum_congr rfl fun j _ => ?_)
    have hj : j.castSucc.val + 1 < n+1 := Nat.succ_lt_succ j.isLt
    have he : edgeBot j.succ = edgeTop j.castSucc := by
      simp [edgeBot, edgeTop]
    rw [nextOcc, dite_eq_left hj, he]
    rfl

private theorem fence_split [NeZero m] (S : Set (Fin m)) (w : ℝ → ℝ) :
    fence S w - rise S w = w 0 * occ S 0 + ∑ j, inward S w j := by
  have hr (j : Fin m) :
      S.indicator (fun k => w (edgeTop k) - w (edgeBot k)) j =
        w (edgeTop j) * occ S j - w (edgeBot j) * occ S j := by
    by_cases hj : j ∈ S <;> simp [occ, hj]
  have he (j : Fin m) :
      w (edgeTop j) * jump S j = inward S w j +
        (w (edgeTop j) * occ S j - w (edgeTop j) * nextOcc S j) := by
    change w (edgeTop j) * |occ S j - nextOcc S j| = _
    unfold inward
    ring
  unfold fence rise
  simp_rw [hr, he, Finset.sum_add_distrib, Finset.sum_sub_distrib, shift_sum S w]
  ring

/-- If zero is not occupied there is an entering jump immediately
before the first occupied cell. No connectedness of S is assumed. -/
private theorem first_inward [NeZero m] (hs : S.Nonempty) (hz : (0:Fin m) ∉ S) :
    ∃ j, occ S j = 0 ∧ nextOcc S j = 1 := by
  let T := S.toFinite.toFinset
  have ht : T.Nonempty := by
    obtain ⟨i,hi⟩ := hs
    exact ⟨i,(S.toFinite.mem_toFinset).mpr hi⟩
  let i := T.min' ht
  have hi : i ∈ S := (S.toFinite.mem_toFinset).mp (T.min'_mem ht)
  have hp : 0 < i.val := Nat.pos_of_ne_zero fun he =>
    hz ((show i = 0 from Fin.ext (by simpa using he)) ▸ hi)
  let j : Fin m := ⟨i.val-1, (Nat.sub_le _ _).trans_lt i.isLt⟩
  have hji : j.val+1 = i.val := Nat.sub_add_cancel hp
  have hj : j ∉ S := by
    intro h
    have hle : i.val ≤ j.val := T.min'_le j ((S.toFinite.mem_toFinset).mpr h)
    omega
  have hnext : j.val+1 < m := hji.trans_lt i.isLt
  have he : (⟨j.val+1,hnext⟩ : Fin m) = i := Fin.ext hji
  refine ⟨j, by simp [occ, hj], ?_⟩
  rw [nextOcc, dite_eq_left hnext, he]
  simp [occ, hi]

/-- The minimum charge depends only on the containing projection X.
Even if X touches zero, a row S that misses zero pays twice, not once. -/
theorem fence_rise [NeZero m] {S X : Set (Fin m)} (hs : S.Nonempty) (hx : S ⊆ X)
    {w : ℝ → ℝ} (hm : MonotoneOn w (Ici 0)) (hn : 0 ≤ w 0) :
    count X * w 0 ≤ fence S w - rise S w := by
  have htop (j : Fin m) : w 0 ≤ w (edgeTop j) := by
    have h : 0 ≤ edgeTop j := by unfold edgeTop; positivity
    exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
  have hpos (j : Fin m) : 0 ≤ inward S w j :=
    mul_nonneg (hn.trans (htop j)) (sub_nonneg.mpr (le_abs_self _))
  rw [fence_split]
  by_cases hz : 0 ∈ S
  · have hx₀ := hx hz
    simpa [occ, count, hz, hx₀, inward] using Finset.sum_nonneg
      (s := Finset.univ) (fun j _ => hpos j)
  obtain ⟨j,hj,hnext⟩ := first_inward hs hz
  have hsum : 2*w 0 ≤ ∑ k, inward S w k := by
    refine le_trans ?_ (Finset.single_le_sum (f := inward S w)
      (fun k _ => hpos k) (Finset.mem_univ j))
    rw [inward, hj, hnext]
    norm_num
    linarith only [htop j]
  have hz' : occ S 0 = 0 := by simp [occ, hz]
  rw [hz', mul_zero, zero_add]
  exact (mul_le_mul_of_nonneg_right (show count X ≤ 2 by unfold count; split <;> norm_num) hn).trans hsum

end JointEntropy.Grid.Three

