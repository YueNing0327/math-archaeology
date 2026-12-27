import JointEntropy.MinAxisPlaneDefs
import JointEntropy.MinAxisGain
import JointEntropy.MinAxisReachRank
import JointEntropy.MinAxisGood

/-! min-coordinate.md §2. In a plane scaled by x, all lengths in a
ratio use the same physical unit. The reached and remote estimates draw
on the same surplus but are used in disjoint regions of the plane. -/
open Set Function MeasureTheory
namespace JointEntropy.Grid.MinAxis
open Quart
variable {n m : ℕ} {A : Set (Cell n m)} {a : Cell n m} {x : ℝ}
  {i j k : Fin n} {r z : Fin m}

private theorem occ_pos {X : Set (Fin m)} (hr : r ∈ X) : nz X :=
  div_pos (Nat.cast_pos.mpr ((ncard_pos X.toFinite).mpr ⟨r,hr⟩))
    (Nat.cast_pos.mpr (Nat.zero_lt_of_lt r.isLt))

private theorem axis_pos (ha : a ∈ A) (i : Fin n) : nz (line A i a) :=
  occ_pos (r := a i) (by simpa [line] using ha)

private theorem axis_sub (i j : Fin n) (A : Set (Cell n m)) (a : Cell n m) :
    line A j a ⊆ rangeAt A i j a :=
  fun _ ht => axis_pos (a := update a j _) (A := A) ht i

private theorem length_mono (hx : 0 < x) {X Y : Set (Fin m)} (h : X ⊆ Y) :
    nlen x X ≤ nlen x Y :=
  div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (ncard_le_ncard h)) (Nat.cast_nonneg _)) hx.le

private theorem flip (hjk : j ≠ k) (a : Cell n m) (A : Set (Cell n m)) (z r : Fin m) :
    r ∈ plane A a j k z ↔ z ∈ plane A a k j r := by
  change update (update a k z) j r ∈ A ↔ update (update a j r) k z ∈ A
  rw [update_comm hjk]

private theorem plane_occ (hjk : j ≠ k) (hr : r ∈ plane A a j k z) :
    point a j k r z ∈ A := (flip hjk a A z r).mp hr

/-- All three numerator estimates are evaluated at the same occupied
cell. In particular the base L is the whole deck of the plane, not a
truncation at the angular cutoff. -/
private theorem point_ledger (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (hx : x ∈ segment (a i)) (r z : Fin m) :
    let I := plane A a j k
    let J := plane A a k j
    let l := nlen x (line A i (point a j k r z))
    let s := nlen x (I z)
    let v := nlen x (J r)
    let L := nlen x (deck I)
    (rank (I z) r/x)/l + L/s + max 1 l/v - 3 ≤ baseR A a i j k r z := by
  intro I J l s v L
  let u := point a j k r z
  have h₀ := (segment_sub _ hx).1
  have hi : u i = a i := by simp [u, point, update_of_ne hki.symm, update_of_ne hij]
  have hj : u j = r := by simp [u, point, update_of_ne hjk]
  have hrow : line A j u = I z := by
    unfold u point
    rw [update_comm hjk, line_update]
    rfl
  have hcol : line A k u = J r := by
    unfold u point
    rw [line_update]
    rfl
  have hdeck : rangeAt A j k u = deck I := by
    ext t
    change nz (line A j (update (update (update a j r) k z) k t)) ↔ nz (I t)
    rw [update_idem, update_comm hjk, line_update]
    rfl
  have hg (b c : Fin n) : gain A b c u =
      (rank (rangeAt A b c u) (u c)/x) / nlen x (line A b u) := by
    rw [nlen, div_div_div_cancel_right₀ h₀.ne', gain]
  have h₁ : (rank (I z) r/x)/l ≤ gain A i j u := by
    rw [hg, hj]
    have hs : I z ⊆ rangeAt A i j u := hrow ▸ axis_sub i j A u
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (rank_mono hs _) h₀.le)
      (div_nonneg (frac_mem _).1 h₀.le)
  have h₂ : L/s ≤ gain A j k u := by
    rw [hg, hdeck, hrow]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (rank_ge _ _) h₀.le)
      (div_nonneg (frac_mem _).1 h₀.le)
  have h₃ : max 1 l/v ≤ gain A k i u := by
    rw [hg, hcol]
    have he : x ≤ edgeTop (u i) := by rw [hi]; exact hx.2.le
    have hw := (rank_ge (line A i u) (u i)).trans (rank_mono (axis_sub k i A u) _)
    exact div_le_div_of_nonneg_right
      (max_le ((one_le_div h₀).mpr (he.trans (rank_edge _ _)))
        (div_le_div_of_nonneg_right hw h₀.le)) (div_nonneg (frac_mem _).1 h₀.le)
  exact sub_le_sub (add_le_add (add_le_add h₁ h₂) h₃) le_rfl

theorem backing_real {n m : ℕ} [NeZero m] (A : Set (Cell n m)) (a : Cell n m)
    {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    {x : ℝ} (hx : x ∈ segment (a i)) (r : Fin m) {y : ℝ} (hy : y ∈ tile x r) :
    backing x (plane A a j k) (plane A a k j) r y (baseR A a i j k r) := by
  let I := plane A a j k
  let J := plane A a k j
  let l := fun z => nlen x (line A i (point a j k r z))
  have hx₀ := (segment_sub _ hx).1
  have hpos (z : Fin m) (hr : r ∈ I z) : 0 < l z :=
    div_pos (axis_pos (plane_occ hjk hr) i) hx₀
  have hcol (z : Fin m) (hr : r ∈ I z) : 0 < nlen x (J r) :=
    div_pos (occ_pos ((flip hjk a A z r).mp hr)) hx₀
  have hdeck : nlen x (J r) ≤ nlen x (deck I) :=
    length_mono hx₀ (fun z hz => occ_pos ((flip hjk a A z r).mpr hz))
  have hbad : budget x I ≤ nlen x (deck I) :=
    length_mono hx₀ (fun _ hz => bad_nonempty hz)
  refine ⟨flip hjk a A, fun _ hr => excess_nonneg (plane_occ hjk hr) hij hjk hki, ?_, ?_⟩
  · intro z hr
    have hs : 0 < nlen x (I z) := div_pos (occ_pos hr) hx₀
    refine (Cross.reached (hpos z hr) hs (hcol z hr) hdeck).trans ?_
    refine le_trans ?_ (point_ledger (A := A) hij hjk hki hx r z)
    have hle : nlen x (I z) ≤ rank (I z) r/x :=
      div_le_div_of_nonneg_right (rank_ge _ _) hx₀.le
    exact sub_le_sub (add_le_add (add_le_add
      (div_le_div_of_nonneg_right hle (hpos z hr).le) le_rfl) le_rfl) le_rfl
  · intro z hr hrb hb
    exact (remote_gain hx₀ hr hy (hpos z hr) (hcol z hr) hrb hb hbad).trans
      (point_ledger (A := A) hij hjk hki hx r z)

end JointEntropy.Grid.MinAxis
