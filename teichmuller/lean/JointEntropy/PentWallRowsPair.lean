import JointEntropy.PentWallRowsDefs
import JointEntropy.PentPoolNormal
import JointEntropy.SitePair
noncomputable section
open Set MeasureTheory Function
open scoped Classical
namespace JointEntropy.Grid.PentWall
open Ramp Site
open Five Teichmuller
open PentProjection (primary secondary M C X primary_side secondary_side charge_side charge_nonneg)
variable {m : ℕ} {a : Table 5} {p U K : ℝ} {r : Pt 4}
open Quart
theorem normal_proof (hp : 1 < p) : Normal p := fun hc hS hs => PentProjection.normal_integral hp hc hS hs
def barePrice (p : ℝ) (I : Rows m) := B (Quart.deck I) 1 - moneyAngle p I
section
variable {d : ℕ}
theorem bare_matrix (p : ℝ) (A : Set (Cell (d+1) m)) (i : Fin (d+1)) (j : Fin d) :
    position (foot A i) j - Site.angular p A i j = ∑ x, barePrice p (matrix A i j x) := by
  have hdeck (x : Cell d m) : line (foot A i) j x = Quart.deck (matrix A i j x) := by
    ext y
    simp only [line, foot, rowLength, tracks, strip_volume, Quart.deck, Quart.matrix, mem_ofPred_eq]
  simp only [position, angular, barePrice, Finset.sum_sub_distrib,
    angular_matrix, hdeck]
theorem bare_plane [NeZero m] (hp : 1 < p) (I J : Rows m)
    (h : ∀ x y, x ∈ I y ↔ y ∈ J x) :
    2*sheetArea I ≤ barePrice p I + barePrice p J := by
  have hs := shadow_sum I J h
  have hI := shadow_cap hp I J h
  have hJ := shadow_cap hp J I (fun x y => (h y x).symm)
  have hxy := sheet_le I J h
  rw [barePrice, barePrice, B_one (deck I), B_one (deck J)]
  linarith only [hs, hI, hJ, hxy, sq_nonneg (frac (deck I)-frac (deck J))]

theorem bare_pair {d m : ℕ} [NeZero d] [NeZero m] {p : ℝ} (hp : 1 < p)
    (A : Set (Cell (d+1) m)) (i : Fin (d+1)) (j l : Fin d)
    (he : (i.succAbove j).succAbove l = i) :
    2*Quart.V A ≤ (position (foot A i) j - Site.angular p A i j) + (position (foot A (i.succAbove j)) l - Site.angular p A (i.succAbove j) l) := by
  let r := i.succAbove j
  have h (x : Cell (d+1) m) :=
    bare_plane hp (matrix A i j (i.removeNth x)) (matrix A r l (r.removeNth x))
      (matrix_flip A rfl he x)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ => h x
  rw [← Finset.mul_sum, Finset.sum_add_distrib, matrix_sum A i j sheetArea,
    matrix_sum A i j (barePrice p), matrix_sum A r l (barePrice p), mul_left_comm,
    ← mul_add] at hsum
  have hv : Quart.V A = ∑ x, sheetArea (matrix A i j x) :=
    (Quart.lift hp A i j (fun _ => 0)).2.1
  rw [hv, bare_matrix, bare_matrix]
  exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (NeZero.pos m) : 0 < (m:ℝ))).mp hsum
end
theorem pair_free [NeZero m] (hp : 1 < p) (A : Set (Cell 4 m)) {i b : Fin 4} (hi : b ≠ i) :
    2*V A ≤ primary A i b - PentProjection.charge p A i b +
      (primary A b i + secondary A b i - PentProjection.charge p A b i) := by
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
  obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq hi.symm
  have hb : primary A (i.succAbove j) i = position (foot A (i.succAbove j)) l := by
    simpa only [hl] using primary_side A (i.succAbove j) l
  have hc : secondary A (i.succAbove j) i = position (second A (i.succAbove j)) l := by
    simpa only [hl,second] using secondary_side A (i.succAbove j) l
  have hd : PentProjection.charge p A (i.succAbove j) i = PentProjection.angular p A (i.succAbove j) l := by
    simpa only [hl] using charge_side p A (i.succAbove j) l
  rw [primary_side,charge_side,hb,hc,hd]
  linarith only [bare_pair hp A i j l hl,PentCapacity.pos_nn (second A (i.succAbove j)) l,
    PentProjection.angular_le hp A i j,PentProjection.angular_le hp A (i.succAbove j) l]
theorem path_free (p : ℝ) (A : Set (Cell 4 m)) (e : Order4) (hK : reserve p A ≤ K) (i j : Fin 4) :
    0 ≤ pathNet (fun _ => - -K) (fun s => M A e s + C A e s - X p A e (s+1) - V A)
      (fun _ => K) i j := by
  let F (u v : Fin 4) := primary A u v + secondary A u v - PentProjection.charge p A u v - V A
  have h : -(reserve p A) ≤ ∑ s, if traverses i j s then F (e s) (e (s+1)) else 0 := by
    unfold reserve
    rw [← Equiv.sum_comp e,← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    have hs := Finset.single_le_sum (f := fun v => |F (e s) v|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (e (s+1)))
    refine le_trans (neg_le_neg hs) ?_
    split
    · exact neg_abs_le _
    exact neg_nonpos.mpr (abs_nonneg _)
  have h0 : 0 ≤ reserve p A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  simp only [pathNet,M,PentProjection.C,X,add_sub_cancel_right,neg_neg]
  unfold F at h
  linarith only [h,hK,h0]
end JointEntropy.Grid.PentWall
