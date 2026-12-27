import JointEntropy.MinAxisDirection
import JointEntropy.MinAxisRows
import JointEntropy.MinAxisAllocations
import JointEntropy.SiteTriangle

/-! The minimum-coordinate assignment partitions every occupied
cell in Lebesgue measure, even when two or three mesh indices coincide.
The result applies in arbitrary ambient dimension and both orientations. -/
open Set MeasureTheory
namespace JointEntropy.Grid.MinAxis
open Site Quart
variable {d m : ℕ} [NeZero d] [NeZero m] {p : ℝ}

theorem plane_paid (hp : p ∈ Ioc (1:ℝ) Cross.P) : Plane p := by
  intro m hm x I J R hx hb
  refine (rows hx.1 hp I).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (allocations hx hb)

theorem total_share (A : Set (Cell (d+1) m)) {i j k : Fin (d+1)} {l r s : Fin d}
    (hl : i.succAbove l = j) (hr : j.succAbove r = k) (hs : k.succAbove s = i) :
    share A i j k + share A j k i + share A k i j =
      position (foot A i) l + position (foot A j) r + position (foot A k) s - 3*V A := by
  rw [gain_sum,gain_sum,gain_sum,hl,hr,hs,V,seats]
  simp only [share,weightSum_eq,Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he := sector_sum (a i) (a j) (a k)
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have h := congrArg (fun t => (m:ℝ)^2 * excess A i j k a * t) he
  have ht : (m:ℝ)^2 * excess A i j k a * (1/(m:ℝ))^3 = excess A i j k a / m := by field_simp
  rw [ht] at h
  unfold excess at h ⊢
  simp only [div_eq_mul_inv] at h ⊢
  linear_combination h

theorem cyclic (hp : p ∈ Ioc (1:ℝ) Cross.P) (A : Set (Cell (d+1) m))
    {i j k : Fin (d+1)} {l r s : Fin d}
    (hl : i.succAbove l = j) (hr : j.succAbove r = k) (hs : k.succAbove s = i) :
    3*V A ≤ Aprice p A i l + Aprice p A j r + Aprice p A k s := by
  have hij : i ≠ j := hl ▸ i.ne_succAbove l
  have hjk : j ≠ k := hr ▸ j.ne_succAbove r
  have hki : k ≠ i := hs ▸ k.ne_succAbove s
  have h : Plane p := plane_paid hp
  unfold Aprice
  linarith only [direction hp.1 h A hl hr hki, direction hp.1 h A hr hs hij,
    direction hp.1 h A hs hl hjk, total_share A hl hr hs]

theorem triangle (hp : p ∈ Ioc (1:ℝ) Cross.P) : Site.Triangle p := by
  intro m hm A i j k hij hjk hki
  obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq hij.symm
  obtain ⟨r,hr⟩ := Fin.exists_succAbove_eq hjk.symm
  obtain ⟨s,hs⟩ := Fin.exists_succAbove_eq hki.symm
  have eq (x y : Fin 3) (u : Fin 2) (h : x.succAbove u = y) :
      net p A x y = Aprice p A x u - V A := h ▸ net_side p A x u
  rw [eq _ _ _ hl, eq _ _ _ hr,eq _ _ _ hs]
  linarith only [cyclic hp A hl hr hs]

end JointEntropy.Grid.MinAxis
