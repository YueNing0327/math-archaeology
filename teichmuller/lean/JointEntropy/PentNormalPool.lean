import JointEntropy.PentNormalPoolLine
import JointEntropy.GridUpdate

/-! Weighted threshold pooling along one grid axis. The same threshold
is used on every parallel line, including lines transverse to a charge. -/
open Finset Set Function
open scoped Classical
noncomputable section
namespace JointEntropy.Grid.Pool
variable {m d : ℕ}
variable {p : ℝ}
def along (A : Set (Cell d m)) (j : Fin d) (k : ℕ) : Set (Cell d m) :=
  {x | x j ∈ layer (line A j x) k}

private theorem same_line (A : Set (Cell d m)) (j : Fin d) (k : ℕ) (x : Cell d m) :
    line (along A j k) j x = layer (line A j x) k := by
  ext i;simp [along,line]

private theorem min_layer (A : Set (Cell d m)) (j : Fin d) :
    along A j (Nat.factorial m-1) ⊆ A := by
  intro x hx
  have h : x j ∈ line A j x := last_sub _ hx
  simpa [line] using h

private theorem reduction {f : Set (Cell d m) → ℝ}
    (h : ∀ A j, mesh m * f A ≤ ∑ k ∈ Finset.range (Nat.factorial m), f (along A j k))
    (hu : ∀ A, IsUpperSet A → f A ≤ 0) (A : Set (Cell d m)) : f A ≤ 0 := by
  obtain ⟨C,hC⟩ := Finite.exists_max f
  obtain ⟨B,hB,hmin⟩ := Set.exists_min_image {T | f T = f C} Set.ncard
    (Set.toFinite _) ⟨C,rfl⟩
  change f B = f C at hB
  have hmax (S : Set (Cell d m)) : f S ≤ f B := (hC S).trans_eq hB.symm
  apply (hmax A).trans
  apply hu
  apply upper_update
  intro x hx j b hab
  have heq : f (along B j (Nat.factorial m-1)) = f C := by
    apply le_antisymm (hC _)
    by_contra! hlt
    apply (h B j).not_gt
    have he : mesh m*f B = ∑ _k ∈ Finset.range (Nat.factorial m), f B := by simp [mesh]
    rw [he]
    exact sum_lt_sum (fun k _ => hmax _) ⟨Nat.factorial m-1,Finset.mem_range.mpr
      (Nat.sub_lt (Nat.factorial_pos _) zero_lt_one),hlt.trans_eq hB.symm⟩
  have he := Set.eq_of_subset_of_ncard_le (min_layer B j) (hmin _ heq)
  have hmem : x ∈ along B j (Nat.factorial m-1) := he.symm ▸ hx
  have ht : b ∈ layer (line B j x) (Nat.factorial m-1) := (layer_best _ _).1
    (show x j ≤ b by omega) hmem
  rw [← same_line,he] at ht
  exact ht

variable [NeZero m]
private theorem pooled_weight {v : Cell d m → ℝ} (hv : Monotone v)
    (A : Set (Cell d m)) (j : Fin d) :
    mesh m * weightSum v A ≤ ∑ k ∈ Finset.range (Nat.factorial m), weightSum v (along A j k) := by
  have hi (x : Cell d m) : Monotone (fun i => v (update x j i)) := by
    intro a b h;apply hv;intro r;by_cases hr : r=j
    · simp [hr,h]
    · simp [hr]
  have hx (x : Cell d m) : mesh m * (∑ i, A.indicator v (update x j i)) ≤
      ∑ k ∈ Finset.range (Nat.factorial m), ∑ i, (along A j k).indicator v (update x j i) := by
    have eq (S : Set (Cell d m)) (i : Fin m) :
        S.indicator v (update x j i) = bit (line S j x) i * v (update x j i) := by
      by_cases h : update x j i ∈ S <;> simp [line,bit,h]
    simp_rw [eq,same_line]
    exact weight_line _ (hi x)
  have ht := sum_le_sum (s := Finset.univ) fun x _ => hx x
  rw [← mul_sum,sum_update,sum_comm] at ht
  simp_rw [sum_update,← mul_sum] at ht
  rw [mul_left_comm] at ht
  exact le_of_mul_le_mul_left ht (Nat.cast_pos.mpr (NeZero.pos m))

private theorem pooled_charge
    (hown : ∀ A : Set (Fin m), (∑ k ∈ Finset.range (Nat.factorial m), price p (layer A k)) ≤
      mesh m * price p A)
    (hcross : ∀ F : Fin m → Set (Fin m), (∑ k ∈ Finset.range (Nat.factorial m),
      ∑ x, price p (rows (pooled F k) x)) ≤ mesh m * ∑ x, price p (rows F x))
    (A : Set (Cell d m)) (j r : Fin d) :
    (∑ k ∈ Finset.range (Nat.factorial m), charge (price p) r (along A j k)) ≤
      mesh m * charge (price p) r A := by
  by_cases h : j=r
  · subst r
    unfold charge
    rw [sum_comm,mul_sum]
    simp_rw [same_line]
    exact sum_le_sum (fun x _ => hown _)
  let F := fun (x : Cell d m) (i : Fin m) => line A j (update x r i)
  have hr (x : Cell d m) (a : Fin m) : line A r (update x j a) = rows (F x) a := by
    ext i;simp only [F,line,rows,mem_ofPred_eq,update_comm h]
  have ht (x : Cell d m) (k : ℕ) (a : Fin m) :
      line (along A j k) r (update x j a) = rows (pooled (F x) k) a := by
    ext i;simp only [F,line,along,rows,pooled,mem_ofPred_eq,update_comm h,
      update_self,update_idem]
  have hx (x : Cell d m) :
      (∑ k ∈ Finset.range (Nat.factorial m), ∑ a, price p (line (along A j k) r (update x j a))) ≤
      mesh m * ∑ a, price p (line A r (update x j a)) := by
    simp_rw [hr,ht];exact hcross _
  have hsum := sum_le_sum (s := Finset.univ) fun x _ => hx x
  rw [sum_comm,← mul_sum] at hsum
  have eq (S : Set (Cell d m)) : (∑ x, ∑ a, price p (line S r (update x j a))) =
      (m:ℝ)*charge (price p) r S := sum_update j (fun y => price p (line S r y))
  simp_rw [eq,← mul_sum] at hsum
  rw [mul_left_comm (mesh m)] at hsum
  exact le_of_mul_le_mul_left hsum (Nat.cast_pos.mpr (NeZero.pos m))

theorem score_le {c : Pt d} (hp : 1 < p) (hc : 0 ≤ c)
    (hown : ∀ A : Set (Fin m), (∑ k ∈ Finset.range (Nat.factorial m), price p (layer A k)) ≤
      mesh m * price p A)
    (hcross : ∀ F : Fin m → Set (Fin m), (∑ k ∈ Finset.range (Nat.factorial m),
      ∑ x, price p (rows (pooled F k) x)) ≤ mesh m * ∑ x, price p (rows F x))
    (A : Set (Cell d m)) :
    weightSum (surplus p c) A ≤ ∑ k, qHat p c k * charge (price p) k A := by
  apply sub_nonpos.mp
  apply reduction (f := score (surplus p c) (qHat p c) (price p)) _ _ A
  · intro B j
    unfold score
    rw [mul_sub,sum_sub_distrib,sum_comm (s := Finset.range (Nat.factorial m)) (t := Finset.univ),
      mul_sum (s := Finset.univ)]
    refine sub_le_sub (pooled_weight (surplus_mono hp hc) B j) (sum_le_sum fun r _ => ?_)
    rw [← mul_sum,mul_left_comm (mesh m)]
    exact mul_le_mul_of_nonneg_left (pooled_charge hown hcross B j r) (qHat_bounds hp hc r).1
  · intro B hu
    have he (k : Fin d) : charge (price p) k B = charge (premium p) k B :=
      sum_congr rfl fun x _ => price_upper hp (upper_line hu k x)
    simpa only [score,he] using upper_score hp hc hu

end JointEntropy.Grid.Pool
