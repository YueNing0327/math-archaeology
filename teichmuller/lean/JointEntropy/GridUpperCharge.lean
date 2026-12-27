import JointEntropy.GridDefs
import JointEntropy.GridUpdate
import JointEntropy.GridUpperFee

/-! Slice accounting for an upper grid set. Complement cells are
counted in the same full-coordinate convention as `charge`, without
dividing by the cardinality of an individual (possibly empty) slice. -/

noncomputable section
open Set Function
open scoped Classical
namespace JointEntropy.Grid

variable {d m : ℕ}

theorem upper_line {A : Set (Cell d m)} (hu : IsUpperSet A) (k : Fin d) (x : Cell d m) :
    IsUpperSet (line A k x) :=
  fun _ _ h hi => hu (update_mono (f := x) (i := k) h) hi

theorem lower_line {E : Set (Cell d m)} (h : IsLowerSet E) (k : Fin d) (x : Cell d m) :
    IsLowerSet (line E k x) :=
  fun _ _ hji hi => h (update_mono (f := x) (i := k) hji) hi

theorem line_update (A : Set (Cell d m)) (k : Fin d) (x : Cell d m) (i : Fin m) :
    line A k (update x k i) = line A k x := by
  ext j
  simp only [line, update_idem]

theorem line_compl (A : Set (Cell d m)) (k : Fin d) (x : Cell d m) :
    line Aᶜ k x = (line A k x)ᶜ := rfl

variable [NeZero m]

theorem frac_compl (S : Set (Fin m)) : frac Sᶜ = 1 - frac S := by
  have h : (S.ncard : ℝ) + Sᶜ.ncard = (m : ℝ) := by
    exact_mod_cast (show S.ncard + Sᶜ.ncard = m by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using S.ncard_add_ncard_compl)
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [frac, frac, eq_sub_iff_add_eq, add_comm, ← add_div, h, div_self hm]

/-- For each line, the inner sum counts one copy of f per occupied cell.
Resampling the k coordinate then restores the m copies of that line. -/
theorem sum_line_density (E : Set (Cell d m)) (k : Fin d) (f : Set (Fin m) → ℝ) :
    (∑ x, E.indicator (fun y => f (line E k y)) x) =
      ∑ x, frac (line E k x) * f (line E k x) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  apply mul_left_cancel₀ hm
  rw [← sum_update k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  let S := line E k x
  have he (i : Fin m) :
      E.indicator (fun y => f (line E k y)) (update x k i) =
        if i ∈ S.toFinite.toFinset then f S else 0 := by
    simp only [indicator_apply, line_update, Set.Finite.mem_toFinset, S]
    rfl
  simp_rw [he]
  rw [Fintype.sum_ite_mem _ (fun _ => f S), Finset.sum_const, nsmul_eq_mul]
  change _ = (m:ℝ) * (frac S * f S)
  rw [frac, Set.ncard_eq_toFinset_card S, ← mul_assoc, mul_div_cancel₀ _ hm]

/-- Upper lines have premium (1-1/p) w (1-w^p), where w is their
complementary density. Move the single factor w into a cell indicator. -/
theorem charge_upper {p : ℝ} {A : Set (Cell d m)} (hp : 1 < p) (hu : IsUpperSet A)
    (k : Fin d) :
    charge (premium p) k A =
      ∑ x, Aᶜ.indicator (fun y => (1-1/p) * (1 - (frac (line Aᶜ k y))^p)) x := by
  rw [charge, sum_line_density Aᶜ k (fun S => (1-1/p) * (1 - (frac S)^p))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [premium_upper hp (upper_line hu k x), line_compl, frac_compl, kernel]
  ring

end JointEntropy.Grid
