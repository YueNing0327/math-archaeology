import JointEntropy.DecRampDefs

/-! The first-layer horizontal charge is paid by the square of its
occupied base. The comparison holds for every physical cut, including
a grid endpoint or a cut through a zero-height layer. -/
namespace JointEntropy.Grid.Dec.Ramp
open JointEntropy.Grid.Ramp hiding quote price band plane invoiceLine net prices dues demand Claim speed planeRate sliced drate
  weighted_price_abs weighted_price_continuous weighted_band_continuous plane_continuous
  prices_cap plane_cap demand_continuous demand_zero base_claim
open Set MeasureTheory
open scoped Classical

variable {m d : ℕ} {r t : ℝ} {f : Fin m → ℝ}

private theorem cap_price {A B : Set (Fin m)} {a : ℝ} (hr : Ten.admissible r)
    (hsub : A ⊆ B) (hA : 0 < len A t) (ha : 0 < min a t) :
    price r A a t ≤ len B t / min a t := by
  have hl : len A t ≤ len B t := by
    refine measureReal_mono ?_ (measure_ne_top_of_subset
      (show cut B t ⊆ Ioo 0 t from inter_subset_right) measure_Ioo_lt_top.ne)
    intro x hx
    obtain ⟨i, hi, hi'⟩ := mem_strip.mp hx.1
    exact ⟨mem_strip.mpr ⟨i, hsub hi, hi'⟩, hx.2⟩
  have hΨ (u : ℝ) : Ten.price r u ≤ Real.exp u := by
    unfold Ten.price
    linarith only [positivePrice_le_exp (by norm_num : (1:ℝ) ≤ 1.431) u,
      Ten.B_nonneg hr (-u)]
  refine (hΨ _).trans ?_
  calc
    _ ≤ Real.exp (Real.log (len A t) - Real.log (min a t)) :=
      Real.exp_le_exp.mpr (sub_le_sub (sub_le_self _
        (div_nonneg (penalty_nonneg A t) hA.le)) le_rfl)
    _ = len A t / min a t := by rw [Real.exp_sub, Real.exp_log hA, Real.exp_log ha]
    _ ≤ _ := div_le_div_of_nonneg_right hl ha.le

private theorem cap_summand (hr : Ten.admissible r) (hf : ∀ i, 0 ≤ f i) (ht : 0 ≤ t)
    (i : Fin m) {h : ℝ} (hh : h ∈ marks f) :
    thick f h t * (stack f h).indicator
      (fun j => width j t * price r (stack f h) (f j) t) i ≤
    (if h ≤ f i then thick f h t else 0) * (width i t * (len (deck f) t / min (f i) t)) := by
  by_cases hi : h ≤ f i
  · rw [indicator_of_mem (show i ∈ stack f h from hi), ite_eq_left hi]
    obtain ⟨hne, hup⟩ := thick_bounds hf hh ht
    rcases hne.eq_or_lt with hz | hpos
    · simp [← hz]
    rcases (width_nonneg i t).eq_or_lt with hz | hw
    · simp [← hz]
    have hht := hpos.trans_le hup
    have hsub : stack f h ⊆ deck f := fun _ hj =>
      (hht.trans_le (min_le_left _ _)).trans_le hj
    have hlen := hw.trans_le (width_le_len (show i ∈ stack f h from hi) t)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (cap_price hr hsub hlen
        (hht.trans_le (min_le_min_right t hi))) hw.le) hne
  · rw [indicator_of_notMem (show i ∉ stack f h from hi), ite_eq_right hi, mul_zero, zero_mul]

private theorem cap_row (hr : Ten.admissible r) (hf : ∀ i, 0 ≤ f i) (ht : 0 ≤ t) (i : Fin m) :
    (∑ h ∈ marks f, thick f h t * (stack f h).indicator
      (fun j => width j t * price r (stack f h) (f j) t) i) ≤
    (deck f).indicator (fun j => width j t) i * len (deck f) t := by
  have h := Finset.sum_le_sum (s := marks f) (fun _ hh => cap_summand hr hf ht i hh)
  rw [← Finset.sum_mul, thick_sum hf ht i] at h
  refine h.trans ?_
  rcases (le_min (hf i) ht).eq_or_lt with hz | hp
  · rw [← hz, zero_mul]
    exact mul_nonneg (indicator_nonneg (fun j _ => width_nonneg j t) _)
      (len_bounds _ ht).1
  · have hi : i ∈ deck f := hp.trans_le (min_le_left _ _)
    rw [indicator_of_mem hi, mul_left_comm, mul_div_cancel₀ _ hp.ne']

theorem plane_cap (hr : Ten.admissible r) (hf : ∀ i, 0 ≤ f i) (ht : 0 ≤ t) :
    plane r f t ≤ (len (deck f) t)^2 := by
  simp only [plane, band, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun i _ => cap_row hr hf ht i).trans_eq ?_
  rw [← Finset.sum_mul, ← len_sum, sq]

theorem prices_cap [NeZero m] {f : Cell d m → ℝ}
    (hr : Ten.admissible r) (hf : ∀ x, 0 ≤ f x) (ht : 0 ≤ t) (k : Fin d) :
    prices r f k t ≤ projection (active f 0) k t := by
  unfold prices projection axes
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
  have hm : 0 ≤ omitMass x k t :=
    Finset.prod_nonneg fun i _ => width_nonneg _ _
  exact mul_le_mul_of_nonneg_left
    (plane_cap (f := strand f k x) hr (fun i => hf _) ht) hm

end JointEntropy.Grid.Dec.Ramp
