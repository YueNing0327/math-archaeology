import JointEntropy.Endpoint
import JointEntropy.Price

/-!
Unified middle dimensions, §2: physical increment, auxiliary height and
coverage. Throughout 5 ≤ p ≤ 6.21, the charge for overlap uses
A₀ = 2 log 2 / 0.173, not the physical multiplier A = 11.48.
-/
namespace JointEntropy

/-- For a normalized base at least x, use p ≤ 56/9 and compare integer powers
of rational endpoints. Neither the exponent nor the base is sampled. -/
private theorem mid_lower {p x y t : ℝ} (hp : p ∈ Set.Icc (5 : ℝ) 6.21)
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) (hy : 0 ≤ y) (ht : x ≤ t)
    (hpow : y^9 ≤ x^56) : y ≤ t^p := by
  calc
    y ≤ x^((56:ℝ)/9) := by
      apply (Real.rpow_le_rpow_iff hy (Real.rpow_nonneg hx.1.le _) (by norm_num : (0:ℝ) < 9)).mp
      rw [← Real.rpow_mul hx.1.le, div_mul_cancel₀ _ (by norm_num : (9:ℝ) ≠ 0)]
      norm_num
      exact hpow
    _ ≤ x^p := Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by linarith only [hp.2])
    _ ≤ t^p := Real.rpow_le_rpow hx.1.le ht (by linarith only [hp.1])

/-- The same endpoint share works throughout the closed exponent window. -/
theorem mid_share {p : ℝ} (hp : p ∈ Set.Icc (5:ℝ) 6.21) :
    let A₀ := 2*Real.log 2/0.173
    8 < A₀ ∧ A₀+2 < 11.48 ∧ 0.52 < ((A₀+2)/11.48)^p + (1-1/A₀)*(A₀/11.48)^p ∧
    0.52*(11.48:ℝ)^p ≤ (A₀+2)^p + A₀^p - 1 := by
  intro A₀
  have hmin : 8.0132 ≤ A₀ := by
    unfold A₀
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.173)]
    linarith only [Real.log_two_gt_d9]

  have hA : 0 < A₀ := by linarith only [hmin]
  have hB : (0:ℝ) < 11.48 := by norm_num
  have hbig : 0.427 ≤ ((A₀+2)/11.48)^p :=
    mid_lower (x := 0.8722) hp (by norm_num) (by norm_num)
      ((le_div_iff₀ hB).mpr (by linarith only [hmin])) (by norm_num)
  have hsmall : 0.1067 ≤ (A₀/11.48)^p :=
    mid_lower (x := 0.698) hp (by norm_num) (by norm_num)
      ((le_div_iff₀ hB).mpr (by linarith only [hmin])) (by norm_num)
  refine ⟨by linarith only [hmin], ?_, ?_, ?_⟩
  · unfold A₀
    rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by norm_num : (0:ℝ) < 0.173)]
    linarith only [Real.log_two_lt_d9]
  · have hfac : 0.875 ≤ 1-1/A₀ := by
      rw [le_sub_comm, div_le_iff₀ hA]
      linarith only [hmin]
    linarith only [hbig, mul_le_mul hfac hsmall (by norm_num) (by linarith only [hfac])]
  · have hunit : ((1:ℝ)/11.48)^p ≤ 0.001 := by
      calc
        _ ≤ ((1:ℝ)/11.48)^(5:ℝ) := Real.rpow_le_rpow_of_exponent_ge
          (by norm_num) (by norm_num) hp.1
        _ ≤ _ := by norm_num
    rw [Real.div_rpow (by positivity) hB.le] at hbig
    rw [Real.div_rpow hA.le hB.le] at hsmall
    rw [Real.div_rpow zero_le_one hB.le, Real.one_rpow] at hunit
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hB p)).mp
    rw [sub_div, add_div]
    linarith only [hbig, hsmall, hunit]

variable {p z : ℝ}

/-- At fixed other coordinates, only the increment above w(0) is multiplied
by 0.52. The lower bound on g still uses the original overlap coefficient. -/
theorem mid_endpoint_payment {c Y l g v : ℝ}
    (hp : p ∈ Set.Icc (5:ℝ) 6.21) (hc : 0 ≤ c) (hY : 0 ≤ Y)
    (hv : 0 ≤ v) (hl : v ≤ l/2) (hg : (2*Real.log 2/0.173)*v ≤ g) :
    let w := endpointWeight p c Y
    w (l-v) + 0.52*w (11.48*v) + (1-0.52)*w 0 ≤ w (l+g) + w g := by
  obtain ⟨hA₀, _, _, hshare⟩ := mid_share hp
  exact endpoint_payment (by linarith only [hp.1]) hc hY (by linarith only [hA₀])
    (by norm_num) (by norm_num) hshare hv hl hg

/-- The auxiliary height v/η is used only for wΛ, not for the first layer. -/
theorem mid_auxiliary_payment {c Y l g v : ℝ}
    (hp : p ∈ Set.Icc (5:ℝ) 6.21) (hc : 0 ≤ c) (hY : 0 ≤ Y)
    (hv : 0 ≤ v) (hl : v ≤ l/2) (hg : (2*Real.log 2/0.173)*v ≤ g) :
    let w := endpointWeight p c Y
    let wΛ := fun x ↦ w ((0.818*11.48)*x)
    w (l-v) + w 0 + 0.52*(wΛ (v/0.818) - w 0) ≤ w (l+g) + w g := by
  intro w wΛ
  have heq : wΛ (v/0.818) = w (11.48*v) := by
    unfold wΛ
    rw [show 0.818*11.48*(v/0.818) = 11.48*v by ring]
  rw [heq]
  have h := mid_endpoint_payment hp hc hY hv hl hg
  unfold w
  linarith only [h]

/-- Price and rate checks independent of the height estimates. The first
comparison is only the conversion factor for the exponent-6 bound. -/
theorem mid_caps :
    (0.775284724:ℝ)*5.21/5 < 0.81 ∧
    (8:ℝ)/3*0.173 < 1/2 ∧ 0.65 < (1:ℝ)-2*0.173 ∧
    1+0.173+Real.log 2 < 1.867 ∧ rate 0.173 ∈ Set.Ioo (0:ℝ) (1/8) ∧
    (1:ℝ)/rate 0.173 = 2*Real.log 2/0.173 ∧
    4*Real.log 2*0.377 < 1+0.377 ∧ 4*Real.log 2*0.431 < 1+0.431 ∧
    (0.818:ℝ)*11.48 ∈ Set.Ioo (9.3:ℝ) 9.4 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by linarith only [Real.log_two_lt_d9],
    rate_strict_bounds (by norm_num), ?_, by linarith only [Real.log_two_lt_d9],
    by linarith only [Real.log_two_lt_d9], by norm_num⟩
  rw [rate, one_div, inv_div]

/-- Uniform change-of-variable enclosure on the finite large-height interval.
No assumption on which side of 1 the actual base Λ/z lies on is needed. -/
theorem mid_scale_coverage (hp : p ∈ Set.Icc (5:ℝ) 6.21)
    (hz : z ∈ Set.Icc (2.05:ℝ) 32) :
    (0.818*11.48/z)^p ∈ Set.Ioo (1/16384:ℝ) 65536 := by
  have hz0 : 0 < z := by linarith only [hz.1]
  have hp0 : 0 ≤ p := by linarith only [hp.1]
  have hp7 : p ≤ 7 := by linarith only [hp.2]
  constructor
  · calc
      (1:ℝ)/16384 < (0.818*11.48/32:ℝ)^(7:ℝ) := by norm_num
      _ ≤ (0.818*11.48/32:ℝ)^p :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp7
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) (div_le_div_of_nonneg_left
        (by norm_num) hz0 hz.2) hp0
  · calc
      _ ≤ (0.818*11.48/2.05:ℝ)^p := Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hz.1) hp0
      _ ≤ (0.818*11.48/2.05:ℝ)^(7:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hp7
      _ < _ := by norm_num

private theorem adjacent_dyadic (x : ℝ) (k : ℕ) (hx : 1 ≤ x) (hk : x < 2^k) :
    ∃ j : ℕ, j < k ∧ x ∈ Set.Icc (2^j) (2^(j+1)) := by
  induction k with
  | zero => rw [pow_zero] at hk; exact (hk.not_ge hx).elim
  | succ k ih =>
    rcases lt_or_ge x (2^k) with h | h
    · obtain ⟨j, hj, hm⟩ := ih h
      exact ⟨j, Nat.lt_succ_of_lt hj, hm⟩
    · exact ⟨k, Nat.lt_succ_self k, h, hk.le⟩

/-- Index j corresponds to the initial closed cell between 2^(j-14)
and 2^(j-13) in the cover. No verification of an individual cell is implied. -/
theorem mid_dyadic_cover (hp : p ∈ Set.Icc (5:ℝ) 6.21)
    (hz : z ∈ Set.Icc (2.05:ℝ) 32) :
    ∃ j : Fin 30, (0.818*11.48/z)^p ∈
      Set.Icc (2^j.val/16384:ℝ) (2^(j.val+1)/16384) := by
  obtain ⟨hx, hx'⟩ := mid_scale_coverage hp hz
  obtain ⟨j, hj, h₁, h₂⟩ := adjacent_dyadic ((0.818*11.48/z)^p * 16384) 30
    (by linarith only [hx]) (by norm_num; linarith only [hx'])
  exact ⟨⟨j, hj⟩, (div_le_iff₀ (by norm_num : (0:ℝ) < 16384)).mpr h₁,
    (le_div_iff₀ (by norm_num : (0:ℝ) < 16384)).mpr h₂⟩

end JointEntropy
