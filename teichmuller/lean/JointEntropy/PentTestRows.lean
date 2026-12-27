import JointEntropy.PentCredit
import JointEntropy.PentCreditRealRows
import JointEntropy.PentWallRowsDefs

noncomputable section
open Set Teichmuller JointEntropy.Five JointEntropy.PentCredit
namespace JointEntropy.Grid.PentWall
variable {m : ℕ} {p r U : ℝ} {a : Table 5}

theorem from_envelope {α : Type} (w : Walls α) {T W c g z : ℝ}
    (hT : 0 < T) (hW : 0 < W) (hc : 0 ≤ c) (hz : z ∈ Icc 0 w.Q)
    (h : Envelope (c/T) (W/T) (w.Q/T) (w.J/W) (forwardNeed w.Q w.U z) g)
    (hcapa : ∀ β, 0 ≤ β → ∀ E, β*w.Q*w.C E + w.J*w.D E ≤
      M (β*(w.Q/T)) (w.J/W) * w.Z E) : RowTests w g c z := by
  have ht {β B : ℝ} (hb : 0 ≤ β) (he : Paid g (c/T) (W/T) (w.Q/T) (w.J/W) β B) :
      RowTest w g c β B := by
    refine ⟨T,W/T,M (β*(w.Q/T)) (w.J/W),hT,div_pos hW hT,?_⟩
    dsimp only
    rw [div_mul_cancel₀ _ hT.ne']
    rcases he with he|⟨hm,he⟩
    · exact .inl he
    exact .inr ⟨⟨add_nonneg (le_max_of_le_right h.jp.le) (Real.sqrt_nonneg _),hm⟩,hcapa β hb,he⟩
  refine ⟨hc,hz,ht le_rfl h.first,fun hu => ht le_rfl (h.second hu),
    fun hu => ht ?_ (h.third hu),fun hu => ht ?_ (h.fourth hu)⟩
  · exact div_nonneg (by linarith only [h.angle.2]) (by norm_num)
  · exact div_nonneg (by linarith only [h.angle.2]) (by norm_num)

private theorem coord (ha : Positive a) (hp : 1 < p) (k : Fin 5) (i : Fin 4) (j : Fin 3) :
    core a k i ((crossIndex k i).succAbove j) = (unitPrice a p k i j / selfScale a k i p)^p := by
  rw [core,relative,side_eq,unitPrice,selfScale,← Real.div_rpow (ha _ _).le (ha _ _).le,
    ← Real.rpow_mul (div_nonneg (ha _ _).le (ha _ _).le),one_div_mul_cancel (by linarith : p ≠ 0),
    Real.rpow_one]

private theorem mean_pos (ha : Positive a) (hp : 1 < p) (k : Fin 5) (i : Fin 4) (j : Fin 3) :
    0 < qMean p (core a k i) ((crossIndex k i).succAbove j) := by
  have h : axis k i ≠ Grid.side k i j := by rw [← side_eq]; exact Fin.ne_succAbove _ _
  have hm := Mix.marginal_pos ha hp h
  rw [side_marginal ha hp] at hm
  exact pos_of_mul_pos_right hm (Real.rpow_nonneg (ha _ _).le _)

set_option maxHeartbeats 800000 in
theorem row_test [NeZero m] (ha : Positive a) (hp : 1 < p) (hu : p ≤ 9.411)
    (hreal : RealRows p) (hr : 0 < r) (k : Fin 5) (i : Fin 4) {j l : Fin 3} (hjl : j ≠ l)
    (hU : 0 < U) (hQ : U ≤ r*marginal a p (axis k i) (Grid.side k i j)) :
    RowTests (walls (m := m) ha hp hr.le k i hjl hU hQ) (gamma p) (r*selfScale a k i p)
      (r*hat a p k i j) := by
  let F := unitPrice a p k i j
  let J := unitPrice a p k i l
  let S := selfScale a k i p
  have hF : 0 < F := Real.rpow_pos_of_pos (ha _ _) _
  have hJ : 0 < J := Real.rpow_pos_of_pos (ha _ _) _
  have hS : 0 < S := Real.rpow_pos_of_pos (ha _ _) _
  have hz := hat_bounds ha hp k i j
  have hb : r*hat a p k i j ∈ Icc 0 (r*marginal a p (axis k i) (Grid.side k i j)) :=
    ⟨mul_nonneg hr.le hz.1,mul_le_mul_of_nonneg_left hz.2 hr.le⟩
  apply from_envelope _ (mul_pos hr hF) (mul_pos hr hJ) (mul_nonneg hr.le hS.le) hb _
    (fun _ hβ E => capacity_test ha hp hu hr k i hjl hU hQ hβ E)
  let u := forwardNeed (r*marginal a p (axis k i) (Grid.side k i j)) U (r*hat a p k i j)
  obtain ⟨h₁,h₂,h₃⟩ := forwardNeed_bounds hU hQ hb
  have he : u*qMean p (core a k i) ((crossIndex k i).succAbove j) ≤
      qHat p (core a k i) ((crossIndex k i).succAbove j) := by
    have h := (le_div_iff₀ (hU.trans_le hQ)).mp h₂
    change u * _ ≤ _ at h
    rw [side_marginal ha hp,hat,← mul_assoc r,← mul_assoc r,mul_left_comm u] at h
    exact le_of_mul_le_mul_left h (mul_pos hr hS)
  have eq1 : 1/(S/F) = F/S := by field_simp
  have eq2 : (J/F)/(S/F) = J/S := by field_simp
  have hh := hreal ((crossIndex k i).succAbove j) ((crossIndex k i).succAbove l)
    (fun h => hjl (Fin.succAbove_right_injective h)) (relative_nonneg ha _)
    (div_pos hS hF) (div_pos hJ hF) (by rw [eq1]; exact coord ha hp k i j)
    (by rw [eq2]; exact coord ha hp k i l) (mean_pos ha hp k i j) (mean_pos ha hp k i l)
    ⟨h₁,h₂.trans h₃⟩ he

  rw [show (S/F)/(J/F) = S/J by field_simp] at hh
  simp only [walls,mul_div_mul_left _ _ hr.ne']
  simpa only [u,S,side_marginal ha hp,core,div_mul_eq_mul_div] using hh

theorem tests (hreal : RealRows p) (hu : p ≤ 9.411) (m : ℕ) [NeZero m] (a : Table 5)
    (k : Fin 5) (r : Pt 4) (e : Order4) (U : ℝ) : TestRows m a p k r e U := by
  intro ha hp hr hU hf i
  exact row_test ha hp hu hreal (hr (e i)) k (e i) (distinct e i) hU _

end JointEntropy.Grid.PentWall
