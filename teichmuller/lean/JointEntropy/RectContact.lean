import JointEntropy.RectOpt
import JointEntropy.RectThreshold
import JointEntropy.MidRange

/-!
# Interior contact and strict decrease of the rectangular threshold

The violating widths for exponents just above the threshold stay inside
a fixed compact interval, by the dimension-free logarithmic lower bound.
The closed projection recovers a witness at the exact supremum, not at a
rounded test exponent.
-/

noncomputable section
namespace Teichmuller
open JointEntropy Set

variable {n : ℕ} {p v : ℝ}

/-- Bernoulli's inequality removes the apparent singularity at small widths. -/
theorem heightFactor_le_sub_one (hp : 1 ≤ p) (hv : v ∈ Ioc (0:ℝ) 1) :
    heightFactor p v ≤ p-1 := by
  have hp0 := zero_lt_one.trans_le hp
  have hv0 := hv.1
  have h := one_add_mul_self_le_rpow_one_add (show -1 ≤ -v by linarith only [hv.2]) hp
  rw [← sub_eq_add_neg] at h
  have ha : 0 ≤ 1-1/p := sub_nonneg.mpr ((div_le_one hp0).mpr hp)
  have hb := sub_nonneg.mpr hv.2
  calc
    heightFactor p v ≤ (1-1/p)*(1-v)/v * (p*v) :=
      mul_le_mul_of_nonneg_left (by linarith only [h]) (by positivity)
    _ = (p-1)*(1-v) := by field_simp
    _ ≤ p-1 := mul_le_of_le_one_right (sub_nonneg.mpr hp) (by linarith only [hv0])

private lemma junction {m : ℝ} (hm : 1 < m) :
    m * ((4 / ((2:ℝ)^(2-m)))^(1/m)-1)-1 =
      (m-1) * ((2 / ((2:ℝ)^(2-m)))^(1/(m-1))-1) := by
  have hm0 := zero_lt_one.trans hm
  have hk := sub_pos.mpr hm
  have hp := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) m
  have h₁ : 4 / ((2:ℝ)^(2-m)) = 2^m := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_two]
    field_simp
    ring
  have h₂ : 2 / ((2:ℝ)^(2-m)) = 2^(m-1) := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_sub (by norm_num), Real.rpow_two, Real.rpow_one]
    field_simp
  rw [h₁, h₂, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
    mul_one_div_cancel hm0.ne', mul_one_div_cancel hk.ne', Real.rpow_one]
  ring

/-- The two elementary expressions agree at the moving branch junction. -/
theorem rectCap_continuousOn (hn : 3 ≤ n) :
    ContinuousOn (rectCap n) (Ioi (0:ℝ)) := by
  let m := (n:ℝ)-1
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hm : 1 < m := by unfold m; linarith only [hn']
  have hk := sub_pos.mpr hm
  have hm0 := zero_lt_one.trans hm
  have hval : Continuous (fun x : Ioi (0:ℝ) => x.val) := continuous_subtype_val
  have hdiv (c : ℝ) : Continuous (fun x : Ioi (0:ℝ) => c / x.val) :=
    continuous_const.div hval (fun x => (show 0 < x.val from x.property).ne')
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun x : Ioi (0:ℝ) =>
    if x.val ≤ (2:ℝ)^(2-m) then m*((4/x.val)^(1/m)-1)-1
    else (m-1)*((2/x.val)^(1/(m-1))-1))
  refine Continuous.if_le ?_ ?_ hval continuous_const ?_
  · exact (continuous_const.mul (((hdiv 4).rpow_const
      (fun _ => Or.inr (by positivity))).sub continuous_const)).sub continuous_const
  · exact continuous_const.mul (((hdiv 2).rpow_const
      (fun _ => Or.inr (by positivity))).sub continuous_const)
  · intro x hx
    rw [hx]
    exact junction hm

/-- Both arguments may move at once. A positive exponent suffices for
continuity even when 1-v vanishes. -/
theorem heightFactor_joint_continuous {s : Set (ℝ × ℝ)}
    (hp : ∀ x ∈ s, 0 < x.1) (hv : ∀ x ∈ s, 0 < x.2) :
    ContinuousOn (fun x : ℝ × ℝ => heightFactor x.1 x.2) s := by
  have hdiv : ContinuousOn (fun x : ℝ × ℝ => 1/x.1) s :=
    continuousOn_const.div continuousOn_fst (fun x hx => (hp x hx).ne')
  have hsub : ContinuousOn (fun x : ℝ × ℝ => 1-x.2) s :=
    continuousOn_const.sub continuousOn_snd
  exact (((continuousOn_const.sub hdiv).mul hsub).div continuousOn_snd
    (fun x hx => (hv x hx).ne')).mul (continuousOn_const.sub
      (hsub.rpow continuousOn_fst (fun x hx => Or.inr (hp x hx))))

private lemma width_lower (hn : 3 ≤ n) (hp : p ∈ Icc (1:ℝ) 64)
    (hv : v ∈ Ioc (0:ℝ) 1) (h : rectCap n v ≤ heightFactor p v) : 2/Real.exp 64 ≤ v := by
  have hlog := (log_le_rectCap hn hv).trans (h.trans (heightFactor_le_sub_one hp.1 hv))
  have hx : 2/v ≤ Real.exp 64 := (Real.log_le_iff_le_exp (div_pos (by norm_num) hv.1)).mp
    (by linarith only [hlog, hp.2])
  rw [div_le_iff₀ (Real.exp_pos _), mul_comm]
  exact (div_le_iff₀ hv.1).mp hx

/-- At the exact attained threshold some interior width is a contact.
All widths arising from the right-hand approximation lie in a common compact
interval; taking the closed projection avoids any measurable selection. -/
theorem rect_contact (hn : 3 ≤ n) :
    ∃ v ∈ Ioo (0:ℝ) 1, heightFactor (R n) v = rectCap n v := by
  let S := Icc (R n) 64 ×ˢ Icc (2/Real.exp 64) 1
  let T := {x ∈ S | rectCap n x.2 ≤ heightFactor x.1 x.2}
  have hR : R n ∈ Ico (2:ℝ) 64 := rect_bounds hn
  have hp (x : ℝ × ℝ) (hx : x ∈ S) : 0 < x.1 := by linarith only [hx.1.1, hR.1]
  have hv (x : ℝ × ℝ) (hx : x ∈ S) : 0 < x.2 :=
    lt_of_lt_of_le (by positivity) hx.2.1
  have hs : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hcap : ContinuousOn (fun x : ℝ × ℝ => rectCap n x.2) S :=
    (rectCap_continuousOn hn).comp continuousOn_snd hv
  have ht : IsCompact T := hs.of_isClosed_subset
    (hs.isClosed.isClosed_le hcap (heightFactor_joint_continuous hp hv)) (fun _ h => h.1)
  have hall : Ioc (R n) 64 ⊆ Prod.fst '' T := by
    intro p h
    have hp1 : 1 ≤ p := by linarith only [h.1, hR.1]
    have hbad : ¬ ∀ v ∈ Ioc (0:ℝ) 1, heightFactor p v ≤ rectCap n v :=
      fun htest => h.1.not_ge ((rect_iff hn hp1).mp ⟨hp1, htest⟩)
    push Not at hbad
    obtain ⟨v, hv, hlt⟩ := hbad
    have hl := width_lower hn ⟨hp1, h.2⟩ hv hlt.le
    exact ⟨(p, v), ⟨⟨⟨h.1.le, h.2⟩, hl, hv.2⟩, hlt.le⟩, rfl⟩
  have hclosed := closure_minimal hall (ht.image continuous_fst).isClosed
  rw [closure_Ioc hR.2.ne] at hclosed
  obtain ⟨⟨p,v⟩, hT, he⟩ := hclosed (left_mem_Icc.mpr hR.2.le)
  change p = R n at he
  subst p
  have hv' : v ∈ Ioc (0:ℝ) 1 := ⟨hv _ hT.1, hT.1.2.2⟩
  have htest : RectTest n (R n) := (rect_greatest hn).1
  have heq := le_antisymm (htest.2 _ hv') hT.2
  refine ⟨v, ⟨hv'.1, ?_⟩, heq⟩
  rcases hv'.2.eq_or_lt with h | h
  · subst v
    have he' := (log_le_rectCap hn hv').trans_eq heq.symm
    have hz : Real.log 2 ≤ 0 := by simpa [heightFactor] using he'
    exact False.elim ((Real.log_pos (by norm_num : (1:ℝ)<2)).not_ge hz)
  exact h

/-- A contact at the smaller dimension already violates the larger one. -/
theorem R_strictAntiOn : StrictAntiOn R (Ici 3) := by
  intro n hn N hN hlt
  obtain ⟨v, hv, heq⟩ := rect_contact hn
  have hv' : v ∈ Ioc (0:ℝ) 1 := ⟨hv.1, hv.2.le⟩
  have hcost := rectCap_strictAntiOn hv' hn hN hlt
  have hp : 1 ≤ R n := (show (1:ℝ) ≤ 2 by norm_num).trans (rect_bounds hn).1
  by_contra! h
  exact hcost.not_ge (heq.ge.trans (((rect_iff hN hp).mpr h).2 v hv'))

end Teichmuller
end
