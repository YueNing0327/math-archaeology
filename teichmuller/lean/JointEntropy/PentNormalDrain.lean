import JointEntropy.QuartRoute
open Set Teichmuller
namespace JointEntropy.Grid.Pent
open Quart
theorem drain_three (R : Table 3) (t : Pt 3) (hq : ∀ i j, i ≠ j → 0 < R i j)
    (ht : ∀ i, 0 ≤ t i) : ∃ (r : Pt 3) (l : Fin 3), (∀ i, r i ∈ Icc 0 (t i)) ∧ r l = t l ∧
      ∀ i, (∑ j, r i * R i j) = ∑ j, r j * R j i := by
  obtain ⟨u,hu,he⟩ := Mix.stationary hq
  obtain ⟨l,hl⟩ := Finite.exists_min (fun i => t i / u i)
  refine ⟨fun i => t l / u l * u i,l,fun i => ⟨mul_nonneg (div_nonneg (ht l) (hu l).le) (hu i).le,
    (le_div_iff₀ (hu i)).mp (hl i)⟩,div_mul_cancel₀ _ (hu l).ne',fun i => ?_⟩
  simp only [mul_assoc]
  rw [← Finset.mul_sum,he i,Finset.mul_sum]

private theorem motion (Q : Table 4) (u X Y t : Pt 4)
    (hb : ∀ i, Y i + (∑ j, t i * Q i j) = X i + ∑ j, t j * Q j i) :
    (∑ i, t i * Mix.motion Q u i) = ∑ i, (Y i-X i)*u i := by
  simp only [Mix.motion,Finset.mul_sum,← mul_assoc,mul_sub,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => t i * Q i j * u j), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul,← Finset.sum_mul]
  linarith only [congrArg (fun z => z*u i) (hb i)]

theorem drain_bound (Q A C : Table 4) (X Y W t N D E F : Pt 4) (k : Fin 4)
    (hq : ∀ i j, i ≠ j → 0 < Q i j) (hz : ∀ i, Q i i = 0)
    (hx : ∀ i, 0 ≤ X i) (hy : ∀ i, 0 ≤ Y i) (ht : ∀ i, 0 ≤ t i) (hk : t k = 0)
    (hb : ∀ i, Y i + (∑ j, t i * Q i j) = X i + ∑ j, t j * Q j i)
    (ha : ∀ i, (∑ j, Q i j * A i j) ≤ W i) (hc : ∀ i, (∑ j, Q i j * C i j) ≤ W i)
    (hlocal : Local (fun i j => A (k.succAbove i) (k.succAbove j)))
    (hlinks : Links (fun i j => C (k.succAbove i) (k.succAbove j)) (N ∘ k.succAbove)
      (D ∘ k.succAbove) (E ∘ k.succAbove))
    (hef : ∀ i, E i ≤ F i) (hn : N k ≤ F k)
    (hae : ∀ i, i ≠ k → E i ≤ A i k+F k) (hce : ∀ i, i ≠ k → E i ≤ C i k+F k) :
    (∑ i, X i*N i) ≤ ∑ i, (Y i*F i+t i*W i) := by
  let g := k.succAbove
  let R : Table 3 := fun i j => Q (g i) (g j)
  have hR (i j : Fin 3) (h : i ≠ j) : 0 < R i j :=
    hq _ _ (fun he => h (Fin.succAbove_right_injective he))
  obtain ⟨r,l,hr,hl,he⟩ := drain_three R (t ∘ g) hR (fun i => ht (g i))
  obtain ⟨u,hu⟩ := internal _ hlocal.1 hlocal.2.1 hlocal.2.2
  obtain ⟨hd,hp,h₁,h₂,h₃,h₄⟩ := hlinks
  obtain ⟨v,hv,hs⟩ := sink l _ _ _ _ hd hp h₁ h₂ h₃ h₄
  let f : Pt 4 := k.insertNth (F k) v
  have fk : f k = F k := Fin.insertNth_apply_same ..
  have fi (i) : f (g i) = v i := Fin.insertNth_apply_succAbove ..
  have hf (i) : N i ≤ f i ∧ f i ≤ F i := by
    by_cases h : i = k
    · subst i;rw [fk];exact ⟨hn,le_rfl⟩
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
    rw [show f (k.succAbove j) = v j from fi j]
    exact ⟨(hv j).1,(hv j).2.trans (hef _)⟩
  have hq0 (i j) : 0 ≤ Q i j := by
    by_cases h : i=j
    · subst j;exact (hz i).ge
    exact (hq _ _ h).le
  have row (i : Fin 3) (B : Table 4) (w : Pt 3)
      (hi : ∀ j, w i ≤ B (g i) (g j)+w j) (hex : E (g i) ≤ B (g i) k+F k)
      (hb' : (∑ j, Q (g i) j * B (g i) j) ≤ W (g i)) :
      -Mix.motion Q f (g i)+Mix.motion R v i-Mix.motion R w i ≤ W (g i) := by
    have hm : Mix.motion Q f (g i) = Q (g i) k*(F k-v i)+Mix.motion R v i := by
      rw [Mix.motion,Fin.sum_univ_succAbove _ k,fk,fi]
      change _ + (∑ j, Q (g i) (g j)*(f (g j)-v i)) = _
      simp_rw [fi];rfl
    rw [hm]
    apply le_trans _ hb'
    rw [Fin.sum_univ_succAbove _ k,show -(Q (g i) k*(F k-v i)+Mix.motion R v i)+Mix.motion R v i-Mix.motion R w i =
      Q (g i) k*(v i-F k)+(-Mix.motion R w i) by ring]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr ((hv i).2.trans hex)) (hq0 _ _)
    rw [Mix.motion,← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith only [hi j]) (hq0 (g i) (g j))
  have pay (i : Fin 3) :
      -(t (g i)*Mix.motion Q f (g i))+r i*Mix.motion R v i-r i*Mix.motion R u i ≤ t (g i)*W (g i) := by
    have hA := row i A u (hu i) (hae _ (k.succAbove_ne i)) (ha _)
    have hmul := mul_le_mul_of_nonneg_left hA (hr i).1
    by_cases h : l = i
    · subst i;change r l = t (g l) at hl;rw [hl] at hmul ⊢;linarith only [hmul]
    have hC := row i C v (fun j => hs i j h) (hce _ (k.succAbove_ne i)) (hc _)
    have hh : r i ≤ t (g i) := (hr i).2
    linarith only [hmul,mul_le_mul_of_nonneg_left hC (sub_nonneg.mpr hh)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => pay i
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Mix.stationary_motion_zero he v,
    Mix.stationary_motion_zero he u,Finset.sum_neg_distrib,add_zero,sub_zero] at hsum
  have hm : -(∑ i, t i * Mix.motion Q f i) ≤ ∑ i, t i*W i := by
    rw [Fin.sum_univ_succAbove _ k,Fin.sum_univ_succAbove (fun i => t i*W i) k,hk,
      zero_mul,zero_mul,zero_add,zero_add];exact hsum
  rw [motion Q f X Y t hb] at hm
  have hu' := Finset.sum_le_sum (s := Finset.univ) fun i _ => add_le_add
    (mul_le_mul_of_nonneg_left (hf i).1 (hx i)) (mul_le_mul_of_nonneg_left (hf i).2 (hy i))
  simp only [sub_mul, Finset.sum_add_distrib,Finset.sum_sub_distrib] at hm hu' ⊢
  linarith only [hm,hu']

end JointEntropy.Grid.Pent
