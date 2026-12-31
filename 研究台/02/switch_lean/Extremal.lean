/- SPDX-License-Identifier: Apache-2.0
   Exact staircase examples and optimality of the worst-case switch allowance. -/
import Sharp

noncomputable section
open scoped Classical
namespace WordProbe.Sharp
open Module

/-- A nonzero response on a single level, with all nonzero words requiring at least d switches. -/
structure Need (T : Response) (ℓ d : ℕ) : Prop where
  aff : Affine bernoulli T
  live : ∃ w, T w ≠ 0
  supp : Only T ℓ
  necessary : ∀ w, T w ≠ 0 → d ≤ switches w

lemma seeding : Need seed 0 0 := by
  refine ⟨seed_affine,⟨[],by simp [seed]⟩,?_,by simp⟩
  intro w live
  cases w <;> simp_all [seed]

variable {T : Response} {ℓ d : ℕ}

lemma Need.prepend (h : Need T ℓ d) : Need (pair T) (ℓ+2) (d+1) := by
  obtain ⟨w,hw⟩ := h.live
  refine ⟨pair_affine h.aff,⟨I::O::w,by simpa [pair,I,O] using hw⟩,?_,?_⟩
  · rintro (_|⟨x,(_|⟨y,u⟩)⟩) hu
    · simp [pair] at hu
    · simp [pair] at hu
    · have len := h.supp u (right_ne_zero_of_mul (show (x.val-y.val)*T u ≠ 0 from hu))
      simp [len]
  · rintro (_|⟨x,(_|⟨y,u⟩)⟩) hu
    · simp [pair] at hu
    · simp [pair] at hu
    · have hxy : x ≠ y := by intro e; simp [e,pair] at hu
      have e := h.necessary u (right_ne_zero_of_mul (show (x.val-y.val)*T u ≠ 0 from hu))
      have after : switches u ≤ rest y u := by
        cases u with
        | nil => simp [switches]
        | cons a s =>
          simp only [switches,rest]
          omega
      simp only [switches,rest,hxy,ite_false]
      omega

lemma Need.padding (h : Need T ℓ d) : Need (pad T) (ℓ+1) d := by
  obtain ⟨w,hw⟩ := h.live
  refine ⟨pad_affine h.aff,⟨I::w,hw⟩,?_,?_⟩
  · rintro (_|⟨x,u⟩) hu
    · simp [pad] at hu
    · simp [h.supp _ (show T u ≠ 0 from hu)]
  · rintro (_|⟨x,u⟩) hu
    · simp [pad] at hu
    · have := h.necessary u hu
      cases u with
      | nil => simpa [switches,rest] using this
      | cons y w =>
        simp only [switches,rest] at this ⊢
        omega

lemma costed_pairs (d : ℕ) : ∃ (T : Response) (b : List ℕ),
    b.length+1 = 2*(d+1) ∧ b.sum+1 = 3*(d+1) ∧ Fits T b ∧ Need T (b.length+1) (d+1) := by
  induction d with
  | zero => exact ⟨pair seed,[2],rfl,rfl,fits_one,seeding.prepend⟩
  | succ d ih =>
    obtain ⟨T,b,H,K,F,L⟩ := ih
    exact ⟨pair T,2::1::b,by simp;omega,by simp;omega,fits_pair F,L.prepend⟩

lemma costed (d k : ℕ) : ∃ (T : Response) (b : List ℕ),
    b.length+1 = 2*(d+1)+k ∧ b.sum+1 = 3*(d+1)+k ∧ Fits T b ∧ Need T (b.length+1) (d+1) := by
  induction k with
  | zero => exact costed_pairs d
  | succ k ih =>
    obtain ⟨T,b,H,K,F,L⟩ := ih
    exact ⟨pad T,1::b,by simp;omega,by simp;omega,fits_pad F,L.padding⟩

/-- For every d ≥ 1 and h+1 ≥ 3d, a hidden response of dimension h supported
    on length h+1-d has minimum switch count d, attaining the staircase boundary.
    It is therefore not enough to test just the shortest levels at this switch count. -/
theorem staircase (d h : ℕ) (hd : 0 < d) (budget : 3*d ≤ h+1) :
    ∃ (b : List ℕ) (T : Response),
      finrank ℚ (BlockSpace b) = h ∧ Nonempty (Hidden Letter (BlockSpace b) T) ∧
      Affine bernoulli T ∧ Only T (h+1-d) ∧
      IsLeast {s : ℕ | ∃ w : List Letter, T w ≠ 0 ∧ switches w = s} d := by
  obtain ⟨b',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨T,b,L,K,H,N⟩ := costed b' (h+1-3*(b'+1))
  have dim : finrank ℚ (BlockSpace b) = h := by rw [block_cost];omega
  have supp : Only T (h+1-(b'+1)) := by
    rw [show h+1-(b'+1) = b.length+1 by omega]
    exact N.supp
  let A := build N.supp H
  obtain ⟨w,live⟩ := N.live
  have hw := N.supp w live
  have quiet : Quiet T (b.length+1) := by
    intro u _ hu
    by_contra nz
    exact (Nat.ne_of_lt hu) (N.supp _ nz)
  obtain ⟨z,len,nz,_,cheap⟩ := A.detect N.aff hw quiet live
  have bound := N.necessary _ nz
  refine ⟨b,T,dim,⟨A⟩,N.aff,supp,?_,?_⟩
  · exact ⟨z,nz,by omega⟩
  · rintro _ ⟨u,ok,rfl⟩
    exact N.necessary u ok

end WordProbe.Sharp
