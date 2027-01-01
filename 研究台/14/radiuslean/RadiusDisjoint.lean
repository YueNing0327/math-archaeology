/-
SPDX-License-Identifier: Apache-2.0
The quadratic centers eventually separate, so summing class counts really
counts distinct integer radii, not pairs of radii and witness indices.
-/
import RadiusLift

open Finset
noncomputable section
namespace RadiusPhase

variable {β L : ℝ} {P Q : ℕ} {R : ℕ → ℝ} {keep : Prop}

theorem no_overlap (bp : 0 < β) (L : ℝ) :
    ∃ X₀ : ℝ, 0 ≤ X₀ ∧ ∀ (N n m : ℕ), X₀ < N →
      β*(n:ℝ)^2 < N → (N:ℝ) ≤ β*(n:ℝ)^2+L →
      β*(m:ℝ)^2 < N → (N:ℝ) ≤ β*(m:ℝ)^2+L → n = m := by
  obtain ⟨T,hT⟩ := exists_nat_gt (L/β)
  obtain ⟨B,b,p⟩ := bounded_prefix (fun n => β*(n:ℝ)^2+L) T
  have rule (N x y : ℕ) (large : B < N)
      (lo : (N:ℝ) ≤ β*(x:ℝ)^2+L) (hi : β*(y:ℝ)^2 < N) : y ≤ x := by
    by_contra! h
    have xt : T ≤ x := le_of_not_gt fun e => large.not_ge (lo.trans (p x e))
    have l : L < (x:ℝ)*β := (div_lt_iff₀ bp).mp (hT.trans_le (Nat.cast_le.mpr xt))
    have gap : (x:ℝ)+1 ≤ y := by exact_mod_cast Nat.succ_le_of_lt h
    have sq := pow_le_pow_left₀ (by positivity) gap 2
    linarith only [lo,hi,l,mul_le_mul_of_nonneg_left sq bp.le,
      mul_nonneg (Nat.cast_nonneg x) bp.le,bp]
  exact ⟨B,b,fun N n m large l u l' u' =>
    le_antisymm (rule N m n large u' l) (rule N n m large u l')⟩

theorem decode_class {c d : ℕ × ℕ} {t u : ℕ} (q : 0 < Q) (r : c.1 < Q) (s : d.1 < Q)
    (h : idx Q c t = idx Q d u) (v : valAt P Q c t = valAt P Q d u) : c = d := by
  have e := congrArg (fun n => n % Q) h
  simp only [idx,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt r,Nat.mod_eq_of_lt s] at e
  unfold idx at h
  rw [e] at h
  have f := Nat.mul_left_cancel q (Nat.add_left_cancel h)
  unfold valAt at v
  rw [e,f] at v
  exact Prod.ext e (Nat.add_right_cancel v)

theorem class_unique (bp : 0 < β) (lp : 0 < L) (q : 0 < Q) (rat : β*Q = P)
    (keep : Prop) :
    ∃ X₀ : ℝ, 0 ≤ X₀ ∧ ∀ (N : ℕ), X₀ < N →
      ∀ c ∈ classes β L Q keep, ∀ d ∈ classes β L Q keep,
        trace P Q c N → trace P Q d N → c = d := by
  obtain ⟨B,b,sep⟩ := no_overlap bp L
  refine ⟨B,b,?_⟩
  rintro N large c hc d hd ⟨_,t,et⟩ ⟨_,u,eu⟩
  obtain ⟨r,h,k⟩ := (class_iff bp lp).mp hc
  obtain ⟨s,h',k'⟩ := (class_iff bp lp).mp hd
  have a := et ▸ formula rat c t
  have z := eu ▸ formula rat d u
  apply decode_class q r s _ (et.trans eu.symm)
  apply sep N _ _ large
  · linarith only [a,h]
  · linarith only [a,k.le]
  · linarith only [z,h']
  · linarith only [z,k'.le]

/-- Disjoint union in every sufficiently far moving window. -/
theorem sum_classes (bp : 0 < β) (lp : 0 < L) (q : 0 < Q) (rat : β*Q = P)
    (ex : Expansion β L R) (endpt : Settles β L R keep) :
    ∃ X₀ : ℝ, 0 ≤ X₀ ∧ ∀ X Y : ℝ, X₀ ≤ X → X ≤ Y →
      amount (HitClosed β R) X Y =
        ∑ c ∈ classes β L Q keep, amount (trace P Q c) X Y := by
  obtain ⟨A,a,e⟩ := tail_equiv bp lp q rat ex endpt
  obtain ⟨B,b,u⟩ := class_unique bp lp q rat keep
  refine ⟨max A B,a.trans (le_max_left _ _),?_⟩
  intro X Y hx xy
  have ax := (le_max_left _ _).trans hx
  have bx := (le_max_right _ _).trans hx
  have pos := a.trans ax
  let S := classes β L Q keep
  let F := fun c => window (trace P Q c) X Y
  have disjoint : (S : Set (ℕ × ℕ)).PairwiseDisjoint F := by
    apply pairwiseDisjoint_iff.mpr
    intro c hc d hd h
    obtain ⟨N,hN⟩ := h
    obtain ⟨m,n⟩ := mem_inter.mp hN
    obtain ⟨⟨l,_⟩,tc⟩ := (window_mem pos xy _ _).mp m
    have td := ((window_mem pos xy _ _).mp n).2
    exact u N (bx.trans_lt l) c hc d hd tc td
  have eq : window (HitClosed β R) X Y = S.biUnion F := by
    ext N
    rw [window_mem pos xy,mem_biUnion]
    constructor
    · rintro ⟨⟨l,r⟩,h⟩
      obtain ⟨c,hc,t⟩ := (e N (ax.trans_lt l)).mp h
      exact ⟨c,hc,(window_mem pos xy _ _).mpr ⟨⟨l,r⟩,t⟩⟩
    · rintro ⟨c,hc,t⟩
      obtain ⟨⟨l,r⟩,v⟩ := (window_mem pos xy _ _).mp t
      exact ⟨⟨l,r⟩,(e N (ax.trans_lt l)).mpr ⟨c,hc,v⟩⟩
  unfold amount
  rw [eq,card_biUnion disjoint,Nat.cast_sum]

end RadiusPhase
