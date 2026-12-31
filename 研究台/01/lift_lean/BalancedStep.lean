/-
SPDX-License-Identifier: Apache-2.0
Transport of two complementary real weights over an edge.
Developed with OpenAI Codex.
-/
import Refund

open Finset PI8AProofPI8Reduction
open scoped Classical

namespace DeskLift
noncomputable section
variable {X : Type} [Fintype X]

theorem mass_at {q : F X → ℝ} {s : Y X} {v : F X}
    (nn : ∀ g, 0 ≤ q g) (hf : fits s v) : q v ≤ mass q s := by
  have h : ∀ g ∈ (univ : Finset (F X)), 0 ≤ (if fits s g then q g else 0) := by
    intro g _
    split <;> first | exact nn _ | exact le_rfl
  have le := single_le_sum h (mem_univ v)
  rw [ite_eq_left hf] at le
  exact le

theorem sum_two {A : Menu X} {s : Y X} {z : Tab X} {u v : Y X}
    (nn : ∀ m h, 0 ≤ z m h)
    (hu : u ∈ available A s) (hv : v ∈ available A s) (ne : u ≠ v) :
    mass (z u) s + mass (z v) s ≤ ∑ t ∈ available A s, mass (z t) s := by
  rw [← sum_pair (f:=fun t => mass (z t) s) ne]
  exact sum_le_sum_of_subset_of_nonneg
    (insert_subset hu (singleton_subset_iff.mpr hv)) (fun t _ _ => mass_nonneg (nn t) s)

set_option maxHeartbeats 500000 in
theorem upper_charge {H : Set (F X)} {a b : F X} {j : X} {x y : ℝ}
    {w : Tab X} {B : Menu (Option X)} {s : Y (Option X)}
    (nx : 0 ≤ x) (ny : 0 ≤ y) (total : x + y = 1)
    (ax : w (anchor a j) a = x) (by' : w (anchor b j) b = y)
    (nn : ∀ t g, 0 ≤ balanced w a b j x y t g)
    (aa : B (old (anchor a j))) (bb : B (old (anchor b j))) (add : B (fresh true))
    (agree : ∀ i, i ≠ j → a i = b i)
    (hs : realS (expand H a b) s) (one : (none,true) ∈ s) :
    1 ≤ ∑ t ∈ available B s, mass (balanced w a b j x y t) s := by
  let z := balanced w a b j x y
  have ht : fresh true ∈ available B s := mem_avail.mpr ⟨singleton_subset_iff.mpr one,add⟩
  have eq : mass (z (fresh true)) s =
      reward s (ext true a) y + reward s (ext true b) x := by
    have h : z (fresh true) = blend y x (ext true a) (ext true b) := by simp [z,balanced]
    rw [h,blend_mass]
  have ach : z (old (anchor a j)) (ext true a) = x := by
    rw [old_anchor]
    exact (balanced_anchor _ _ _ _ _ _).1.trans ax
  have bch : z (old (anchor b j)) (ext true b) = y := by
    rw [old_anchor]
    exact (balanced_anchor _ _ _ _ _ _).2.trans by'
  rcases forced_true agree hs one with ⟨fa,fb⟩|⟨sub,fa⟩|⟨sub,fb⟩
  · apply le_trans _ (single_le_sum (f:=fun t => mass (z t) s)
      (fun t _ => mass_nonneg (nn t) s) ht)
    rw [eq,reward,reward,ite_eq_left fa,ite_eq_left fb,add_comm,total]
  · have hm := mem_avail.mpr (And.intro sub aa)
    refine le_trans ?_ (sum_two nn hm ht (old_ne_fresh _ _))
    rw [← total]
    refine add_le_add (le_trans ach.symm.le (mass_at (nn _) fa)) ?_
    change y ≤ mass (z (fresh true)) s
    rw [eq]
    exact (show y = reward s (ext true a) y from (ite_eq_left fa).symm).le.trans
      (le_add_of_nonneg_right (reward_nonneg _ _ nx))
  · have hm := mem_avail.mpr (And.intro sub bb)
    refine le_trans ?_ (sum_two nn hm ht (old_ne_fresh _ _))
    rw [← total, add_comm x y]
    refine add_le_add (le_trans bch.symm.le (mass_at (nn _) fb)) ?_
    change x ≤ mass (z (fresh true)) s
    rw [eq]
    exact (show x = reward s (ext true b) x from (ite_eq_left fb).symm).le.trans
      (le_add_of_nonneg_left (reward_nonneg _ _ ny))

theorem lower_charge {a b : F X} {j : X} {x y : ℝ}
    {w : Tab X} {A : Menu X} {B : Menu (Option X)} {s : Y (Option X)}
    (ab : Extends A B)
    (nx : 0 ≤ x) (ny : 0 ≤ y)
    (ax : w (anchor a j) a = x) (by' : w (anchor b j) b = y)
    (nw : ∀ m g, 0 ≤ w m g)
    (none1 : (none,true) ∉ s) :
    (∑ m ∈ available A (pull s), mass (w m) (pull s)) ≤
      ∑ t ∈ available B s, mass (balanced w a b j x y t) s := by
  let D := available A (pull s)
  let z := balanced w a b j x y
  have nn : ∀ t g, 0 ≤ z t g := balanced_nonneg nw nx ny
  have sub : D.image old ⊆ available B s := by
    intro t ht
    obtain ⟨m,hm,rfl⟩ := mem_image.mp ht
    obtain ⟨ms,ma⟩ := mem_avail.mp hm
    exact mem_avail.mpr ⟨old_iff.mpr ms,ab.keep _ ma⟩
  have eq : (∑ t ∈ D.image old, mass (z t) s) = ∑ m ∈ D, mass (z (old m)) s :=
    sum_image old_inj.injOn
  by_cases zero : (none,false) ∈ s
  · have hf : fresh false ∈ available B s :=
      mem_avail.mpr ⟨singleton_subset_iff.mpr zero,ab.add _⟩
    have ne : fresh false ∉ D.image old := by
      intro h
      obtain ⟨m,_,e⟩ := mem_image.mp h
      exact old_ne_fresh _ _ e
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun t => mass (z t) s)
        (insert_subset hf sub) (fun t _ _ => mass_nonneg (nn t) s))
    rw [sum_insert ne,eq,add_comm]
    exact pay_all nw nx ny ax by' none1 D
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun t => mass (z t) s)
      sub (fun t _ _ => mass_nonneg (nn t) s))
    rw [eq]
    exact sum_le_sum fun m _ => old_without_bit a b j x y nw none1 zero m

theorem balanced_menu {H : Set (F X)} {a b : F X} {j : X}
    {A : Menu X} {B : Menu (Option X)} {w : Tab X} {x y : ℝ}
    (ab : Extends A B) (ha : a ∈ H) (hb : b ∈ H)
    (agree : ∀ i, i ≠ j → a i = b i)
    (aa : A (anchor a j)) (bb : A (anchor b j))
    (hw : Feasible H A w) (ax : w (anchor a j) a = x) (by' : w (anchor b j) b = y)
    (total : x + y = 1) :
    Feasible (expand H a b) B (balanced w a b j x y) := by
  have nx : 0 ≤ x := ax ▸ hw.1 _ _
  have ny : 0 ≤ y := by' ▸ hw.1 _ _
  have nn : ∀ t g, 0 ≤ balanced w a b j x y t g := balanced_nonneg hw.1 nx ny
  refine ⟨nn,?_,?_⟩
  · intro t
    refine Eq.trans ?_ (balanced_total (a:=a) (b:=b) (j:=j) hw.2.1 total t)
    apply sum_congr _ (fun _ _ => rfl)
    exact congrArg (@Finset.univ (F (Option X))) (Subsingleton.elim _ _)
  intro s hs
  by_cases one : (none,true) ∈ s
  · exact upper_charge nx ny total ax by' nn (ab.keep _ aa) (ab.keep _ bb)
      (ab.add _) agree hs one
  · exact (hw.2.2 _ (pull_real ha hb hs)).trans (lower_charge ab nx ny ax by' hw.1 one)

theorem balanced_step {H : Set (F X)} {a b : F X} {j : X}
    {k : ℕ} {w : Tab X} {x y : ℝ} (hk : 1 ≤ k) (ha : a ∈ H) (hb : b ∈ H)
    (agree : ∀ i, i ≠ j → a i = b i) (hw : W H k w)
    (ax : w (anchor a j) a = x) (by' : w (anchor b j) b = y)
    (total : x + y = 1) :
    W (expand H a b) k (balanced w a b j x y) ∧
    balanced w a b j x y (anchor (ext true a) (some j)) (ext true a) = x ∧
    balanced w a b j x y (anchor (ext true b) (some j)) (ext true b) = y := by
  refine ⟨feasible_cap.mp (balanced_menu (cap_extends hk) ha hb agree ?_ ?_
      (feasible_cap.mpr hw) ax by' total),
      (balanced_anchor _ _ _ _ _ _).1.trans ax,(balanced_anchor _ _ _ _ _ _).2.trans by'⟩
  · simpa [cap,anchor] using hk
  · simpa [cap,anchor] using hk

end
end DeskLift
