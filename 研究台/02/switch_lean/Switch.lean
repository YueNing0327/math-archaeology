/- SPDX-License-Identifier: Apache-2.0
   Low-rank detection by contiguous runs of constant inputs.
   Formalization with OpenAI Codex. -/
import Split

noncomputable section
namespace WordProbe
open scoped Classical
variable {V : Type*} {B : Blending V} {T : List V → ℚ}

lemma rest_append_le (a : V) (u v : List V) :
    rest a (u ++ v) ≤ rest a u + 1 + switches v := by
  induction u generalizing a with
  | nil => simpa [switches,rest] using cons_le a v
  | cons b u ih =>
    simp only [List.cons_append,rest]
    have := ih b
    omega

lemma append_le (u v : List V) :
    switches (u ++ v) ≤ switches u + 1 + switches v := by
  cases u with
  | nil => simp [switches]
  | cons x u => exact rest_append_le x u v

lemma triple (h : Affine B T) {x y z : V} {r : List V}
    (nonzero : T (x::y::z::r) ≠ 0) (small : AtMost T 1 (r.length+2) 2) :
    ∃ u : List V, u.length = 3 ∧ switches u ≤ 1 ∧ T (u ++ r) ≠ 0 := by
  obtain ⟨a,b,h'|h'⟩ := merge_three h nonzero small
  · refine ⟨[a,a,b],rfl,?_,h'⟩
    rw [cons_same]
    exact cons_le a [b]
  · refine ⟨[a,b,b],rfl,?_,h'⟩
    have hbb : switches [b,b] = 0 := by simp [switches,rest]
    simpa only [hbb,add_zero] using cons_le a [b,b]

lemma cost_ge {b : List ℕ} (h : Budget T b) (hn : 1 ∉ b) (k : ℕ) (hk : k ∈ b) :
    2 ≤ k := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hk
  have p := (h l k r rfl).1
  have : k ≠ 1 := by intro e; exact hn (e ▸ hk : 1 ∈ l ++ k::r)
  omega

/-- A nonzero word admits a nonzero replacement of the same length whose number
    of switches costs at most a third of the prefix budget, rounded as shown.
    Only cut ranks one and two require a matrix witness. -/
theorem detect {b : List ℕ} {w : List V} (h : Affine B T) (cost : Budget T b)
    (hw : w.length = b.length + 1) (hne : T w ≠ 0) :
    ∃ z : List V, z.length = w.length ∧ T z ≠ 0 ∧ 3 * switches z ≤ b.sum + 1 ∧
        switches z + b.length ≤ b.sum := by
  suffices step : ∀ n : ℕ, ∀ (T : List V → ℚ) (b : List ℕ) (w : List V),
      b.length = n → Affine B T → Budget T b → w.length = b.length+1 → T w ≠ 0 →
      ∃ z : List V, z.length = w.length ∧ T z ≠ 0 ∧ 3 * switches z ≤ b.sum + 1 ∧
        switches z + b.length ≤ b.sum from
    step _ T b w rfl h cost hw hne
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F b w hn aff bound len live
    by_cases one : 1 ∈ b
    · obtain ⟨l,r,rfl⟩ := List.append_of_mem one
      have split := (bound l 1 r rfl).2 (by decide)
      simp only [List.length_append,List.length_cons] at hn len
      let u := w.take (l.length+1)
      let v := w.drop (l.length+1)
      have hu : u.length = l.length+1 := by
        simp only [u,List.length_take]
        omega
      have hv : v.length = r.length+1 := by
        simp only [v,List.length_drop]
        omega
      have huv : F (u++v) ≠ 0 := by simpa [u,v] using live
      obtain ⟨s,hs,fs,cs,ds⟩ := ih _ (show l.length < n by omega) _ l u rfl
        (aff.right v) (bound.right v hv) hu huv
      obtain ⟨t,ht,gt,ct,dt⟩ := ih _ (show r.length < n by omega) _ r v rfl
        (aff.left u) ((show Budget F ((l++[1])++r) by simpa using bound).left u (by simp [hu])) hv huv
      have sn : s ≠ [] := by intro e; simp [e,hu] at hs
      have tn : t ≠ [] := by intro e; simp [e,hv] at ht
      obtain ⟨s',t',ls,lt,fs',gt',c⟩ :=
        glue (aff.right v) (aff.left u) sn tn fs gt
      have su : s'.length = l.length+1 := ls.trans (hs.trans hu)
      have tv : t'.length = r.length+1 := lt.trans (ht.trans hv)
      refine ⟨s'++t',by rw [List.length_append];omega,?_,?_⟩
      · have a : F (s'++v) * F (u++t') ≠ 0 := mul_ne_zero fs' gt'
        rw [← split.cross su tv hu hv] at a
        exact left_ne_zero_of_mul a
      · simp only [List.sum_append,List.sum_cons,List.length_append,List.length_cons]
        omega
    have ge := cost_ge bound one
    cases w with
    | nil => simp at len
    | cons x t =>
      cases b with
      | nil =>
        have : t = [] := by simpa using len
        subst t
        exact ⟨[x],rfl,live,by simp [switches,rest]⟩
      | cons k b =>
        have hk := ge k (by simp)
        by_cases big : 3 ≤ k
        · obtain ⟨s,hs,fs,cs,ds⟩ := ih _ (show b.length < n by simp at hn; omega) _ b t rfl
            (aff.left [x]) (Budget.left (l:=[k]) bound [x] rfl) (by simpa using len) live
          refine ⟨x::s,by simp [hs],fs,?_⟩
          have := cons_le x s
          simp only [List.sum_cons,List.length_cons]
          omega
        have : k = 2 := by omega
        subst k
        cases b with
        | nil =>
          refine ⟨x::t,rfl,live,?_⟩
          cases t with
          | nil => simp at len
          | cons y t =>
            have : t = [] := by simpa using len
            subst t
            have e : switches (x::[y]) ≤ 1 := cons_le x [y]
            simp only [List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
            omega
        | cons j b =>
          have hj := ge j (by simp)
          obtain ⟨y,t,rfl⟩ := List.exists_cons_of_ne_nil
            (show t ≠ [] by intro e; simp [e] at len)
          obtain ⟨z,t,rfl⟩ := List.exists_cons_of_ne_nil
            (show t ≠ [] by intro e; simp [e] at len)
          simp only [List.length_cons] at len hn
          have small : AtMost F 1 (t.length+2) 2 := by
            have eq : t.length+2=(j::b).length+1 := by simp; omega
            rw [eq]
            exact (bound [] 2 (j::b) rfl).2 (by decide)
          obtain ⟨u,lu,cu,fu⟩ := triple aff live small
          cases b with
          | nil =>
            have e : t = [] := by simpa using len
            subst t
            exact ⟨u,by simpa using lu,by simpa using fu,by simp;omega⟩
          | cons i b =>
            have h₁ := ge i (by simp)
            simp only [List.length_cons] at len hn
            obtain ⟨s,hs,fs,cs,ds⟩ := ih _ (show b.length < n by omega) _ b t rfl
              (aff.left u) (Budget.left (l:=[2,j,i]) bound u lu) (by omega) fu
            refine ⟨u++s,by simp [lu,hs];omega,fs,?_⟩
            have := append_le u s
            simp only [List.sum_cons,List.length_cons]
            omega

end WordProbe
