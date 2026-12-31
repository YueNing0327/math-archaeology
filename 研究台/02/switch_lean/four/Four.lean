/- SPDX-License-Identifier: Apache-2.0 -/
import Prefix

noncomputable section
namespace FourExtra
open WordProbe GridProbe
variable {V : Type*} {B : Blending V}

lemma thin_performance (B : Blending V) (n : ℕ) : Step B n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T b w hn aff cost len live g a ag ga
    obtain ⟨x,w,rfl⟩ := List.exists_cons_of_ne_nil (show w ≠ [] by intro e; simp [e] at len)
    cases b with
    | nil =>
      simp at hn
      have : w=[] := by simpa [← hn] using len
      subst w
      exact peel (m:=1) (a:=x) (u:=[]) ih hn aff cost ag ga
        (by decide) (by decide) (by simp;omega) live (by simp)
    | cons k b =>
      have ck := cost [] k b rfl
      have pos := ck.1
      simp only [List.length_cons] at len hn
      by_cases big : 3 ≤ k
      · exact peel (m:=1) (a:=x) (u:=w) ih hn aff cost ag ga
          (by decide) (by decide) (by omega) live (by intro _;simpa)
      have ok := ck.2 (by omega)
      obtain ⟨y,u,rfl⟩ := List.exists_cons_of_ne_nil (show w ≠ [] by intro e; simp [e] at len;omega)
      rw [List.length_cons] at len
      have lu : u.length=b.length := by omega
      by_cases pair : ∃ z v, v.length=b.length ∧ T (z::z::v) ≠ 0
      · obtain ⟨z,v,hv,nz⟩ := pair
        cases b with
        | nil =>
          exact peel (m:=2) (a:=z) (u:=v) ih hn aff cost ag ga
            (by decide) (by decide) (by omega) nz (by simp at hv; simp [hv])
        | cons j r =>
          have cj := cost [k] j r rfl
          have pj := cj.1
          by_cases p : 3 ≤ k+j
          · exact peel (m:=2) (a:=z) (u:=v) ih hn aff cost ag ga
               (by decide) (by decide) (by omega) nz (by intro _;simpa using p)
          have : j=1 := by omega
          subst j
          obtain ⟨c,l,rfl⟩ := List.exists_cons_of_ne_nil (show v ≠ [] by intro e; simp [e] at hv)
          simp only [List.length_cons] at hv hn
          have step : AtMost T 2 (l.length+1) 1 := by
            rw [show l.length=r.length by omega]
            exact cj.2 (by omega)
          obtain ⟨z',zz⟩ := triangular aff nz step
          apply peel (b:=k::1::r) (m:=3) (a:=z') (u:=l) ih hn aff cost ag ga
            (by decide) (by decide) (by omega) zz
          intro more
          cases r with
          | nil =>
            simp at hv
            exact (more hv).elim
          | cons i t =>
            have pi := (cost [k,1] i t rfl).1
            simp; omega
      have zero (c : V) (r : List V) (hr : r.length=b.length) : T (c::c::r) = 0 := by
        by_contra nz
        exact pair ⟨c,r,hr,nz⟩
      have k2 : k=2 := by
        by_contra ne
        have : k=1 := by omega
        subst k
        have neg : T (x::y::u) + T (y::x::u) = 0 :=
          aff.skew [] u (fun a => zero a _ lu) _ _
        have minor := ok.cross (x:=[x]) (y:=y::u) (u:=[y]) (v:=x::u)
          rfl (by simp [lu]) rfl (by simp [lu])
        simp only [List.singleton_append,zero _ _ lu,zero_mul] at minor
        exact live (by linarith [(mul_eq_zero.mp minor).resolve_left live])
      subst k
      obtain ⟨c,cg,co⟩ := sync ag (aff.right (y::u)) 1 1 (x:=a) (y:=x) ga live
      have ct : T (c::y::u) ≠ 0 := co
      cases b with
      | nil =>
        simp at lu
        subst u
        exact ⟨c,1,[(1,y)],by decide,by decide,by simp [Thin],rfl,cg,ct,by simp⟩
      | cons j r =>
        have pj := (cost [2] j r rfl).1
        simp only [List.length_cons] at lu hn
        have cap : AtMost T 1 (u.length+1) 2 := by rw [lu]; exact ok
        obtain ⟨d,t,s,pt,st,thin,el,hz,nv,price⟩ :=
          ih r.length (by omega) _ r u rfl (aff.left [c,y])
            (Budget.left (l:=[2,j]) cost [c,y] rfl) lu ct _ y ((aff.left [c]).right u) ct
        have valid := skew_split aff (v:=expand ((t,d)::s)) (lu.trans el.symm)
           (fun a w hw => zero a w (hw.trans lu)) cap ct (z:=d) hz nv
        refine ⟨c,1,(t+1,d)::s,by decide,by decide,?_,?_,cg,?_,?_⟩
        · intro i hi
          rcases List.mem_cons.mp hi with eq|mem
          · subst i; simp;omega
          · exact thin i mem
        · simp [expand] at el ⊢
          omega
        · simpa only [expand,List.replicate_succ,List.cons_append,List.replicate_zero,
             List.nil_append] using valid
        · simp;omega

end FourExtra
