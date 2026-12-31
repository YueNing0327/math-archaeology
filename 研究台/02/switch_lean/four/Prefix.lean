/- SPDX-License-Identifier: Apache-2.0 -/
import Protocol

noncomputable section
namespace FourExtra
open WordProbe GridProbe
variable {V : Type*} {B : Blending V} {T : List V → ℚ}

lemma sync {F G : List V → ℚ} (af : Affine B F) (ag : Affine B G)
    (m n : ℕ) {x y : V} (hx : F (List.replicate m x) ≠ 0)
    (hy : G (List.replicate n y) ≠ 0) :
    ∃ t, F (List.replicate m t) ≠ 0 ∧ G (List.replicate n t) ≠ 0 := by
  obtain ⟨f,hf⟩ := along af (fun _ => x) (fun _ => y) (List.replicate m x)
  obtain ⟨g,hg⟩ := along ag (fun _ => x) (fun _ => y) (List.replicate n y)
  have f0 : f.eval 0 ≠ 0 := by rw [hf _ (by simp)];simpa [B.zero]
  have g1 : g.eval 1 ≠ 0 := by rw [hg _ (by simp)];simpa [B.one]
  obtain ⟨s,hs,nf,ng⟩ := together f0 g1
  rw [hf s hs] at nf
  rw [hg s hs] at ng
  exact ⟨B.mix s x y,by simpa using nf, by simpa using ng⟩

lemma triangular (h : Affine B T) {x y : V} {u : List V}
    (live : T (x::x::y::u) ≠ 0) (cap : AtMost T 2 (u.length+1) 1) :
    ∃ z, T (z::z::z::u) ≠ 0 := by
  obtain ⟨z,p,q⟩ := sync (h.right (y::u)) ((h.left [x,x]).right u) 2 1 (x:=x) (y:=y) live live
  have nz : T ([z,z]++(y::u)) * T ([x,x]++z::u) ≠ 0 := mul_ne_zero p q
  rw [← cap.cross (x:=[z,z]) (y:=z::u) (u:=[x,x]) (v:=y::u) rfl rfl rfl rfl] at nz
  exact ⟨z,left_ne_zero_of_mul nz⟩

lemma skew_split (h : Affine B T) {x y : V} {u v : List V} (len : u.length=v.length)
    (sk : ∀ a w, w.length=u.length → T (a::a::w) = 0)
    (cap : AtMost T 1 (u.length+1) 2)
    (live : T (x::y::u) ≠ 0) {z : V}
    (hz : T (x::z::u) ≠ 0) (hv : T (x::y::v) ≠ 0) :
    T (x::z::v) ≠ 0 := by
  have rev (a b : V) (w : List V) (e : w.length=u.length) :
      T (a::b::w) = -T (b::a::w) := by
    have eq : T (a::b::w) + T (b::a::w) = 0 :=
      h.skew [] w (fun c => sk c w e) a b
    linarith
  have det := cap.minor (a:=[x]) (b:=[y]) (c:=[z]) (x:=x::u) (y:=y::u) (z:=x::v)
      rfl rfl rfl rfl rfl (by simp [len])
  simp only [List.singleton_append,sk x u rfl,sk x v len.symm,
    zero_mul,add_zero,zero_add] at det
  rw [rev z x u rfl,rev y x v len.symm,rev z x v len.symm,rev y x u rfl] at det
  intro zero
  rw [zero,neg_zero,mul_zero] at det
  exact mul_ne_zero (mul_ne_zero live (neg_ne_zero.mpr hv)) (neg_ne_zero.mpr hz) det

def Thin (s : Schedule V) := ∀ a ∈ s, 0 < a.1 ∧ a.1 ≤ 4

def Goal (T : List V → ℚ) (b : List ℕ) (g : List V → ℚ) : Prop :=
  ∃ (x : V) (t : ℕ) (s : Schedule V),
    0<t ∧ t≤3 ∧ Thin s ∧ (expand ((t,x)::s)).length = b.length+1 ∧
    g [x] ≠ 0 ∧ T (expand ((t,x)::s)) ≠ 0 ∧ 3*s.length ≤ b.sum+1

def Step (B : Blending V) (n : ℕ) :=
  ∀ (F : List V → ℚ) (b : List ℕ) (w : List V),
    b.length = n → Affine B F → Budget F b → w.length = n+1 → F w ≠ 0 →
    ∀ (g : List V → ℚ) (x : V), Affine B g → g [x] ≠ 0 → Goal F b g

lemma peel {m n : ℕ} {b : List ℕ} {g : List V → ℚ} {a x : V} {u : List V}
    (ih : ∀ d < n, Step B d) (hn : b.length=n)
    (aff : Affine B T) (cost : Budget T b)
    (ag : Affine B g) (gx : g [x] ≠ 0)
    (hm : 0<m) (hm' : m≤3) (len : u.length+m=n+1)
    (ok : T (List.replicate m a ++ u) ≠ 0)
    (paid : u ≠ [] → 3 ≤ (b.take m).sum) : Goal T b g := by
  obtain ⟨z,zg,zo⟩ := sync ag (aff.right u) 1 m (x:=x) (y:=a) gx ok
  by_cases e : u=[]
  · subst u
    exact ⟨z,m,[],hm,hm',by simp [Thin],by simp [expand];simp at len;omega,zg,zo,by simp⟩
  have hu := List.length_pos_iff.mpr e
  have split : Budget T (b.take m ++ b.drop m) := by simpa using cost
  have c := split.left (List.replicate m z) (by simp;omega)
  have co : Affine B (fun _ => (1:ℚ)) := by intro _ _ _ _ _ _;ring
  obtain ⟨y,t,s,pt,st,thin,el,_,nz,price⟩ :=
    ih (b.drop m).length (by simp;omega) _ _ u rfl (aff.left _) c
      (by simp;omega) zo (fun _ => 1) z co one_ne_zero
  refine ⟨z,m,(t,y)::s,hm,hm',?_,?_,zg,nz,?_⟩
  · intro j hj
    rcases List.mem_cons.mp hj with eq|mem
    · subst j;exact ⟨pt,by simp;omega⟩
    · exact thin j mem
  · rw [expand,List.length_append,List.length_replicate,el,List.length_drop]
    omega
  · have sum : (b.take m).sum+(b.drop m).sum=b.sum :=
      by rw [← List.sum_append,List.take_append_drop]
    have := paid e
    rw [List.length_cons]
    omega

end FourExtra
