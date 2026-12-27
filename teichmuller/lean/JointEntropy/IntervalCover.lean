import JointEntropy.IntervalCells

/-! Both sons must pass. The shared endpoint belongs to both. -/
namespace JointEntropy.Cert

inductive Tree where
  | leaf (h : List I)
  | splitZ (l r : Tree)
  | splitP (l r : Tree)

def I.left (a : I) : I := ⟨a.lo, (a.lo+a.hi)/2, a.ok⟩
def I.right (a : I) : I := ⟨(a.lo+a.hi)/2, a.hi, a.ok⟩

def Tree.check (f : I → I → List I → Bool) (z p : I) : Tree → Bool
  | .leaf h => f z p h
  | .splitZ l r => l.check f z.left p && r.check f z.right p
  | .splitP l r => l.check f z p.left && r.check f z p.right

theorem I.Holds.split {a : I} {x : ℝ} (hx : a.Holds x) :
    a.left.Holds x ∨ a.right.Holds x := by
  rcases le_total x (v ((a.lo+a.hi)/2)) with h|h
  · exact Or.inl fun ha => ⟨(hx ha).1, h⟩
  · exact Or.inr fun ha => ⟨h, (hx ha).2⟩

theorem Tree.sound {f : I → I → List I → Bool} {Z P : I} {z p : ℝ}
    {t : Tree} (ht : t.check f Z P = true) (hz : Z.Holds z) (hp : P.Holds p) :
    ∃ A B h, I.Holds A z ∧ I.Holds B p ∧ f A B h = true := by
  induction t generalizing Z P with
  | leaf h => exact ⟨Z, P, h, hz, hp, ht⟩
  | splitZ l r hl hr =>
    rw [Tree.check, Bool.and_eq_true] at ht
    exact hz.split.elim (fun h => hl ht.1 h hp) (fun h => hr ht.2 h hp)
  | splitP l r hl hr =>
    rw [Tree.check, Bool.and_eq_true] at ht
    exact hp.split.elim (hl ht.1 hz) (hr ht.2 hz)

def bounds (lo hi : ℤ) : I := ⟨(q lo).lo, (q hi).hi, true⟩
def dyadic (j : ℕ) : I :=
  ⟨S/16384 * 2^j, S/16384 * 2^(j+1), true⟩

theorem bounds_holds {x : ℝ} {lo hi : ℤ} (hx : x ∈ Set.Icc ((lo:ℝ)/1000) (hi/1000)) :
    (bounds lo hi).Holds x :=
  fun _ => ⟨((holds_q lo) rfl).1.trans hx.1, hx.2.trans ((holds_q hi) rfl).2⟩

theorem dyadic_holds {x : ℝ} {j : ℕ} (hx : x ∈ Set.Icc ((2:ℝ)^j/16384) (2^(j+1)/16384)) :
    (dyadic j).Holds x := by
  have he (m : ℕ) : v (S/16384*2^m) = (2:ℝ)^m / 16384 := by
    have h : S/16384 = (61035156250000000000000000000000000000:ℤ) := by decide +kernel
    rw [v, h]
    norm_num [S]
    ring
  intro _
  simpa only [dyadic, he, Set.mem_Icc] using hx

def Covered (f : I → I → List I → Bool) (Z P : I) :=
  ∃ t : Tree, t.check f Z P = true

theorem Covered.splitZ {f : I → I → List I → Bool} {Z P : I}
    (hl : Covered f Z.left P) (hr : Covered f Z.right P) : Covered f Z P := by
  obtain ⟨l,hl⟩ := hl
  obtain ⟨r,hr⟩ := hr
  exact ⟨.splitZ l r, by rw [Tree.check, hl, hr]; rfl⟩

theorem Covered.splitP {f : I → I → List I → Bool} {Z P : I}
    (hl : Covered f Z P.left) (hr : Covered f Z P.right) : Covered f Z P := by
  obtain ⟨l,hl⟩ := hl
  obtain ⟨r,hr⟩ := hr
  exact ⟨.splitP l r, by rw [Tree.check, hl, hr]; rfl⟩

theorem Covered.sound {f : I → I → List I → Bool} {Z P : I} {z p : ℝ}
    (ht : Covered f Z P) (hz : Z.Holds z) (hp : P.Holds p) :
    ∃ A B h, I.Holds A z ∧ I.Holds B p ∧ f A B h = true :=
  ht.elim fun _ h => Tree.sound h hz hp

end JointEntropy.Cert

