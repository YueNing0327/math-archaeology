import JointEntropy.HexGeoValueDefs
namespace JointEntropy.Hex.Eval.Check
open JointEntropy.Cert
open JointEntropy.Hex.Check (face)

def pay (pos : Bool) (n U Y T : I) : I :=
  let a := U.high-U.low
  let b := Y.high-Y.low
  let c := T.high-T.low
  let d := if pos then q 0 else (q 1000+n)*q 520+n*face
  (n*face*(a*a)+q 18000*n*(b*b)+d*(c*c))/q 8000

def corner (pos : Bool) (n R m budget : I) (i : ℤ) (h : List I)
    (u y t : I) (offset : ℕ) := (value pos n R m u y t i (h.drop offset)).le budget

def cube (pos : Bool) (n R m cap U Y T : I) (i : ℤ) (h : List I) : Bool :=
  let c := corner pos n R m (cap-pay pos n U Y T) i h
  U.ok && Y.ok && T.ok && (q 0).le U && U.le (q 6932/q 10000) &&
    (R.le (q 0) || U.pos) && (q 0).le Y && (q 0).le T &&
    c U.low Y.low T.low 0 && c U.low Y.low T.high 3 &&
    c U.low Y.high T.low 6 && c U.low Y.high T.high 9 &&
    c U.high Y.low T.low 12 && c U.high Y.low T.high 15 &&
    c U.high Y.high T.low 18 && c U.high Y.high T.high 21

inductive Cut where
  | tip (i : ℤ) (h : List I)
  | bisU (l r : Cut)
  | bisY (l r : Cut)
  | bisT (l r : Cut)

def Cut.ok (p : Bool) (n R m cap U Y T : I) : Cut → Bool
  | .tip i h => cube p n R m cap U Y T i h
  | .bisU l r => l.ok p n R m cap U.left Y T && r.ok p n R m cap U.right Y T
  | .bisY l r => l.ok p n R m cap U Y.left T && r.ok p n R m cap U Y.right T
  | .bisT l r => l.ok p n R m cap U Y T.left && r.ok p n R m cap U Y T.right

def Tiled (p : Bool) (n R m cap U Y T : I) := ∃ t : Cut, t.ok p n R m cap U Y T = true

variable {p : Bool} {n R m cap U Y T : I}

theorem Tiled.bisU (hl : Tiled p n R m cap U.left Y T) (hr : Tiled p n R m cap U.right Y T) :
    Tiled p n R m cap U Y T := by
  obtain ⟨l,hl⟩ := hl
  obtain ⟨r,hr⟩ := hr
  exact ⟨.bisU l r, by rw [Cut.ok, hl, hr]; rfl⟩

theorem Tiled.bisY (hl : Tiled p n R m cap U Y.left T) (hr : Tiled p n R m cap U Y.right T) :
    Tiled p n R m cap U Y T := by
  obtain ⟨l,hl⟩ := hl
  obtain ⟨r,hr⟩ := hr
  exact ⟨.bisY l r, by rw [Cut.ok, hl, hr]; rfl⟩

theorem Tiled.bisT (hl : Tiled p n R m cap U Y T.left) (hr : Tiled p n R m cap U Y T.right) :
    Tiled p n R m cap U Y T := by
  obtain ⟨l,hl⟩ := hl
  obtain ⟨r,hr⟩ := hr
  exact ⟨.bisT l r, by rw [Cut.ok, hl, hr]; rfl⟩

theorem Cut.sound {u y t : ℝ} {c : Cut} (hc : c.ok p n R m cap U Y T = true)
    (hu : U.Holds u) (hy : Y.Holds y) (ht : T.Holds t) :
    ∃ A B C i h, I.Holds A u ∧ I.Holds B y ∧ I.Holds C t ∧ cube p n R m cap A B C i h = true := by
  induction c generalizing U Y T with
  | tip i h => exact ⟨U,Y,T,i,h,hu,hy,ht,hc⟩
  | bisU l r hl hr =>
    rw [Cut.ok, Bool.and_eq_true] at hc
    exact hu.split.elim (fun a => hl hc.1 a hy ht) (fun a => hr hc.2 a hy ht)
  | bisY l r hl hr =>
    rw [Cut.ok, Bool.and_eq_true] at hc
    exact hy.split.elim (fun b => hl hc.1 hu b ht) (fun b => hr hc.2 hu b ht)
  | bisT l r hl hr =>
    rw [Cut.ok, Bool.and_eq_true] at hc
    exact ht.split.elim (hl hc.1 hu hy) (hr hc.2 hu hy)

def band (j : ℤ) : I :=
  if j = 0 then bounds 0 120 else if j = 1 then bounds 120 310
  else ⟨(q 310).lo,6932*10^38,true⟩
def road (p : Bool) : I := if p then q 0 else bounds 0 3000
end JointEntropy.Hex.Eval.Check
