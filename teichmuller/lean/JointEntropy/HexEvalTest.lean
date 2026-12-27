import JointEntropy.HexGeoRows
namespace JointEntropy.Hex.Eval.Check
open JointEntropy.Cert
open JointEntropy.Hex.Check (eqI face)
open JointEntropy.Hex.ReserveMid (maxI)

def tick (j : ℤ) : I := ⟨j*10^34,j*10^34,true⟩
def logD := (q 157).log ⟨-185150947363387*10^28,-185150947363378*10^28,true⟩
def logB := (q 15).log ⟨-419970507787997*10^28,-419970507787988*10^28,true⟩

def feeI (N R h : I) :=
  let a := q 157*N
  if R.le a then R*logD else
    if a.le R then a+R*((R/N).log h-q 1000) else ⟨0,0,false⟩

def timesLog (x y h : I) :=
  if eqI x (q 0) then q 0 else x*(x/y).log h

def duelI (low : Bool) (k K g D R v w : I) (h : List I) :=
  let a := if low then v+R else v-w
  let f := face*g*k
  let t := g*K
  let B := maxI (timesLog (g*k+a) t (hint h 1)-a)
    (timesLog (f+a) t (hint h 2)-f*logF-a)
  if low then B-q 8690*g+R*logB
  else B+(timesLog (w+R) (D*K) (hint h 3)-(w+R))

structure Ticket where
  j : ℕ
  w : ℤ
  h : List I

def pass (g D S k K W n : I) (pos low : Bool) (m b : ℤ) (e : Ticket) : Bool :=
  let r := row e.j
  let v := if pos then q 1000-r.R+r.m else q 0
  let t := if pos then q 38 else q 0
  let w := tick e.w
  let F := feeI ((q 1000+n)*g) r.R (hint e.h 0)
  let d := duelI low k K g D r.R v w e.h
  decide (r.tagged = pos ∧ r.idx = b ∧ r.slope = m ∧ r.first ≤ r.last ∧
    0 ≤ r.rate ∧ r.rate ≤ 2000 ∧ (pos = true → r.rate ≤ 1000) ∧
    (b = 0 → r.rate = 0)) && (q 0).le w && w.le (q 2000*g) &&
    (q 2157+face*W-S+r.ceiling n+F+d).le (-t)

def fees (g D S k K W n : I) (pos : Bool) (m : ℤ) (e : List Ticket) : Bool :=
  match e with
  | a::b::c::d::f::h::_ =>
    pass g D S k K W n pos false m 0 a && pass g D S k K W n pos true m 0 b &&
    pass g D S k K W n pos false m 1 c && pass g D S k K W n pos true m 1 d &&
    pass g D S k K W n pos false m 2 f && pass g D S k K W n pos true m 2 h
  | _ => false

def board (g D S k K W n : I) (e : List Ticket) :=
  fees g D S k K W n false 0 e && fees g D S k K W n true 0 (e.drop 6) &&
    fees g D S k K W n true 5000 (e.drop 12) && fees g D S k K W n true 10472 (e.drop 18)

def node (g D S k K W : I) (e : List Ticket) :=
  let d := (q 1000+g)*D
  g.pos && D.pos && (q 2000).le k && K.pos && K.le k &&
    board g d S k K W (q 0) e && board g d S k K W ((k-q 1000).cap (q 9000)) (e.drop 24)
end JointEntropy.Hex.Eval.Check
