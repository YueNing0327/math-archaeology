import JointEntropy.IntervalEnvelopeDefs

namespace JointEntropy.Cert

def hint (h : List I) (j : ℕ) := h.getD j (q 0)

def short (M loss z p : I) (h : List I) : Bool :=
  let one := q 1000
  let g := one - one/p
  let Z := z.pow p (hint h 0)
  let W := (one + one/Z).pow g (hint h 1)
  let r := z/(q 818 * q 11480)
  let R := (one + r.pow p (hint h 2)).pow (-g) (hint h 3)
  let s := q 520*q 11480*R*W/z - one/Z
  let H₂ := q 520/q 818 * W * r.pow (p-one) (hint h 2)
  let H := ((one + Z.low).pow g.high (hint h 4) - one) / (Z.low*g.high)
  let a := (one-H).low
  let D := (q 480*W).low
  let J := H*(one + q 173 + q 1867*M + loss) + q 5210*H₂
  Z.pos && g.ok && H.ok && W.ok &&
    envelope (one+M) a D a one (s-J) (h.drop 5)

def tall (F x p : I) (h : List I) : Bool :=
  let one := q 1000
  let g := one - one/p
  let row := q 818*q 11480
  let r := (one/q 2050).cap (x.pow (one/p) (hint h 0) / row)
  let t := x / row.pow p (hint h 1)
  let X := (one + t).pow g (hint h 2)
  let Y := X / (one + x).pow g (hint h 3)
  let H := (X*r - t)/g
  let R := (one + one/x).pow (-g) (hint h 4)
  let H₂ := q 520*q 11480*(one-R)*X*r/g
  let a := (one-F*H).low
  let L := (one-q 1125*F*H).low
  let N := (L-q 810*H₂).low
  let D := (q 480*X+q 520*Y).low
  let s := q 520/q 818*X*x.low / (one+x.low).pow g (hint h 5) - t
  x.pos && a.ok && L.ok && N.ok && D.ok &&
    (q 810*H₂).lt (q 650*L) &&
    envelope F a D N (q 250) s (h.drop 6) &&
    envelope F a D L one s (h.drop 10)

end JointEntropy.Cert

