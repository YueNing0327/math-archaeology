import JointEntropy.HexCheckDefs

/-! Height cell check. The five logarithm hints, in order, concern
z, 1+1/Z, 1+Z.low, 1+Z.high, 1+Z, where Z is the enclosure of z^p.
The certified inputs are checked by I.log; no hint is trusted. -/
namespace JointEntropy.Hex.Eval.Check
open JointEntropy.Cert

def gains (z p L U d a : I) (h : List I) : Bool :=
  let one := q 1000
  let γ := one-one/p
  let Z := z.pow p (hint h 0)
  let X := (one+one/Z).pow γ (hint h 1)
  let H := ((one+Z.low).pow γ.high (hint h 2)-one)/(Z.low*γ.high)
  let T := ((one+Z.high).pow γ.low (hint h 3)-one)/(Z.high*γ.low)
  let A := q 650*q 11700
  let pay := A*γ+(A-one)*γ/((one+Z).pow γ (hint h 4)-one)
  Z.pos && γ.low.pos && T.pos &&
    L.le ((one-H)/H) && ((one-T)/T).le U &&
    d.le (q 350*X) && a.le pay

end JointEntropy.Hex.Eval.Check
