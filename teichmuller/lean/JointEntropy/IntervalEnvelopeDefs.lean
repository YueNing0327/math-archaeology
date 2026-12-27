import JointEntropy.IntervalExpDefs

/-! Closed-cell evaluator for the two affine endpoints and the clipped
logarithmic maximum. All logarithm hints are rechecked by I.log. -/
namespace JointEntropy.Cert

def logTwoLower : I := ⟨693147180 * 10^33, 693147180 * 10^33, true⟩

def envelope (F a D N B T : I) (h : List I) : Bool :=
  let u := q 1000 + a
  let w := F * u
  let z := q 2000 * N
  let y := B.cap (z * a / ((w - z) * D))
  let fee := (q 2000 * logTwoLower / q 173) * N
  let left := w * (u / a).log (h.getD 0 (q 0)) - fee
  let right := w * (u / (a + D * B)).log (h.getD 1 (q 0)) - fee * (q 1000 - B)
  let peak := w * (u / (a + D * y)).log (h.getD 2 (q 0)) + z * y.log (h.getD 3 (q 0))
  a.pos && D.pos && N.pos && z.lt w && B.le (q 1000) && (q 0).le T &&
    left.le T && right.le T && peak.le T

end JointEntropy.Cert

