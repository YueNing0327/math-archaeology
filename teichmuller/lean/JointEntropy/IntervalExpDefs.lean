import JointEntropy.IntervalDefs

namespace JointEntropy.Cert

/-- Round down after every squaring. -/
def sqDown (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 => (sqDown x n)^2 / S.toNat

def lowerExp (x : ℤ) : ℤ := sqDown (S + x / (2^66)).toNat 66

def I.exp (a : I) : I :=
  let y := lowerExp (-a.hi)
  ⟨lowerExp a.lo, -(-(S^2)/y), a.ok && decide (0 < y)⟩

/-- h provides a guess only; both endpoints are checked by exponentiation. -/
def I.log (a h : I) : I :=
  ⟨h.lo, h.hi, a.pos && decide (S^2 ≤ a.lo * lowerExp (-h.lo)) &&
    decide (a.hi ≤ lowerExp h.hi)⟩

def I.pow (a b h : I) : I := ((a.log h) * b).exp

end JointEntropy.Cert
