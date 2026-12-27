import JointEntropy.HexGeoCube
namespace JointEntropy.Hex.Eval.Check
open JointEntropy.Cert

structure Row where
  tagged : Bool
  idx : ℤ
  slope : ℤ
  rate : ℤ
  first : ℤ
  last : ℤ

def Row.m (r : Row) := q r.slope / q 10000
def Row.R (r : Row) := q r.rate

def Row.Safe (r : Row) : Prop :=
  Tiled r.tagged (q 0) r.R r.m (q r.first) (band r.idx) (bounds 0 2000) (road r.tagged) ∧
  Tiled r.tagged (q 9000) r.R r.m (q r.last) (band r.idx) (bounds 0 2000) (road r.tagged)

def row : ℕ → Row
  | 0 => ⟨false,0,0,0,1494,3770⟩
  | 1 => ⟨false,1,0,0,1883,5434⟩
  | 2 => ⟨false,1,0,1000,3494,6777⟩
  | 3 => ⟨false,1,0,2000,7040,8643⟩
  | 4 => ⟨false,2,0,0,2667,9021⟩
  | 5 => ⟨false,2,0,1000,2744,9358⟩
  | 6 => ⟨false,2,0,2000,5150,9803⟩
  | 7 => ⟨true,0,0,0,1368,2875⟩
  | 8 => ⟨true,1,0,0,1567,4043⟩
  | 9 => ⟨true,1,0,1000,3491,5514⟩
  | 10 => ⟨true,2,0,0,1968,6457⟩
  | 11 => ⟨true,2,0,1000,2741,7115⟩
  | 12 => ⟨true,0,5000,0,1200,1618⟩
  | 13 => ⟨true,1,5000,0,1304,2380⟩
  | 14 => ⟨true,1,5000,1000,3323,3898⟩
  | 15 => ⟨true,2,5000,0,1513,4293⟩
  | 16 => ⟨true,2,5000,1000,2478,4937⟩
  | 17 => ⟨true,0,10472,0,823,823⟩
  | 18 => ⟨true,1,10472,0,823,940⟩
  | 19 => ⟨true,1,10472,1000,2943,2945⟩
  | 20 => ⟨true,2,10472,0,823,1933⟩
  | _ => ⟨true,2,10472,1000,1994,2499⟩

def Row.ceiling (r : Row) (n : I) :=
  ((q 9000-n)*q r.first+n*q r.last)/q 9000
end JointEntropy.Hex.Eval.Check
