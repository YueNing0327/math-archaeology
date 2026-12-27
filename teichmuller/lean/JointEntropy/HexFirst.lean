import JointEntropy.HexRampClaim
import JointEntropy.HexReserve
import JointEntropy.HexReserveMid

namespace JointEntropy.Hex

theorem reserve : Reserve := reserve_of_middle reserve_middle

end JointEntropy.Hex

open Teichmuller Set
namespace JointEntropy.Grid.Six.Ramp

theorem first_projection {p : ℝ} (hp : p ∈ Ioc (1:ℝ) (R 6))
    (d m : ℕ) [NeZero m] : FirstProjection d m p :=
  first_of_reserve Hex.reserve hp d m

end JointEntropy.Grid.Six.Ramp
