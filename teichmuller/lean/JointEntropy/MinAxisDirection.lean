import JointEntropy.MinAxisCollect
import JointEntropy.MinAxisSpent
import JointEntropy.MinAxisExchange
import JointEntropy.MinAxisBacking
import JointEntropy.MinAxisGain

/-! At each fixed physical x, restore all transverse cells and integrate.
The transfer between two successive faces is the same double integral. -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace JointEntropy.Grid.MinAxis
open Site Quart Ramp
variable {d m : ℕ} [NeZero m] {p : ℝ}

def inward (A : Set (Cell (d+1) m)) (i j k : Fin (d+1)) :=
  ∑ a : Cell (d+1) m, ∫ x in segment (a i), served x (plane A a k j)
def share (A : Set (Cell (d+1) m)) (i j k : Fin (d+1)) :=
  (m:ℝ)^2 * weightSum (fun a => excess A i j k a * sector (a i) (a j) (a k)) A

theorem direction (hp : 1<p) (h : Plane p) (A : Set (Cell (d+1) m))
    {i j k : Fin (d+1)} {l r : Fin d}
    (hl : i.succAbove l = j) (hr : j.succAbove r = k) (hki : k≠i) :
    angular p A i l + inward A k i j ≤
      position (badBase (tracks A j)) r + inward A i j k + share A i j k := by
  have hij : i ≠ j := hl ▸ i.ne_succAbove l
  have hjk : j ≠ k := hr ▸ j.ne_succAbove r
  unfold share inward
  rw [← collect_angles hp A i l hki, ← collect_wall A i j r,hl,hr,
    ← spent A hij hjk hki,← exchange A hij hjk hki,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have hh := (angles_int hp (plane A a j k) (a i)).integrable.const_mul (1/(m:ℝ))
  have hd := reserved_int (plane A a j k) (a i)
  have hu := served_int (plane A a k j) (a i)
  have hw := used_int (plane A a j k) (baseR A a i j k) (a i)
  have hv : IntegrableOn (fun _ => B (poor (plane A a j k)) 1) (segment (a i)) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have hu' : IntegrableOn (fun x => B (poor (plane A a j k)) 1+served x (plane A a k j)) (segment (a i)) := hv.add hu
  rw [← integral_const_mul,← integral_add hh hd,← integral_add hv hu,
    ← integral_add hu' hw]
  exact setIntegral_mono_on (hh.add hd) (hu'.add hw) (segment_measurable _) fun x hx =>
    h ⟨(segment_sub _ hx).1,(segment_sub _ hx).2.le⟩
      (fun y _ hy => backing_real A a hij hjk hki hx y hy)

end JointEntropy.Grid.MinAxis
