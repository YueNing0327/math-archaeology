/-
SPDX-License-Identifier: Apache-2.0
Reading only the rank retains a certified amount of information.
-/
import FiniteLaw

open Finset
noncomputable section
namespace RankRead
open Law

variable {U X : Type} [Fintype U] [Fintype X] [Nonempty X] [DecidableEq X]

/-- Average output law and the law of its rank in a seed-dependent order. -/
def ranks (d : Law U) (q : U → Law X) (R : U → Equiv.Perm X) :=
  d.mix fun u => (q u).push (R u)

/-- The tilted reference has total mass one on average, even if individual rows
are not normalized. The sole assumption on the orders is a fair rank for each label. -/
theorem tilt_normalized (d : Law U) (p b : Law X) (R : U → Equiv.Perm X)
    (hfair : ∀ x, d.push (fun u => R u x) = flat X) :
    d.E (fun u => ∑ x, (Fintype.card X : ℝ) * p.mass x * b.mass (R u x)) = 1 := by
  rw [E_sum d univ (fun x u => (Fintype.card X : ℝ) * p.mass x * b.mass (R u x))]
  refine Eq.trans ?_ p.total
  refine sum_congr rfl fun x _ => ?_
  rw [E_mul, ← E_push d (fun u => R u x) b.mass, hfair]
  have hb : (flat X).E b.mass = 1 / (Fintype.card X : ℝ) := by
    simp only [E, flat, ← mul_sum, total, mul_one]
  rw [hb, mul_right_comm, mul_one_div_cancel (by positivity), one_mul]

theorem row_tilt (d : Law U) (q : U → Law X) (R : U → Equiv.Perm X)
    {u : U} (hu : 0 < d.mass u) :
    Real.log (Fintype.card X) + (q u).E (fun x => Real.log ((d.mix q).mass x)) +
      ((q u).push (R u)).E (fun j => Real.log ((ranks d q R).mass j)) + (q u).H ≤
      (∑ x, (Fintype.card X : ℝ) * (d.mix q).mass x * (ranks d q R).mass (R u x)) - 1 := by
  let p := d.mix q
  let b := ranks d q R
  let t := fun x => (Fintype.card X : ℝ) * p.mass x * b.mass (R u x)
  have hn : 0 < (Fintype.card X : ℝ) := by positivity
  have hp (x) (hx : 0 < (q u).mass x) : 0 < p.mass x := mix_pos (q := q) hu hx
  have hb (x) (hx : 0 < (q u).mass x) : 0 < b.mass (R u x) :=
    mix_pos (q := fun a => (q a).push (R a)) hu (push_pos (R u) hx)
  have ht : ∀ x, 0 ≤ t x := fun x =>
    mul_nonneg (mul_nonneg hn.le (p.nonneg x)) (b.nonneg _)
  have ht' : ∀ x, 0 < (q u).mass x → 0 < t x := fun x hx =>
    mul_pos (mul_pos hn (hp x hx)) (hb x hx)
  have hlog : (q u).E (fun x => Real.log (t x)) = Real.log (Fintype.card X) +
      (q u).E (fun x => Real.log (p.mass x)) +
      ((q u).push (R u)).E (fun j => Real.log (b.mass j)) := by
    rw [E_push, ← E_const (q u) (Real.log (Fintype.card X)), ← E_add, ← E_add]
    refine sum_congr rfl fun x _ => ?_
    rcases ((q u).nonneg x).eq_or_lt with hz|hx
    · rw [← hz, zero_mul, zero_mul]
    · dsimp only [t]
      rw [Real.log_mul (mul_pos hn (hp x hx)).ne' (hb x hx).ne',
        Real.log_mul hn.ne' (hp x hx).ne']
  have h := (q u).log_score t ht ht'
  rw [hlog, sub_eq_add_neg] at h
  exact h

/-- Let U be a shared seed and qᵤ the output law given U. Fair ranks under the
product coupling imply the entropy gap without requiring strictly positive output cells. -/
theorem rank_reading (d : Law U) (q : U → Law X) (R : U → Equiv.Perm X)
    (hfair : ∀ x, d.push (fun u => R u x) = flat X) :
    Real.log (Fintype.card X) - (ranks d q R).H ≤
      (d.mix q).H - d.E (fun u => (q u).H) := by
  have h := d.E_mono (f := fun u => Real.log (Fintype.card X) +
      (q u).E (fun x => Real.log ((d.mix q).mass x)) +
      ((q u).push (R u)).E (fun j => Real.log ((ranks d q R).mass j)) + (q u).H)
    (g := fun u => (∑ x, (Fintype.card X : ℝ) * (d.mix q).mass x *
      (ranks d q R).mass (R u x)) - 1) (fun _ hu => row_tilt d q R hu)
  rw [E_add, E_add, E_add, E_const, E_sub, E_const, tilt_normalized d _ _ R hfair] at h
  have hp : (d.mix q).H = -d.E (fun u => (q u).E (fun x => Real.log ((d.mix q).mass x))) := by
    rw [H, E_mix]
  have hb : (ranks d q R).H = -d.E (fun u =>
      ((q u).push (R u)).E (fun j => Real.log ((ranks d q R).mass j))) := by
    rw [H, ranks, E_mix]
  linarith only [h, hp, hb]

end RankRead
