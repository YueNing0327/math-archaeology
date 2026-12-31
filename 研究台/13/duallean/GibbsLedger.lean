/-
SPDX-License-Identifier: Apache-2.0
Finite Gibbs ledger. Neither optimal scores nor a balanced potential is needed
for the identities. The surplus terms are retained with their signs.
-/
import ExactScore

open Finset RankRead RankRead.Law SoftPrice
noncomputable section
namespace DualClock

variable {n : ℕ} [NeZero n] {C U : Type} [Fintype C] [Fintype U]

def psi (z : Fin n → ℝ) := Real.log (∑ i, Real.exp (z i))

def sigma (z : Fin n → ℝ) : Law (Fin n) where
  mass x := Real.exp (z x - psi z)
  nonneg x := (Real.exp_pos _).le
  total := by
    have h : 0 < ∑ i, Real.exp (z i) := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
    simp only [psi,Real.exp_sub,Real.exp_log h,div_eq_mul_inv,← sum_mul,mul_inv_cancel₀ h.ne']

def kl (q : Law (Fin n)) (z : Fin n → ℝ) :=
  q.E (fun x => Real.log (q.mass x / (sigma z).mass x))

theorem kl_identity (q : Law (Fin n)) (z : Fin n → ℝ) :
    kl q z = cross q (sigma z) - q.H := by
  have he := q.E_support (f := fun x => Real.log (q.mass x / (sigma z).mass x))
    (g := fun x => Real.log (q.mass x) - Real.log ((sigma z).mass x))
    (fun x hx => Real.log_div hx.ne' (Real.exp_pos _).ne')
  rw [kl,he,E_sub,cross,H]
  ring

theorem kl_nonneg (q : Law (Fin n)) (z : Fin n → ℝ) : 0 ≤ kl q z := by
  rw [kl_identity]
  exact sub_nonneg.mpr (cross_lower fun _ _ => Real.exp_pos _)

theorem kl_zero (q : Law (Fin n)) (z : Fin n → ℝ) : kl q z = 0 ↔ q = sigma z := by
  rw [kl_identity,sub_eq_zero,eq_comm]
  exact cross_equal fun _ _ => Real.exp_pos _

theorem gibbs (q : Law (Fin n)) (z : Fin n → ℝ) :
    psi z = q.E z + q.H + kl q z := by
  have h (x) : Real.log ((sigma z).mass x) = z x - psi z := Real.log_exp _
  rw [kl_identity,cross]
  simp only [h,E_sub,E_const]
  ring

def potential (d : Law U) (G : Scores U n) (p : Law (Fin n)) (z : Fin n → ℝ) (s : ℝ) :=
  d.E (fun u => psi (fun x => z x + s * G u x)) - p.E z

def residual (d : Law U) (q : U → Law (Fin n)) (G : Scores U n) (z : Fin n → ℝ) (s : ℝ) :=
  d.E (fun u => kl (q u) (fun x => z x + s * G u x))

theorem residual_nonneg (d : Law U) (q : U → Law (Fin n)) (G : Scores U n) (z : Fin n → ℝ)
    (s : ℝ) : 0 ≤ residual d q G z s :=
  (d.E_const 0).symm.le.trans (d.E_mono fun _ _ => kl_nonneg _ _)

/-- A seed-side softmax identity for an arbitrary finite output kernel. -/
theorem potential_identity (d : Law U) (q : U → Law (Fin n)) (G : Scores U n)
    (z : Fin n → ℝ) (s : ℝ) :
    potential d G (d.mix q) z s =
      s * d.E (fun u => (q u).E (G u)) + d.E (fun u => (q u).H) + residual d q G z s := by
  have h (u) := gibbs (q u) (fun x => z x + s * G u x)
  simp only [potential,h,E_add,E_mul,E_mix,residual]
  ring

/-- A balanced candidate is a global minimizer in z, without differentiating. -/
theorem balance_min (d : Law U) (G : Scores U n) (p : Law (Fin n)) (s : ℝ) (z : Fin n → ℝ)
    (h : d.mix (fun u => sigma (fun x => z x + s*G u x)) = p) (y : Fin n → ℝ) :
    potential d G p z s ≤ potential d G p y s := by
  let q := fun u => sigma (fun x => z x + s*G u x)
  have he : residual d q G z s = 0 := by
    refine (d.E_congr (g := fun _ => 0) ?_).trans (d.E_const _)
    intro u
    exact (kl_zero _ _).mpr rfl
  rw [← h,potential_identity,potential_identity,he,add_zero]
  exact le_add_of_nonneg_right (residual_nonneg _ _ _ _ _)

def output (w : Law C) (F : U → C → Fin n) (u : U) := w.push (F u)

end DualClock

namespace RankRead.Model
open DualClock

variable {n : ℕ} [NeZero n] {C U : Type} [Fintype C] [Fintype U] (m : Model C n)

def direct (Y : Scores C n) (z : Fin n → ℝ) (s : ℝ) :=
  s * potential m.w Y m.marginal (fun i => z i / s) s⁻¹

/-- The record-side identity includes the exact KL penalty if the channel
is only approximately softmax. -/
theorem direct_identity (Y : Scores C n) (z : Fin n → ℝ) {s : ℝ} (hs : 0 < s) :
    m.direct Y z s = m.earned Y + s*m.noise +
      s*residual m.w m.row Y (fun i => z i / s) s⁻¹ := by
  rw [direct,marginal,potential_identity,earned,noise,mul_add,mul_add,
    ← mul_assoc,mul_inv_cancel₀ hs.ne',one_mul]

theorem direct_softmax {Y : Scores C n} {z : Fin n → ℝ} {s : ℝ} (hs : 0 < s)
    (he : ∀ c, m.row c = sigma (fun x => (z x + Y c x)/s)) :
    m.direct Y z s = m.earned Y + s*m.noise := by
  have hz : residual m.w m.row Y (fun i => z i/s) s⁻¹ = 0 := by
    refine (m.w.E_congr (g := fun _ => 0) ?_).trans (m.w.E_const _)
    intro c
    apply (kl_zero _ _).mpr
    rw [he]
    congr 1
    funext x
    rw [add_div,div_eq_inv_mul (Y c x)]
  rw [m.direct_identity Y z hs,hz,mul_zero,add_zero]

variable [DecidableEq C]

/-- Equation (8), with the uncentered potential F + H, no optimization
requirement on z and no assumption of a continuous seed. -/
theorem seed_ledger {d : Law U} {F : U → C → Fin n} (hr : m.realizes d F)
    (G : Scores U n) (hg : d.E (fun u => (output m.w F u).E (G u)) = m.noise)
    (z : Fin n → ℝ) (s : ℝ) :
    potential d G m.marginal z s - s*m.noise - m.Hstar =
      (d.E (fun u => (output m.w F u).H) - m.Hstar) + residual d (output m.w F) G z s ∧
    0 ≤ d.E (fun u => (output m.w F u).H) - m.Hstar ∧
    0 ≤ residual d (output m.w F) G z s := by
  have he : d.mix (output m.w F) = m.marginal := m.shift_marginal hr
  refine ⟨?_,sub_nonneg.mpr (m.Hstar_le_seed d F hr),residual_nonneg _ _ _ _ _⟩
  rw [← he,potential_identity,hg]
  ring

/-- Two-sided finite certificate. The width is a sum of the two actual
nonnegative excesses, with exactly the prescribed marginal and row entropy. -/
theorem finite_certificate (p : Law (Fin n)) (v : ℝ) (hp : m.marginal = p) (hv : m.noise = v)
    {Y : Scores C n} (hy : Test m.w Y)
    {d : Law U} {F : U → C → Fin n} (hr : m.realizes d F) (G : Scores U n)
    (hg : d.E (fun u => (output m.w F u).E (G u)) = v)
    {s : ℝ} (hs : 0 < s) (z : Fin n → ℝ) :
    let lo := s * potential m.w Y p (fun i => z i/s) s⁻¹ -
      s*residual m.w m.row Y (fun i => z i/s) s⁻¹ - s*v
    let hi := potential d G p z s - residual d (output m.w F) G z s - s*v
    lo ≤ m.Hstar ∧ m.Hstar ≤ hi ∧
    hi - lo = (d.E (fun u => (output m.w F u).H) - m.Hstar) + (m.Hstar - m.earned Y) := by
  subst p v
  have he := (m.seed_ledger hr G hg z s).1
  have h := m.direct_identity Y z hs
  unfold direct at h
  have h₁ := m.score_lower hy
  have h₂ : m.Hstar ≤ d.E (fun u => (output m.w F u).H) := m.Hstar_le_seed d F hr
  dsimp only
  exact ⟨by linarith only [h,h₁],by linarith only [he,h₂],by linarith only [he,h]⟩

end RankRead.Model
