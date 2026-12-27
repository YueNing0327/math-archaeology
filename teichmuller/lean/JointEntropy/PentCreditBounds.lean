import JointEntropy.PentCreditStrip

noncomputable section
namespace JointEntropy.PentCredit
open Set Five
set_option maxHeartbeats 800000

open JointEntropy.Cert
def np (a : I) : ℕ → I
  | 0 => q 1000
  | n+1 => np a n * a
theorem np_ok {a : I} {x : ℝ} (h : a.Holds x) (n : ℕ) : (np a n).Holds (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact c1000
  | succ n ih => rw [pow_succ]; exact ih.mul h
def branch (w a b : I) := if w.le (q 1000) then a else if (q 1000).lt w then b else ⟨0,0,false⟩
theorem branch_ok {w a b : I} {W A B : ℝ} (hw : w.Holds W) (ha : a.Holds A) (hb : b.Holds B) :
    (branch w a b).Holds (if W ≤ 1 then A else B) := by
  unfold branch; split
  · rw [ite_eq_left (hw.le c1000 ‹_›)]; exact ha
  · split
    · rw [ite_eq_right (not_le.mpr (c1000.lt hw ‹_›))]; exact hb
    · intro h; contradiction
def correct (w a b : I) := if w.le (q 0) then a else a.cap b
theorem correct_ok {w a d e : I} {W A B C : ℝ} (hw : w.Holds W) (hn : 0 ≤ W)
    (ha : a.Holds A) (hd : d.Holds B) (he : e.Holds C) :
    (correct w a (d-e/w)).Holds (if W = 0 then A else min A (B-C/W)) := by
  unfold correct; split
  · rw [ite_eq_left (hn.antisymm (hw.le c0 ‹_›)).symm]; exact ha
  · split
    · intro h; change (a.ok && (d.ok && (e.ok && w.pos))) = true at h
      simp only [Bool.and_eq_true] at h
      exact False.elim ((hw.pos h.2.2.2).ne' ‹_›)
    · exact ha.cap (hd.sub (he.div hw))
def qi (h w : I) :=
  let t := h.cap (q 1000)
  let m := t.cap w
  let s := q 500-q 520*np t 2+q 152*np t 7
  let c := branch w (q 500-q 1041/q 6000*np w 2+q 171/q 10000*np w 7)
    (q 1061/(q 3000*w)-q 9/np w 9)
  correct w s (c-(q 342-q 152*np m 5)*np m 3/w)
def pi (h w : I) :=
  let m := (h.cap (q 650)).cap (q 650*w)
  let s := q 1000-q 980*h.cap (q 500)
  let c := branch w (q 1000-q 509*w+q 163/q 10000*np w 7) (q 514/w)
  correct w s (c-q 530*np m 2/w)
theorem c1710 : (q 171/q 10000).Holds (0.0171:ℝ) := by
  convert c171.div (holds_q 10000) using 1; norm_num
theorem c1630 : (q 163/q 10000).Holds (0.0163:ℝ) := by
  convert c163.div (holds_q 10000) using 1; norm_num
theorem qi_ok {h w : I} {H W : ℝ} (hh : h.Holds H) (hw : w.Holds W) (hn : 0 ≤ W) :
    (qi h w).Holds (Q H W) := by
  have ht := hh.cap c1000
  have hm := ht.cap hw
  exact correct_ok hw hn ((c500.sub (c520.mul (np_ok ht 2))).add (c152.mul (np_ok ht 7)))
    (branch_ok hw ((c500.sub ((c1041.div c6000).mul (np_ok hw 2))).add (c1710.mul (np_ok hw 7)))
    ((c1061.div (c3000.mul hw)).sub (c9.div (np_ok hw 9))))
    ((c342.sub (c152.mul (np_ok hm 5))).mul (np_ok hm 3))
theorem pi_ok {h w : I} {H W : ℝ} (hh : h.Holds H) (hw : w.Holds W) (hn : 0 ≤ W) :
    (pi h w).Holds (P H W) :=
  correct_ok hw hn (c1000.sub (c980.mul (hh.cap c500)))
    (branch_ok hw ((c1000.sub (c509.mul hw)).add (c1630.mul (np_ok hw 7))) (c514.div hw))
    (c530.mul (np_ok ((hh.cap c650).cap (c650.mul hw)) 2))
end JointEntropy.PentCredit
