-- SPDX-License-Identifier: Apache-2.0
-- Samir Kahvedzic (@Zamirk), assisted by OpenAI Codex (GPT-6).
import Bounds
import Mathlib.Data.Nat.ModEq

/-! A modular test for the eighth-power equation. Kernel evaluation sums
at most 41 terms per block, even for very large upper limits. -/

namespace PowerFour
open PowerBounds Finset

private def total (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => total a k + (k+1)^a

private theorem total_eq (a n : ℕ) : total a n = S a n := by
  induction n with
  | zero => simp [total, S]
  | succ n ih =>
    rw [total, ih]
    unfold S
    rw [sum_Icc_succ_top (by omega)]

private theorem shift (m a q r : ℕ) :
    total a (m*q+r) ≡ total a (m*q) + total a r [MOD m] := by
  induction r with
  | zero => simp [total, Nat.ModEq]
  | succ r ih =>
    have hm : m*q ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    have h : m*q+(r+1) ≡ r+1 [MOD m] := by simpa only [zero_add] using hm.add_right (r+1)
    rw [← Nat.add_assoc, total, total, ← Nat.add_assoc]
    rw [← Nat.add_assoc] at h
    exact ih.add (h.pow a)

private theorem full_blocks (m a q : ℕ) : total a (m*q) ≡ q * total a m [MOD m] := by
  induction q with
  | zero => simp [total, Nat.ModEq]
  | succ q ih =>
    rw [Nat.mul_succ, Nat.succ_mul]
    exact (shift m a q m).trans (ih.add_right _)

private def blocks (m a n : ℕ) : ℕ :=
  (n/m) * total a m + total a (n%m)

private theorem blocks_eq (m a n : ℕ) : S a n ≡ blocks m a n [MOD m] := by
  rw [← total_eq]
  have h := (shift m a (n/m) (n%m)).trans ((full_blocks m a (n/m)).add_right _)
  rw [Nat.div_add_mod] at h
  exact h

/-- Test the equality modulo 41 using one complete period and a remainder. -/
def period8 (a c n : ℕ) : Bool :=
  (blocks 41 a n)^8 % 41 == blocks 41 c n % 41

theorem period8_of_eq {a c n : ℕ} (eq : S a n ^ 8 = S c n) : period8 a c n = true := by
  apply beq_iff_eq.mpr
  have h := (blocks_eq 41 a n).pow 8
  rw [eq] at h
  exact h.symm.trans (blocks_eq 41 c n)

end PowerFour
