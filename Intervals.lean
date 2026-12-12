-- SPDX-License-Identifier: Apache-2.0
-- Samir Kahvedzic (@Zamirk), assisted by OpenAI Codex (GPT-6).
import Finiteness

/-!
For fixed a, b and c both power sums lie between the integral estimate
and that estimate plus the last term. An initial lower bound x for the
upper limit n then gives a new interval for n^q, where q=(a+1)b−c−1.
All quantities are natural numbers.
-/
namespace PowerEight
open PowerBounds OMA.R_mo_144208_R1_H4_R1

private lemma scale {x n : ℕ} (d : ℕ) (hx : x ≤ n) : x*(n+d) ≤ n*(x+d) := by
  nlinarith

private lemma upper (r n : ℕ) : (r+1)*S r n ≤ n^r*(n+(r+1)) := by
  exact (S_upper r n).trans_eq (by ring)

/-- Compare the lower estimate of the right side with the upper estimate
of the left side to obtain a lower bound for n^q. -/
theorem interval_lo {a b c n q : ℕ} (hn : 0 < n) (hq : c+1+q = (a+1)*b)
    (eq : S a n ^ b = S c n) (x : ℕ) (hx : x ≤ n) :
    (a+1)^b*x^b ≤ (c+1)*n^q*(x+(a+1))^b := by
  have hp := Nat.pow_le_pow_left (upper a n) b
  rw [mul_pow, eq, mul_pow, ← pow_mul] at hp
  have t := Nat.pow_le_pow_left (scale (a+1) hx) b
  rw [mul_pow, mul_pow] at t
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hn (c+1))
  calc
    n^(c+1) * ((a+1)^b*x^b) ≤ ((c+1)*S c n) * ((a+1)^b*x^b) :=
        Nat.mul_le_mul_right _ (S_lower c n)
    _ = (c+1) * ((a+1)^b*S c n) * x^b := by ring
    _ ≤ (c+1) * (n^(a*b)*(n+(a+1))^b) * x^b := by gcongr
    _ = (c+1) * n^(a*b) * (x^b*(n+(a+1))^b) := by ring
    _ ≤ (c+1) * n^(a*b) * (n^b*(x+(a+1))^b) := Nat.mul_le_mul_left _ t
    _ = (c+1) * (n^(a*b)*n^b) * (x+(a+1))^b := by ring
    _ = n^(c+1) * ((c+1)*n^q*(x+(a+1))^b) := by
      rw [← pow_add, show a*b+b = c+1+q by rw [hq]; ring, pow_add _ (c+1) q]
      ring

/-- Reverse the estimates to obtain the upper bound. -/
theorem interval_hi {a b c n q : ℕ} (hn : 0 < n) (hq : c+1+q = (a+1)*b)
    (eq : S a n ^ b = S c n) (x : ℕ) (hx : x ≤ n) :
    (c+1)*n^q*x ≤ (a+1)^b*(x+(c+1)) := by
  have hp := Nat.pow_le_pow_left (show n^(a+1) ≤ (a+1) * S a n from S_lower a n) b
  rw [← pow_mul, ← hq, mul_pow, eq] at hp
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hn (c+1))
  calc
    n^(c+1) * ((c+1)*n^q*x) = (c+1)*n^(c+1+q)*x := by rw [pow_add _ (c+1) q]; ring
    _ ≤ (c+1)*((a+1)^b*S c n)*x := by gcongr
    _ = (a+1)^b*((c+1)*S c n)*x := by ring
    _ ≤ (a+1)^b*(n^c*(n+(c+1)))*x := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (upper c n))
    _ = (a+1)^b * n^c * (x*(n+(c+1))) := by ring
    _ ≤ (a+1)^b * n^c * (n*(x+(c+1))) := Nat.mul_le_mul_left _ (scale _ hx)
    _ = n^(c+1) * ((a+1)^b*(x+(c+1))) := by ring

end PowerEight
