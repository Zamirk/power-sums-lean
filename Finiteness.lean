-- SPDX-License-Identifier: Apache-2.0
-- Samir Kahvedzic (@Zamirk), assisted by OpenAI Codex (GPT-6).
import Exponents

/-! Effective finiteness for each fixed positive multiple of four. -/

namespace PowerFour
open PowerBounds OMA.R_mo_144208_R1_H4_R1

/-- The weaker of the two exponential lower bounds for n applies in both
admissible residue classes. -/
theorem exponential_threshold {a b c n : ℕ} (ha : 0 < a) (hb : 0 < b) (h4 : 4 ∣ b)
    (hn : 2 ≤ n) (eq : S a n ^ b = S c n) : 2^(a+2)-3 ≤ n := by
  have hc : a*b < c := by have := (gap_window ha hb h4 hn eq).1; omega
  obtain ⟨hr, hs, _⟩ := thresholds ha hb h4 hn hc eq
  rcases hr with h2 | h5
  · have hn5 : 5 ≤ n := by nlinarith
    obtain ⟨he, ho⟩ := two_threshold a b c n ha hb h4 hn5 h2 hc eq
    rcases Nat.even_or_odd c with hec | hoc
    · have h := he hec
      rw [pow_succ 2 (a+2)] at h
      omega
    · have := ho hoc
      omega
  · exact (five_threshold a b c n ha hb h4 h5 hc eq).2

/-- If d is the integer square root of a, then a+1 ≤ (d+1)² ≤ 2^(2d).
Once d ≥ 2k this gives (a+1)^k ≤ 2^a. -/
private theorem polynomial_le_exp {a k : ℕ} (h : (2*k)^2 ≤ a) : (a+1)^k ≤ 2^a := by
  let d := a.sqrt
  have hd : 2*k ≤ d := Nat.le_sqrt.mpr (by simpa only [pow_two] using h)
  have he : 2*d*k ≤ a := by
    calc
      2*d*k = d*(2*k) := by ring
      _ ≤ d*d := Nat.mul_le_mul_left _ hd
      _ ≤ a := Nat.sqrt_le a
  have hlt : a+1 ≤ (d+1)^2 := by rw [pow_two]; exact Nat.lt_succ_sqrt a
  have hpow : d+1 ≤ 2^d := Nat.lt_two_pow_self
  calc
    (a+1)^k ≤ ((d+1)^2)^k := Nat.pow_le_pow_left hlt _
    _ ≤ ((2^d)^2)^k := Nat.pow_le_pow_left (Nat.pow_le_pow_left hpow 2) _
    _ = 2^(2*d*k) := by rw [← pow_mul, ← pow_mul, ← mul_assoc d, mul_comm d 2]
    _ ≤ 2^a := Nat.pow_le_pow_right (by decide) he

/-- Together with the upper bound c+2 ≤ ab+b in `gap_window`, this gives
a finite search region for all three remaining variables at each fixed b. -/
theorem finite_bounds {a b c n : ℕ} (ha : 0 < a) (hb : 0 < b) (h4 : 4 ∣ b)
    (hn : 2 ≤ n) (eq : S a n ^ b = S c n) :
    a < (2*(b-1))^2 ∧ n ≤ (a+1)^(b-1) := by
  obtain ⟨hlo, hhi, _⟩ := gap_window ha hb h4 hn eq
  have hac : a ≤ c := le_trans (Nat.le_mul_of_pos_right _ hb) (by omega)
  let h := a*b+b-1-c
  have hp : h ≠ 0 := by unfold h; omega
  have hu := necessary_size hn hb hac (h := h) (by unfold h; omega) (S_lower a n) eq
  have bound := le_trans (Nat.le_self_pow hp n) hu
  refine ⟨?_, bound⟩
  have lower := exponential_threshold ha hb h4 hn eq
  rw [pow_add] at lower
  have h2 : a < 2^a := Nat.lt_two_pow_self
  by_contra! hlarge
  have := polynomial_le_exp hlarge
  omega

end PowerFour
