-- SPDX-License-Identifier: Apache-2.0
-- Samir Kahvedzic (@Zamirk), assisted by OpenAI Codex (GPT-6).
import Residues

namespace PowerFour
open Finset PowerBounds OMA.R_mo_144208_R1_H4_R1

/-- At n=2 factor x^4−1. For odd x ≥ 3 the factor x²+1 is bigger than two
and is two modulo four, so it cannot divide a power of two. -/
theorem two_terms (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (h4 : 4 ∣ b) :
    (1+2^a)^b ≠ 1+2^c := by
  intro eq
  obtain ⟨k, rfl⟩ := h4
  let x := (1+2^a)^k
  rw [mul_comm 4 k, pow_mul] at eq
  change x^4 = 1+2^c at eq
  have hx : Odd x := by
    have h := (dvd_pow_self (2 : ℕ) ha.ne')
    have ho : Odd (1+2^a) := ⟨2^a/2, by omega⟩
    exact ho.pow
  have hx3 : 3 ≤ x := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) ha
    exact le_trans (by omega : 3 ≤ 1+2^a)
      (Nat.le_self_pow (by omega : k ≠ 0) _)
  have hd : x^2+1 ∣ 2^c := by
    refine ⟨x^2-1, ?_⟩
    have h : (x^2+1)*(x^2-1)+1 = x^4 := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      have h := Nat.mul_le_mul_left (x^2+1) (by nlinarith : 1 ≤ x^2)
      rw [mul_one] at h
      have key : (x^2+1)*x^2 + 1 = x^4 + (x^2+1) := by ring
      omega
    omega
  obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hr2 : 2 ≤ r := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show r ≤ 1 by omega)
    nlinarith
  have hv : 4 ∣ x^2+1 := hr.symm ▸ (Nat.pow_dvd_pow 2 hr2)
  obtain ⟨z,hz⟩ := hx
  have : x^2+1 = 4*(z^2+z)+2 := by rw [hz]; ring
  omega

/-- If 4 divides b, congruences force a large n.
The parity of c determines which of the two lower bounds applies. -/
theorem thresholds {a b c n : ℕ} (ha : 0 < a) (hb : 0 < b) (h4 : 4 ∣ b)
    (hn : 2 ≤ n) (hc : a*b < c) (eq : S a n ^ b = S c n) :
    (n % 8 = 2 ∨ n % 8 = 5) ∧ (a+1)^2 < n ∧ (Even c → (a+1)^3 < n) := by
  have hb4 := Nat.le_of_dvd hb h4
  by_cases h : n % 4 = 0 ∨ n % 4 = 3
  · have := mod4_case a b c n ha (by omega) hc hn h eq
    simp only [Prod.mk.injEq] at this
    omega
  by_cases hn2 : n = 2
  · subst n
    unfold S at eq
    rw [OMA.R_mo_144208_R1.sum_two, OMA.R_mo_144208_R1.sum_two] at eq
    exact (two_terms a b c ha hb h4 eq).elim
  rcases (show n%8 = 1 ∨ n%8 = 2 ∨ n%8 = 5 ∨ n%8 = 6 by omega)
      with h1 | h2 | h5 | h6
  · obtain ⟨i,m,hm,rfl⟩ := decomp8 n (by omega) h1
    exact (four_dvd_b a b c i m hm ha h4 hb hc eq).elim
  · have h := two_threshold a b c n ha hb h4 (by omega) h2 hc eq
    have hcub (he : Even c) : (a+1)^3 < n :=
      lt_of_le_of_lt (cube_bound ha) (by have := h.1 he; omega)
    refine ⟨Or.inl h2, ?_, hcub⟩
    rcases Nat.even_or_odd c with he | ho
    · exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)) (hcub he)
    · exact lt_of_lt_of_le (square_bound a ha) (by have := h.2 ho; omega)
  · obtain ⟨ho, big⟩ := five_threshold a b c n ha hb h4 h5 hc eq
    refine ⟨Or.inr h5, lt_of_lt_of_le (square_bound a ha) big, ?_⟩
    intro he
    exact (Nat.not_even_iff_odd.mpr ho he).elim
  · exact (six a b c n ha hb h4 hc h6 eq).elim

/-- Necessary inequalities for the exponent gap. In particular,
b/2 < c−ab ≤ b−2. When c is even the lower bound is stronger. -/
theorem gap_window {a b c n : ℕ} (ha : 0 < a) (hb : 0 < b) (h4 : 4 ∣ b)
    (hn : 2 ≤ n) (eq : S a n ^ b = S c n) :
    a*b+b/2 < c ∧ c+2 ≤ a*b+b ∧ (Even c → 2*(b-1) < 3*(c-a*b)) := by
  have hb4 := Nat.le_of_dvd hb h4
  have hc : a*b < c := by
    by_contra! h
    exact (ne_of_lt (OMA.R_mo_144208_R1.size a b c n (by omega) hn h)) eq.symm
  have gap := delta_bound a b c n ha (by omega) hn eq
  have hac : a ≤ c := le_trans (Nat.le_mul_of_pos_right _ hb) hc.le
  obtain ⟨_, hs, he⟩ := thresholds ha hb h4 hn hc eq
  let h := a*b+b-1-c
  have hpos : 0 < h := by unfold h; omega
  have lim := necessary_size hn hb hac (h := h) (by unfold h; omega) (S_lower a n) eq
  have asym (hev : Even c) : 2*(b-1) < 3*(c-a*b) := by
    have hg := exponent_bound hpos lim (he hev)
    unfold h at hg
    omega
  refine ⟨?_, gap, asym⟩
  have hsq := exponent_bound hpos lim hs
  unfold h at hsq
  rcases Nat.even_or_odd c with hev | hod
  · have := asym hev
    omega
  · have he : 4 ∣ a*b := dvd_mul_of_dvd_right h4 _
    obtain ⟨k, hk⟩ := h4
    obtain ⟨j,hj⟩ := he
    obtain ⟨l,hl⟩ := hod
    omega

/-- All positive multiples of four, up to and including the midpoint of
the possible gap. There is no restriction on the upper limit n beyond n≥2. -/
theorem lower_half (a b c n : ℕ) (ha : 0 < a) (hb : 0 < b) (h4 : 4 ∣ b)
    (hn : 2 ≤ n) (hc : c ≤ a*b+b/2) :
    (∑ k ∈ Icc 1 n, k ^ a)^b ≠ ∑ k ∈ Icc 1 n, k ^ c := by
  intro eq
  exact (not_lt_of_ge hc) (gap_window ha hb h4 hn eq).1

/-- Fourth powers are impossible for all a ≥ 1 and n ≥ 2. -/
theorem fourth (a c n : ℕ) (ha : 0 < a) (hn : 2 ≤ n) :
    (∑ k ∈ Icc 1 n, k ^ a)^4 ≠ ∑ k ∈ Icc 1 n, k ^ c := by
  intro eq
  have h := gap_window ha (by decide : 0 < 4) (dvd_refl _) hn (c := c) eq
  omega

end PowerFour
