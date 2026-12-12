-- SPDX-License-Identifier: Apache-2.0
-- Samir Kahvedzic (@Zamirk), assisted by OpenAI Codex (GPT-6).
import Intervals
import Period
import Numerical

namespace PowerEight
open PowerBounds PowerFour Finset

/-- A solution must belong to the finite table in Numerical.lean. -/
theorem candidate {a c n : ℕ} (ha : 0 < a) (hn : 2 ≤ n) (eq : S a n ^ 8 = S c n) :
    (a, 8*a+7-c, n) ∈ survivors := by
  have hb : 0 < 8 := by decide
  have h4 : 4 ∣ 8 := by decide
  obtain ⟨hl,hu,_⟩ := gap_window ha hb h4 hn eq
  have hc : a*8 < c := by omega
  obtain ⟨hr,hs,_⟩ := thresholds ha hb h4 hn hc eq
  obtain ⟨ha',_⟩ := finite_bounds ha hb h4 hn eq
  have hn5 : 5 ≤ n := by nlinarith
  let q := 8*a+7-c
  have hq : q = 1 ∨ q = 2 := by unfold q; omega
  have hsum : c+1+q = (a+1)*8 := by unfold q; omega
  have he : c+1 = 8*(a+1)-q := by omega
  apply numerical ha (by omega) hq hn5
  · rcases hr with h2 | h5
    · obtain ⟨hev,hod⟩ := two_congruence a 8 c n ha hb h4 hn5 h2 hc eq
      left
      rcases hq with h | h
      · rw [show a+4-q = a+3 by omega]
        exact hev ⟨4*a+3, by omega⟩
      · rw [show a+4-q = a+2 by omega]
        exact hod ⟨4*a+2, by omega⟩
    · obtain ⟨⟨k,hk⟩,hd⟩ := five_congruence a 8 c n ha hb h4 h5 hc eq
      right
      rw [show a+4-q = a+2 by omega]
      exact ⟨by omega, hd⟩
  · intro x _ hx
    rw [← he]
    exact interval_lo (by omega) hsum eq x hx
  · intro x _ hx
    rw [← he]
    exact interval_hi (by omega) hsum eq x hx

/-- In each tuple (a,q,n) the right-hand exponent is 8a+7−q. -/
theorem reject : survivors.all (fun t => !period8 t.1 (8*t.1+7-t.2.1) t.2.2) = true := by
  decide +kernel

/-- No eighth power of a positive power sum is a power sum to the same n. -/
theorem eighth (a c n : ℕ) (ha : 0 < a) (hn : 2 ≤ n) :
    (∑ k ∈ Icc 1 n, k ^ a)^8 ≠ ∑ k ∈ Icc 1 n, k ^ c := by
  intro eq
  have hit := candidate ha hn (c := c) eq
  have test := List.all_eq_true.mp reject _ hit
  have lim := (gap_window ha (by decide : 0 < 8) (by decide) hn (c := c) eq).2.1
  have hc : 8*a+7-(8*a+7-c) = c := by omega
  have good := period8_of_eq (a := a) (c := c) (n := n) eq
  simp only [hc, good] at test
  contradiction

end PowerEight
