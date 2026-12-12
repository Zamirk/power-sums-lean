-- SPDX-License-Identifier: Apache-2.0
-- Samir Kahvedzic (@Zamirk), assisted by OpenAI Codex (GPT-6).
import Earlier

/-!
# Size bounds for the exponent gap in MathOverflow 144208

The lower bound on the sum is supplied by the caller. Comparing the summands
first saves one power of the factor `a + 1` in the resulting estimate.
-/

namespace PowerBounds

/-- Power sums with the same index set as the original statement. -/
def S (a n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, k ^ a

variable {a c n : ℕ}

lemma compare_sums (hac : a ≤ c) : S c n ≤ n ^ (c - a) * S a n := by
  unfold S
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  calc k ^ c = k ^ (c - a) * k ^ a := by rw [← pow_add, Nat.sub_add_cancel hac]
    _ ≤ n ^ (c - a) * k ^ a :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Finset.mem_Icc.mp hk).2 _)

/-- The cube of a+1 grows at most doubly per step
starting at four. The earlier cases include equality at three. -/
lemma cube_bound (ha : 1 ≤ a) : (a + 1) ^ 3 ≤ 2 ^ (a + 3) := by
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ 4 ≤ a by omega) with rfl | rfl | rfl | h4
  · decide
  · decide
  · decide
  clear ha
  induction a, h4 using Nat.le_induction with
  | base => decide
  | succ a h ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    calc
      (4 + k + 1 + 1) ^ 3 ≤ (4 + k + 1) ^ 3 * 2 := by
        nlinarith [Nat.zero_le (k ^ 3)]
      _ ≤ 2 ^ (4 + k + 3) * 2 := Nat.mul_le_mul_right _ ih
      _ = 2 ^ (4 + k + 1 + 3) := (pow_succ 2 (4 + k + 3)).symm

/-- Cancel one power sum first. For a solution, h = ab+b−1−c satisfies
n^h ≤ (a+1)^(b−1). -/
theorem necessary_size {a b c n h : ℕ} (hn : 2 ≤ n) (hb : 1 ≤ b) (hac : a ≤ c)
    (hh : c + h + 1 = a*b+b) (lower : n ^ (a+1) ≤ (a+1)*S a n)
    (eq : S a n ^ b = S c n) : n ^ h ≤ (a+1) ^ (b-1) := by
  have hn' : 0 < n := by omega
  have hs : 0 < S a n :=
    Nat.pos_of_mul_pos_left (lt_of_lt_of_le (pow_pos hn' _) lower)
  have hc : S a n ^ (b-1) ≤ n ^ (c-a) := by
    apply Nat.le_of_mul_le_mul_right _ hs
    rw [← pow_succ, Nat.sub_add_cancel hb, eq]
    exact compare_sums hac
  have ex : h + (c-a) = (a+1)*(b-1) := by
    rw [Nat.mul_sub, add_mul, one_mul, mul_one]
    omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hn' (c-a))
  calc
    n ^ h * n ^ (c-a) = (n ^ (a+1)) ^ (b-1) := by rw [← pow_add, ex, pow_mul]
    _ ≤ ((a+1)*S a n) ^ (b-1) := Nat.pow_le_pow_left lower _
    _ = (a+1) ^ (b-1) * S a n ^ (b-1) := mul_pow _ _ _
    _ ≤ (a+1) ^ (b-1) * n ^ (c-a) := Nat.mul_le_mul_left _ hc

theorem exponent_bound {a n b k h : ℕ} (hpos : 0 < h) (lim : n^h ≤ (a+1)^(b-1))
    (big : (a+1)^k < n) : k*h < b-1 := by
  by_contra! hle
  have h₁ := Nat.pow_lt_pow_left big hpos.ne'
  rw [← pow_mul] at h₁
  exact (not_lt_of_ge (lim.trans (Nat.pow_le_pow_right (by omega) hle))) h₁

lemma square_bound (a : ℕ) (ha : 1 ≤ a) : (a+1)^2 < 2^(a+2)-3 := by
  have grow : (a+1)^2+3 < 2^(a+2) := by
    induction a, ha using Nat.le_induction with
    | base => decide
    | succ a h ih =>
      rw [show a+1+2 = a+2+1 by omega, pow_succ 2 (a+2)]
      nlinarith
  omega

end PowerBounds
