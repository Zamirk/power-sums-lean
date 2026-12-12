-- SPDX-License-Identifier: Apache-2.0
-- Samir Kahvedzic (@Zamirk), assisted by OpenAI Codex (GPT-6).
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An interval certificate for the eighth power

Set `q = 8a + 7 - c`. For `q = 1` or `2`, two improvements of the lower
bound on `n` leave at most two terms of each permitted arithmetic progression.
All arithmetic, including square roots, is over natural numbers.
-/

namespace PowerEight

/-- Triples `(a, q, n)` left by the two interval refinements. -/
def survivors : List (ℕ × ℕ × ℕ) :=
  [(1, 1, 18), (2, 1, 258), (2, 1, 290), (3, 1, 2114), (4, 1, 9986),
   (7, 1, 266242), (1, 2, 5), (2, 2, 18), (2, 2, 13), (3, 2, 34),
   (3, 2, 66), (3, 2, 29), (3, 2, 61), (7, 2, 514), (7, 2, 509)]

private def root (q z : ℕ) : ℕ := if q = 1 then z else Nat.sqrt z

private lemma root_iff {q z m : ℕ} (hq : q = 1 ∨ q = 2) :
    m ≤ root q z ↔ m ^ q ≤ z := by
  rcases hq with rfl | rfl
  · simp [root]
  · simpa [root] using (Nat.le_sqrt' (m := m) (n := z))

private def modulus (a q : ℕ) := 2 ^ (a + 4 - q)

private def start (a q : ℕ) := if q = 1 then modulus a q + 2 else modulus a q - 3

/-- Use one less in the numerator to round a lower bound upward, even
when the quotient is an exact square. -/
private def improve (a q x : ℕ) : ℕ :=
  max x (root q (((a+1)^8 * x^8 - 1) / ((8*(a+1)-q) * (x+(a+1))^8)) + 1)

private def lower (a q : ℕ) := improve a q (improve a q (start a q))

private def upper (a q : ℕ) : ℕ :=
  let e := 8*(a+1)-q
  root q ((a+1)^8 * (lower a q + e) / (e * lower a q))

/-- The residue condition is `m ∣ n+t-2` for `t = 0` or `5`. The progression
index is strictly greater than `j` and at most `k`. -/
private def checked (a q t : ℕ) : Prop :=
  let m := modulus a q
  let j := (lower a q + t - 3) / m
  let k := (upper a q + t - 2) / m
  k ≤ j + 2 ∧
  (j + 1 ≤ k → (a, q, (j+1)*m + 2 - t) ∈ survivors) ∧
  (j + 2 ≤ k → (a, q, (j+2)*m + 2 - t) ∈ survivors)

private instance (a q t : ℕ) : Decidable (checked a q t) := by
  unfold checked
  exact inferInstance

/-- In the large cases the upper bound already contradicts the starting
point `x`, so no root calculation is necessary. -/
private def certificate (a q : ℕ) : Prop :=
  let x := start a q
  let e := 8*(a+1)-q
  (a+1)^8 * (x+e) < e * x^q * x ∨
    (checked a q 0 ∧ (q = 2 → checked a q 5))

private instance (a q : ℕ) : Decidable (certificate a q) := by
  unfold certificate
  exact inferInstance

set_option maxRecDepth 4096 in
private theorem finite_check : ∀ a < 196, 1 ≤ a → certificate a 1 ∧ certificate a 2 := by
  decide +kernel

private lemma progression {a q t n : ℕ} (hn : 5 ≤ n) (hl : lower a q ≤ n)
    (hu : n ≤ upper a q) (hd : modulus a q ∣ n + t - 2) (h : checked a q t) :
    (a, q, n) ∈ survivors := by
  let m := modulus a q
  let j := (lower a q + t - 3) / m
  let k := (upper a q + t - 2) / m
  let r := (n + t - 2) / m
  have hm : 0 < m := Nat.pow_pos (by decide : 0 < 2)
  have hr : r * m = n + t - 2 := Nat.div_mul_cancel hd
  have hj : j < r := (Nat.div_lt_iff_lt_mul hm).mpr (by rw [hr]; omega)
  have hk : r ≤ k := (Nat.le_div_iff_mul_le hm).mpr (by rw [hr]; omega)
  have bound : k ≤ j + 2 := h.1
  have eq : n = r * m + 2 - t := by omega
  rw [eq]
  rcases (show r = j + 1 ∨ r = j + 2 by omega) with he | he
  · rw [he] at hk ⊢
    exact h.2.1 hk
  · rw [he] at hk ⊢
    exact h.2.2 hk

private lemma improve_le {a q n x : ℕ} (hq : q = 1 ∨ q = 2) (hx : 0 < x ∧ x ≤ n)
    (h : (a+1)^8*x^8 ≤ (8*(a+1)-q)*n^q*(x+(a+1))^8) :
    0 < improve a q x ∧ improve a q x ≤ n := by
  have he : 0 < 8*(a+1)-q := by omega
  have hp : 0 < (a+1)^8*x^8 := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hx.1)
  refine ⟨lt_of_lt_of_le hx.1 (Nat.le_max_left _ _), Nat.max_le.mpr ⟨hx.2, ?_⟩⟩
  apply Nat.succ_le_of_lt
  apply lt_of_not_ge
  intro hroot
  have hl := (root_iff hq).mp hroot
  rw [Nat.le_div_iff_mul_le (by positivity), ← Nat.mul_assoc, Nat.mul_comm (n^q)] at hl
  omega

/-- Intersect the interval obtained from the two given inequalities
with the residue class fixed by the power-of-two divisibility. -/
theorem numerical {a q n : ℕ} (ha : 1 ≤ a) (ha' : a < 196) (hq : q = 1 ∨ q = 2)
    (hn : 5 ≤ n) (hdiv : 2^(a+4-q) ∣ n-2 ∨ (q=2 ∧ 2^(a+4-q) ∣ n+3))
    (lo : ∀ x : ℕ, 0 < x → x ≤ n → (a+1)^8*x^8 ≤ (8*(a+1)-q)*n^q*(x+(a+1))^8)
    (hi : ∀ x : ℕ, 0 < x → x ≤ n → (8*(a+1)-q)*n^q*x ≤ (a+1)^8*(x+(8*(a+1)-q))) :
    (a, q, n) ∈ survivors := by
  have hm : 8 ≤ modulus a q :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ a+4-q)
  have h₀ : 0 < start a q ∧ start a q ≤ n := by
    unfold start
    rcases hdiv with hd | ⟨hq', hd⟩
    · have : modulus a q ≤ n-2 := Nat.le_of_dvd (by omega) hd
      split <;> omega
    · have : modulus a q ≤ n+3 := Nat.le_of_dvd (by omega) hd
      split <;> omega
  have hc : certificate a q := by
    rcases hq with rfl | rfl
    · exact (finite_check a ha' ha).1
    · exact (finite_check a ha' ha).2
  rcases hc with bad | checkedBoth
  · exact (not_lt_of_ge ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left h₀.2 q))).trans (hi _ h₀.1 h₀.2)) bad).elim
  have h₁ := improve_le hq h₀ (lo _ h₀.1 h₀.2)
  have h₂ : 0 < lower a q ∧ lower a q ≤ n := improve_le hq h₁ (lo _ h₁.1 h₁.2)
  have hu : n ≤ upper a q := by
    apply (root_iff hq).mpr
    have he : 0 < 8*(a+1)-q := by omega
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos he h₂.1), ← Nat.mul_assoc, Nat.mul_comm (n^q)]
    exact hi _ h₂.1 h₂.2
  rcases hdiv with hd | ⟨hq', hd⟩
  · exact progression hn h₂.2 hu hd checkedBoth.1
  · exact progression hn h₂.2 hu (by rw [show n+5-2 = n+3 by omega]; exact hd)
      (checkedBoth.2 hq')

end PowerEight
