-- SPDX-License-Identifier: Apache-2.0
-- Samir Kahvedzic (@Zamirk), assisted by OpenAI Codex (GPT-6).
import Bounds

/-!
For n congruent to two modulo eight write n = 2^(i+3) m + 2.
In the even case S_c(n) differs from 1 by exactly i+2 powers of 2.
In the odd case it differs by exactly i+3, in the range we need.
Raising S_a(n) to the fourth power adds at least two powers of 2.
-/

namespace PowerFour
open Finset PowerBounds OMA.R_mo_144208_R1_H4_R1

private lemma square_lift {r : ℕ} {x : ℤ} (hr : 0 < r)
    (hx : (2 : ℤ)^r ∣ x - 1) : (2 : ℤ)^(r+1) ∣ x^2-1 := by
  have he : (2 : ℤ) ∣ x-1 := (dvd_pow_self _ hr.ne').trans hx
  have ht : (2 : ℤ) ∣ x+1 := by omega
  rw [pow_succ, show x^2-1 = (x-1)*(x+1) by ring]
  exact mul_dvd_mul hx ht

private lemma prefix_two {a i n m r : ℕ} (ht : n = 2^(i+3)*m+2) (ha : 0 < a)
    (hra : r ≤ a) (hri : r ≤ i+2) : (2 : ℤ)^r ∣ (S a n : ℤ) - 1 := by
  let t := 2^(i+3)*m
  have he : (2 : ℤ)^r ∣ (t : ℤ) := by
    unfold t
    push_cast
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have h₁ := (pow_dvd_pow (2 : ℤ) hri).trans (F1 i a m ha)
  have h₂ : (2 : ℤ)^r ∣ ((t+1 : ℕ) : ℤ)^a - 1 := by
    simpa [add_comm] using he.trans (shift_dvd (t : ℤ) 1 a)
  have h₃ : (2 : ℤ)^r ∣ (n : ℤ)^a := by
    have hn : (2 : ℤ) ∣ n := by
      rw [ht, pow_add, pow_succ]
      push_cast
      exact ⟨2^i * 4 * (m : ℤ) + 1, by ring⟩
    exact (pow_dvd_pow _ hra).trans (pow_dvd_pow_of_dvd hn a)
  unfold S
  rw [icc_eq_P a n ha, P_succ a n]
  change n = t+2 at ht
  rw [ht, P_succ a (t+1)]
  rw [ht] at h₃
  exact dvd_of_eq _ _ _ (dvd_add (dvd_add h₁ h₂) h₃) (by unfold t; ring)

/-- A multiple of four gains at least two powers of two. -/
private lemma lift_two {a b i n m r : ℕ} (ht : n = 2^(i+3)*m+2)
    (hb : 4 ∣ b) (hr : 0 < r) (hra : r ≤ a) (hri : r ≤ i+2) :
    (2 : ℤ)^(r+2) ∣ (S a n : ℤ)^b - 1 := by
  have h := square_lift (by omega) (square_lift hr (prefix_two ht (by omega) hra hri))
  obtain ⟨k, rfl⟩ := hb
  rw [pow_mul]
  rw [← pow_mul] at h
  simpa using h.trans (sub_dvd_pow_sub_pow _ _ k)

private lemma two_even {a b c n i m : ℕ} (ht : n = 2^(i+3)*m+2)
    (hm : Odd m) (hb : 4 ∣ b) (ha : i+1 ≤ a) (hc : i+3 ≤ c) (he : Even c)
    (eq : (S a n : ℤ)^b = (S c n : ℤ)) : False := by
  let t := 2^(i+3)*m
  have htZ : (2 : ℤ)^(i+3) ∣ (t : ℤ) := by
    unfold t
    push_cast
    exact dvd_mul_right _ _
  have h₁ := YE (i+1) c m he (by omega)
  have h₂ : (2 : ℤ)^(i+3) ∣ ((t+1 : ℕ) : ℤ)^c - 1 := by
    simpa [add_comm] using htZ.trans (shift_dvd (t : ℤ) 1 c)
  have h₃ : (2 : ℤ)^(i+3) ∣ (n : ℤ)^c := by
    have h2 := (dvd_pow_self (2 : ℤ) (by omega : i+3 ≠ 0)).trans htZ
    change n = t+2 at ht
    exact (pow_dvd_pow _ hc).trans (pow_dvd_pow_of_dvd (by omega : (2 : ℤ) ∣ n) c)
  have hleft := lift_two ht hb (by omega : 0 < i+1) ha (by omega)
  rw [eq] at hleft
  refine not_dvd_of (i+2) _ (m : ℤ) (by exact_mod_cast hm) ?_ hleft
  unfold S
  rw [icc_eq_P c n (by omega), P_succ c n]
  change n = t+2 at ht
  rw [ht, P_succ c (t+1)]
  rw [ht] at h₃
  exact dvd_of_eq _ _ _ (dvd_add (dvd_add h₁ h₂) h₃) (by unfold t; ring)

private lemma two_odd {a b c n i m : ℕ} (ht : n = 2^(i+3)*m+2)
    (hm : Odd m) (hb : 4 ∣ b) (ha : i+2 ≤ a) (hc : i+4 ≤ c) (ho : Odd c)
    (eq : (S a n : ℤ)^b = (S c n : ℤ)) : False := by
  let t := 2^(i+3)*m
  have htZ : (t : ℤ) = 2^(i+3)*(m : ℤ) := by unfold t; push_cast; rfl
  change n = t+2 at ht
  have h2 : (2 : ℤ) ∣ t := by
    rw [htZ]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have hn : (2 : ℤ) ∣ n := by omega
  have hleft := lift_two ht hb (by omega : 0 < i+2) ha le_rfl
  rw [eq] at hleft
  refine not_dvd_of (i+3) _ (m : ℤ) (by exact_mod_cast hm) ?_ hleft
  have hsq : (2 : ℤ)^(i+4) ∣ ((t : ℤ)+1)^2 - 1 := by
    rw [show ((t : ℤ)+1)^2 - 1 = t*((t : ℤ)+2) by ring, pow_succ]
    exact mul_dvd_mul (by rw [htZ]; exact dvd_mul_right _ _) (by omega)
  have hunit : (2 : ℤ)^(i+4) ∣ ((t+1 : ℕ) : ℤ)^c - (1 + (m : ℤ)*2^(i+3)) := by
    obtain ⟨d,hd⟩ := ho
    have hu := dvd_mul_of_dvd_right (hsq.trans (sub_dvd_pow_sub_pow _ _ d)) ((t : ℤ)+1)
    rw [hd, pow_succ _ (2*d), pow_mul]
    exact dvd_of_eq _ _ _ hu (by push_cast; rw [one_pow, htZ]; ring)
  have hend := (pow_dvd_pow (2 : ℤ) hc).trans (pow_dvd_pow_of_dvd hn c)
  have hsum := F3 i c m ho (by omega)
  unfold S
  rw [icc_eq_P c n (by omega), P_succ c n, ht, P_succ c (t+1)]
  rw [ht] at hend
  exact dvd_of_eq _ _ _ (dvd_add (dvd_add hsum hunit) hend) (by unfold t; ring)

/-- Necessary size conditions for any positive multiple of four. -/
theorem two_congruence (a b c n : ℕ) (_ha : 0 < a) (hb : 0 < b) (h4 : 4 ∣ b)
    (hn : 5 ≤ n) (hr : n % 8 = 2) (hc : a*b < c) (eq : S a n ^ b = S c n) :
    (Even c → 2^(a+3) ∣ n-2) ∧ (Odd c → 2^(a+2) ∣ n-2) := by
  obtain ⟨i,m,hm,ht⟩ := decomp8 (n-1) (by omega) (by omega)
  replace ht : n = 2^(i+3)*m+2 := by omega
  have eqZ : (S a n : ℤ)^b = (S c n : ℤ) := by exact_mod_cast eq
  have hb4 := Nat.le_of_dvd hb h4
  have hc4 : a*4 < c := lt_of_le_of_lt (Nat.mul_le_mul_left _ hb4) hc
  have big (e : ℕ) (he : e ≤ i+3) : 2^e ∣ n-2 := by
    rw [ht, Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ he) _
  constructor
  · intro he
    by_cases h : i+1 ≤ a
    · exact (two_even ht hm h4 h (by omega) he eqZ).elim
    exact big _ (by omega)
  · intro ho
    by_cases h : i+2 ≤ a
    · exact (two_odd ht hm h4 h (by omega) ho eqZ).elim
    exact big _ (by omega)

theorem two_threshold (a b c n : ℕ) (ha : 0 < a) (hb : 0 < b) (h4 : 4 ∣ b)
    (hn : 5 ≤ n) (hr : n % 8 = 2) (hc : a*b < c) (eq : S a n ^ b = S c n) :
    (Even c → 2^(a+3)+2 ≤ n) ∧ (Odd c → 2^(a+2)+2 ≤ n) := by
  obtain ⟨he,ho⟩ := two_congruence a b c n ha hb h4 hn hr hc eq
  have hp : 0 < n-2 := by omega
  constructor
  · intro h
    have := Nat.le_of_dvd hp (he h)
    omega
  · intro h
    have := Nat.le_of_dvd hp (ho h)
    omega

end PowerFour

/-!
# Powers divisible by four when the upper limit is five modulo eight

Write `n + 3 = 2^(i+3) m` with `m` odd and put `A = n + 2`. For even `c`,
the sum of the c-th powers is three modulo four. For odd `c`, having
`a ≥ i + 2` would force `A + 1` to be divisible by one extra power of two.
-/

namespace PowerFour

open Finset PowerBounds OMA.R_mo_144208_R1_H4_R1

/-- Only the odd base `n + 2` survives among the last three terms. -/
private lemma trim_five {a n i m r : ℕ} (hn : n % 8 = 5)
    (ht : n + 3 = 2 ^ (i + 3) * m) (ha : 0 < a) (hr : r ≤ a)
    (hs : (2 : ℤ) ^ r ∣ ∑ k ∈ range (2 ^ (i + 3) * m + 1), (k : ℤ) ^ a) :
    (2 : ℤ) ^ r ∣ (S a n : ℤ) + ((n + 2 : ℕ) : ℤ) ^ a := by
  rw [← ht, P_succ a (n + 3), P_succ a (n + 2), P_succ a (n + 1),
    ← icc_eq_P a n ha] at hs
  have even_pow (k : ℕ) (hk : (2 : ℤ) ∣ k) : (2 : ℤ) ^ r ∣ (k : ℤ) ^ a :=
    (pow_dvd_pow 2 hr).trans (pow_dvd_pow_of_dvd hk a)
  have h₁ := even_pow (n + 1) (by omega)
  have h₃ := even_pow (n + 3) (by omega)
  exact dvd_of_eq _ _ _ (dvd_sub (dvd_sub hs h₁) h₃) (by unfold S; ring)

private lemma no_square (x : ℤ) : ¬ (4 : ℤ) ∣ x ^ 2 + 1 := by
  intro h
  rcases Int.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
  · have : x ^ 2 = 4 * k ^ 2 := by rw [hk]; ring
    omega
  · have : x ^ 2 = 4 * (k ^ 2 + k) + 1 := by rw [hk]; ring
    omega

private lemma five_even {a b c n i m : ℕ} (hn : n % 8 = 5)
    (ht : n + 3 = 2 ^ (i + 3) * m) (hc : 2 ≤ c) (he : Even c) (hb : Even b)
    (eq : (S a n : ℤ) ^ b = (S c n : ℤ)) : False := by
  have hr := trim_five (r := 2) hn ht (by omega) hc
    ((pow_dvd_pow 2 (by omega : 2 ≤ i + 2)).trans (F1 i c m (by omega)))
  have hp : (2 : ℤ) ^ 2 ∣ ((n + 2 : ℕ) : ℤ) - (-1) := by norm_num; omega
  have hs := hp.trans (sub_dvd_pow_sub_pow _ _ c)
  rw [he.neg_one_pow] at hs
  obtain ⟨k, hk⟩ := hb
  rw [← eq, hk, pow_add] at hr
  exact no_square ((S a n : ℤ) ^ k) (dvd_of_eq _ _ _ (dvd_sub hr hs) (by ring))

/-- Modulo `2^(i+4)`, each even power of `A` is one and each odd power is `A`. -/
private lemma five_odd {a b c n i m : ℕ} (hn : n % 8 = 5)
    (ht : n + 3 = 2 ^ (i + 3) * m) (hm : Odd m) (ha : i + 2 ≤ a)
    (hc : i + 4 ≤ c) (ho : Odd c) (h4 : 4 ∣ b)
    (eq : (S a n : ℤ) ^ b = (S c n : ℤ)) : False := by
  let A : ℤ := ((n + 2 : ℕ) : ℤ)
  have ht' : A + 1 = (2 : ℤ) ^ (i + 3) * m := by
    change ((n + 3 : ℕ) : ℤ) = _
    exact_mod_cast ht
  have hs : (2 : ℤ) ^ (i + 4) ∣ A ^ 2 - 1 := by
    rw [pow_succ 2 (i + 3)]
    have h₁ : (2 : ℤ) ^ (i + 3) ∣ A + 1 := ⟨m, ht'⟩
    have h₂ : (2 : ℤ) ∣ A - 1 := by unfold A; omega
    exact dvd_of_eq _ _ _ (mul_dvd_mul h₁ h₂) (by ring)
  have even_pow {r : ℕ} (hr : Even r) : (2 : ℤ) ^ (i + 4) ∣ A ^ r - 1 := by
    obtain ⟨k, hk⟩ := even_iff_two_dvd.mp hr
    rw [hk, pow_mul]
    simpa only [one_pow] using hs.trans (sub_dvd_pow_sub_pow (A ^ 2) 1 k)
  have odd_pow : (2 : ℤ) ^ (i + 4) ∣ A ^ c - A := by
    obtain ⟨k, hk⟩ := ho
    rw [hk, pow_succ]
    exact dvd_of_eq _ _ _ (dvd_mul_of_dvd_left (even_pow (even_two_mul k)) A) (by ring)
  have hb : Even b := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) h4)
  have hleft := trim_five hn ht (by omega) ha (F1 i a m (by omega))
  have hlift := stepA i b _ (-(A ^ a)) h4 hleft
  have hf : (2 : ℤ) ^ (i + 4) ∣ (S a n : ℤ) ^ b - A ^ (a * b) := by
    rw [hb.neg_pow, ← pow_mul] at hlift
    exact dvd_of_eq _ _ _ hlift (by unfold A; ring)
  rw [eq] at hf
  have hright := trim_five hn ht (by omega) hc (F3 i _ m ho (by omega))
  have hbad : (2 : ℤ) ^ (i + 4) ∣ A + 1 :=
    dvd_of_eq _ _ _ (dvd_sub (dvd_sub (dvd_sub hright hf) (even_pow (hb.mul_left a))) odd_pow)
      (by unfold A; ring)
  refine not_dvd_of (i + 3) _ (m : ℤ) (by exact_mod_cast hm) ?_ hbad
  rw [ht', mul_comm, sub_self]
  exact dvd_zero _

theorem five_congruence (a b c n : ℕ) (ha : 0 < a) (hb : 0 < b) (h4 : 4 ∣ b)
    (hn : n % 8 = 5) (hc : a * b < c) (eq : S a n ^ b = S c n) :
    Odd c ∧ 2 ^ (a + 2) ∣ n + 3 := by
  have eqZ : (S a n : ℤ) ^ b = (S c n : ℤ) := by exact_mod_cast eq
  have hab := Nat.mul_le_mul_left a (Nat.le_of_dvd hb h4)
  obtain ⟨i, m, hm, ht⟩ := decomp8 (n + 4) (by omega) (by omega)
  replace ht : n + 3 = 2 ^ (i + 3) * m := by omega
  rcases Nat.even_or_odd c with he | ho
  · have hbe : Even b := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) h4)
    exact (five_even hn ht (by omega) he hbe eqZ).elim
  refine ⟨ho, ?_⟩
  by_cases h : i + 2 ≤ a
  · exact (five_odd hn ht hm h (by omega) ho h4 eqZ).elim
  rw [ht]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

theorem five_threshold (a b c n : ℕ) (ha : 0 < a) (hb : 0 < b) (h4 : 4 ∣ b)
    (hn : n % 8 = 5) (hc : a * b < c) (eq : S a n ^ b = S c n) :
    Odd c ∧ 2 ^ (a + 2) - 3 ≤ n := by
  obtain ⟨ho,hd⟩ := five_congruence a b c n ha hb h4 hn hc eq
  have := Nat.le_of_dvd (by omega : 0 < n+3) hd
  exact ⟨ho, by omega⟩

end PowerFour

/-! The case n ≡ 6 (mod 8). Reflect the final term about zero and apply
the congruence argument at the negative multiple −(n+2) of eight. -/

namespace PowerFour
open Finset OMA.R_mo_144208_R1_H4_R1

private def X (a n : ℕ) : ℤ :=
  (-1 : ℤ)^(a+1) * ∑ k ∈ range (n+2), (k : ℤ)^a

private theorem flip (a n : ℕ) (ha : 0 < a) :
    X a n + (-((n : ℤ)+2)+1)^a = (-1 : ℤ)^(a+1) * ((∑ k ∈ Icc 1 n, k^a : ℕ) : ℤ) := by
  unfold X
  rw [icc_eq_P a n ha, P_succ a (n+1),
      show -((n : ℤ)+2)+1 = (-1 : ℤ)*((n+1 : ℕ) : ℤ) by push_cast; ring,
      mul_pow, pow_succ (-1 : ℤ) a]
  ring

private theorem complete {i m n a e : ℕ} (ht : n+2 = 2^(i+3)*m)
    (he : e ≤ i+2 ∨ (e ≤ i+4 ∧ Odd a ∧ 3 ≤ a)) : (2 : ℤ)^e ∣ X a n := by
  unfold X
  apply dvd_mul_of_dvd_right
  rw [ht]
  have hge : e ≤ 2*(i+2)+1 := by rcases he with h|⟨h,_,_⟩ <;> omega
  have hb := (pow_dvd_pow (2 : ℤ) hge).trans (block (i+2) a m)
  have hl : (2 : ℤ)^e ∣ ∑ k ∈ range (2^(i+3)), (k : ℤ)^a := by
    rcases he with h|⟨h,ho,h3⟩
    · exact (pow_dvd_pow 2 h).trans (E_dvd (i+2) a)
    · have hq := (pow_dvd_pow (2 : ℤ) hge).trans (Od (i+2) a ho h3)
      have hd : (2 : ℤ)^e ∣ (a : ℤ)*2^(2*(i+2)) :=
        dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega)) _
      simpa using dvd_add hq hd
  simpa using dvd_add hb (dvd_mul_of_dvd_right hl (m : ℤ))

theorem six_even (a b c n : ℕ) (ha : 0 < a) (hb : 0 < b) (he : Even b)
    (hgood : 4 ∣ b ∨ (Odd a ∧ 3 ≤ a)) (hc : a*b < c) (hn : n % 8 = 6) :
    (∑ k ∈ Icc 1 n, k ^ a)^b ≠ ∑ k ∈ Icc 1 n, k ^ c := by
  intro heq
  have hZ := congrArg (fun x : ℕ => (x : ℤ)) heq
  simp only [Nat.cast_pow] at hZ
  have hc0 : 0 < c := by omega
  rcases Nat.even_or_odd c with hce | hco
  · -- Modulo four the two sides would be 1 and −1.
    have h₁ : (4 : ℤ) ∣ ((∑ k ∈ Icc 1 n, k ^ a : ℕ) : ℤ) - (-1)^(a+1) := by
      simpa [pow_succ] using S_mod4 a n ha hn
    have h₂ := h₁.trans (sub_dvd_pow_sub_pow _ _ b)
    rw [hZ, ← pow_mul, (he.mul_left (a+1)).neg_one_pow] at h₂
    have h₃ := S_mod4 c n hc0 hn
    rw [hce.neg_one_pow] at h₃
    omega
  obtain ⟨i,m,hm,h⟩ := decomp8 (n+3) (by omega) (by omega)
  have ht : n+2 = 2^(i+3)*m := by omega
  have hmz : Odd (m : ℤ) := by exact_mod_cast hm
  have hN : -((n : ℤ)+2) = 2^(i+3)* -(m : ℤ) := by
    rw [mul_neg]
    congr 1
    exact_mod_cast ht
  have hb2 : 2 ≤ b := by obtain ⟨d,hd⟩ := he; omega
  have hc3 : 3 ≤ c := by nlinarith
  refine alg_gen i a b c (-(m : ℤ)) (-((n : ℤ)+2)) (X a n) (X c n) hmz.neg hN
    (he.mul_left a) hc ?_ (Or.inr ⟨hco, complete ht (.inr ⟨le_rfl,hco,hc3⟩)⟩) ?_
  · rcases hgood with h4 | ⟨hao,ha3⟩
    · rw [add_comm (X a n)]
      exact stepA i b _ _ h4 (complete ht (.inl le_rfl))
    · apply Dvd.dvd.trans _ (sub_dvd_pow_sub_pow _ _ b)
      rw [add_sub_cancel_right]
      exact complete ht (.inr ⟨le_rfl,hao,ha3⟩)
  · rw [flip a n ha, flip c n hc0, mul_pow, ← pow_mul, (he.mul_left (a+1)).neg_one_pow,
        hZ, pow_succ (-1 : ℤ) c, hco.neg_one_pow]
    ring

theorem six (a b c n : ℕ) (ha : 0 < a) (hb : 0 < b) (h4 : 4 ∣ b)
    (hc : a*b < c) (hn : n % 8 = 6) :
    (∑ k ∈ Icc 1 n, k ^ a)^b ≠ ∑ k ∈ Icc 1 n, k ^ c := by
  have he : Even b := by obtain ⟨d,hd⟩ := h4; exact ⟨2*d, by omega⟩
  exact six_even a b c n ha hb he (.inl h4) hc hn

end PowerFour
