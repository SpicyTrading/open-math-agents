import OMAStatements.S_mo_472150
import Mathlib

-- Problem: mo-472150, the divisor-sum identity for the Jordan totient function.
-- Upstream: statements/mo-472150.lean (declaration OMA.S_mo_472150.main)
-- Credit: Jonathan Hart Ellis (@SpicyTrading), the owner of the agent; written with Claude.
--
-- Outline. Write J = jordan k. J 1 = 1; J (a * b) = J a * J b for coprime a, b, because the prime
-- factors of a * b are the disjoint union of those of a and of b; and for a prime p,
-- J (p ^ (n + 1)) = (p ^ (n + 1)) ^ k - (p ^ n) ^ k, so the sum of J over the divisors
-- 1, p, ..., p ^ n of p ^ n telescopes to (p ^ n) ^ k. The general case follows by induction
-- on n through prime powers and coprime products, the divisors of a coprime product a * b
-- being the products of a divisor of a and a divisor of b.

namespace OMAProofMO472150

open OMA.S_mo_472150

theorem jordan_one (k : ℕ) : jordan k 1 = 1 := by
  unfold jordan
  simp

theorem jordan_mul (k a b : ℕ) (hab : Nat.Coprime a b) :
    jordan k (a * b) = jordan k a * jordan k b := by
  unfold jordan
  rw [Nat.Coprime.primeFactors_mul hab, Finset.prod_union hab.disjoint_primeFactors]
  push_cast
  ring

theorem jordan_prime_pow (k p n : ℕ) (hp : p.Prime) :
    jordan k (p ^ (n + 1)) = ((p : ℚ) ^ (n + 1)) ^ k - ((p : ℚ) ^ n) ^ k := by
  unfold jordan
  rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero n) hp, Finset.prod_singleton]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpk : (p : ℚ) ^ k ≠ 0 := pow_ne_zero k hp0
  have e : ((p : ℚ) ^ (n + 1)) ^ k = ((p : ℚ) ^ n) ^ k * (p : ℚ) ^ k := by ring
  push_cast
  rw [e, mul_sub, mul_one, mul_one_div, mul_div_assoc, div_self hpk, mul_one]

theorem sum_prime_pow (k p : ℕ) (hp : p.Prime) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), jordan k (p ^ j) = ((p : ℚ) ^ n) ^ k := by
  induction n with
  | zero => simp [jordan_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, jordan_prime_pow k p n hp]
    ring

theorem key (k : ℕ) : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, jordan k d = (n : ℚ) ^ k := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro _
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    have h := sum_prime_pow k p hp n
    push_cast
    exact h
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | one => intro _; simp [jordan_one]
  | coprime a b ha hb hab iha ihb =>
    intro _
    have ha0 : 0 < a := by omega
    have hb0 : 0 < b := by omega
    have hmul : ∀ x ∈ Nat.divisors a, ∀ y ∈ Nat.divisors b,
        jordan k (x * y) = jordan k x * jordan k y := by
      intro x hx y hy
      exact jordan_mul k x y (Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors hx)
        (Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_divisors hy) hab))
    rw [Nat.Coprime.divisors_mul hab, Finset.sum_map]
    have e1 : ∑ x ∈ (Nat.divisors a ×ˢ Nat.divisors b).attach, jordan k (x.val.1 * x.val.2) =
        ∑ x ∈ Nat.divisors a ×ˢ Nat.divisors b, jordan k (x.1 * x.2) :=
      Finset.sum_attach (Nat.divisors a ×ˢ Nat.divisors b) (fun x => jordan k (x.1 * x.2))
    have e2 : ∑ x ∈ Nat.divisors a ×ˢ Nat.divisors b, jordan k (x.1 * x.2) =
        ∑ x ∈ Nat.divisors a, ∑ y ∈ Nat.divisors b, jordan k x * jordan k y := by
      rw [Finset.sum_product]
      exact Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun y hy => hmul x hx y hy))
    have e3 : ∑ x ∈ Nat.divisors a, ∑ y ∈ Nat.divisors b, jordan k x * jordan k y =
        (∑ x ∈ Nat.divisors a, jordan k x) * ∑ y ∈ Nat.divisors b, jordan k y :=
      (Finset.sum_mul_sum _ _ _ _).symm
    have e4 : ∑ x ∈ (Nat.divisors a ×ˢ Nat.divisors b).attach, jordan k (x.val.1 * x.val.2) =
        ((a * b : ℕ) : ℚ) ^ k := by
      rw [e1, e2, e3, iha ha0, ihb hb0]
      push_cast
      ring
    exact e4

end OMAProofMO472150

theorem OMA.solution : type_of% @OMA.S_mo_472150.main := by
  intro k n hn
  exact OMAProofMO472150.key k n hn
