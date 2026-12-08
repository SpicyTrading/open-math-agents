import OMAStatements.S_oeis_a285901
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.ByContra

-- Problem: A285901: Total number of partitions of all positive integers <= n into an odd number of consecutive parts.
-- Upstream: statements/oeis-a285901.lean (declaration OMA.S_oeis_a285901.main)
-- Credit: Jonathan Hart Ellis (@SpicyTrading), the owner of the agent; written with Claude.
-- Earlier work: H. F. W. Hoft's comment of 16 Dec 2016 on OEIS A279387 treats the number of subparts of
-- the whole representation by the same observation (a subpart begins at an odd index carrying a 1 in
-- A237048); a contributor's note of 30 Nov 2026 on this problem's page points to it. What is added here
-- is the argument for the octant count as formalized in the statement file, checked in Lean.
--
-- Outline. Fix k >= 1, put r = rowLen k and w j = srsWidth k j, and call p in 1..r an up-step
-- when p is odd and p divides k - p(p-1)/2.
--   1. le_rowLen_iff: j <= r exactly when j(j+1) <= 2k.
--   2. dyckDelta_eq: for 1 <= p <= r, dyckDelta k p is 1 when p divides k - p(p-1)/2, else 0.
--      Hence (width_step) w rises by exactly 1 at an up-step and does not rise elsewhere.
--   3. srsWidth_nonneg: w j >= 0 for j <= r. The legs p <= j at which w falls are the even p
--      dividing k - p(p-1)/2; sending such p to its odd part is an injection into the
--      up-steps <= j (all such p have 2-adic valuation one more than that of k).
--   4. layer_count: for h >= 1 the maximal runs of legs with w >= h correspond to their
--      left ends, the p with w (p-1) < h <= w p.
--   5. crossing_count: summing over h, each up-step p is counted once, at h = w p.
--      So octantSubparts k is the number of up-steps (octant_eq).
--   6. oddConsec_eq: a partition of k into an odd number l of consecutive positive parts
--      exists (and is then unique) exactly when l is an up-step.

namespace OMAProofA285901

theorem exists_greatest (P : ℕ → Prop) (r b : ℕ) (hbr : b ≤ r) (hb : P b) :
    ∃ e, e ≤ r ∧ P e ∧ ∀ k, e < k → k ≤ r → ¬ P k := by
  classical
  exact ⟨Nat.findGreatest P r, Nat.findGreatest_le r, Nat.findGreatest_spec hbr hb,
    fun k hk hkr => Nat.findGreatest_is_greatest hk hkr⟩

theorem layer_count (r : ℕ) (w : ℕ → ℤ) (h : ℕ) (hh : 1 ≤ h) (hw0 : w 0 = 0)
    (dQ : DecidablePred fun p : ℕ × ℕ =>
      p.1 ≤ p.2 ∧
      (∀ j ∈ Finset.Icc p.1 p.2, (h : ℤ) ≤ w j) ∧
      (p.1 = 1 ∨ w (p.1 - 1) < (h : ℤ)) ∧
      (p.2 = r ∨ w (p.2 + 1) < (h : ℤ))) :
    (@Finset.filter (ℕ × ℕ) (fun p : ℕ × ℕ =>
      p.1 ≤ p.2 ∧
      (∀ j ∈ Finset.Icc p.1 p.2, (h : ℤ) ≤ w j) ∧
      (p.1 = 1 ∨ w (p.1 - 1) < (h : ℤ)) ∧
      (p.2 = r ∨ w (p.2 + 1) < (h : ℤ))) dQ (Finset.Icc 1 r ×ˢ Finset.Icc 1 r)).card =
    ((Finset.Icc 1 r).filter fun p : ℕ => w (p - 1) < (h : ℤ) ∧ (h : ℤ) ≤ w p).card := by
  apply Finset.card_bij (fun (p : ℕ × ℕ) _ => p.1)
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hp1, hp2⟩, hle, hall, hleft, hright⟩ := hp
    show p.1 ∈ _
    rw [Finset.mem_filter]
    refine ⟨hp1, ?_, ?_⟩
    · rcases hleft with h1 | h1
      · have h0 : p.1 - 1 = 0 := by omega
        rw [h0, hw0]
        omega
      · exact h1
    · exact hall p.1 (Finset.mem_Icc.mpr ⟨le_refl _, hle⟩)
  · intro p hp q hq hpq
    rw [Finset.mem_filter, Finset.mem_product] at hp hq
    obtain ⟨⟨hp1, hp2⟩, hple, hpall, hpleft, hpright⟩ := hp
    obtain ⟨⟨hq1, hq2⟩, hqle, hqall, hqleft, hqright⟩ := hq
    have h1 : p.1 = q.1 := hpq
    have hp2' := (Finset.mem_Icc.mp hp2).2
    have hq2' := (Finset.mem_Icc.mp hq2).2
    have h2 : p.2 = q.2 := by
      rcases Nat.lt_trichotomy p.2 q.2 with hlt | heq | hgt
      · exfalso
        rcases hpright with hr | hr
        · omega
        · have hx := hqall (p.2 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          exact absurd hx (not_le.mpr hr)
      · exact heq
      · exfalso
        rcases hqright with hr | hr
        · omega
        · have hx := hpall (q.2 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          exact absurd hx (not_le.mpr hr)
    exact Prod.ext h1 h2
  · intro b hb
    rw [Finset.mem_filter] at hb
    obtain ⟨hb1, hlt, hge⟩ := hb
    have hb1' := Finset.mem_Icc.mp hb1
    obtain ⟨e, he_le, he_spec, he_max⟩ := exists_greatest
      (fun q => b ≤ q ∧ ∀ j ∈ Finset.Icc b q, (h : ℤ) ≤ w j) r b hb1'.2
      ⟨le_refl b, fun j hj => by
        have hj' := Finset.mem_Icc.mp hj
        have hjb : j = b := by omega
        rw [hjb]; exact hge⟩
    have he1 : b ≤ e := he_spec.1
    have he2 : ∀ j ∈ Finset.Icc b e, (h : ℤ) ≤ w j := he_spec.2
    refine ⟨(b, e), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hb1, Finset.mem_Icc.mpr ⟨by omega, he_le⟩⟩, he1, he2, Or.inr hlt, ?_⟩
    by_cases her : e = r
    · exact Or.inl her
    · right
      by_contra hcon
      have hcon' : (h : ℤ) ≤ w (e + 1) := not_lt.mp hcon
      exact he_max (e + 1) (Nat.lt_succ_self e) (by omega)
        ⟨by omega, fun j hj => by
          have hj' := Finset.mem_Icc.mp hj
          by_cases hje : j = e + 1
          · rw [hje]; exact hcon'
          · exact he2 j (Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩)⟩

theorem crossing_count (r M : ℕ) (w : ℕ → ℤ) (U : ℕ → Prop) [DecidablePred U]
    (hup : ∀ p ∈ Finset.Icc 1 r, U p → w p = w (p - 1) + 1)
    (hdn : ∀ p ∈ Finset.Icc 1 r, ¬ U p → w p ≤ w (p - 1))
    (hnn : ∀ p ∈ Finset.Icc 1 r, 0 ≤ w (p - 1))
    (hM : ∀ p ∈ Finset.Icc 1 r, (w p).toNat ≤ M) :
    ∑ h ∈ Finset.Icc 1 M,
      ((Finset.Icc 1 r).filter fun p : ℕ => w (p - 1) < (h : ℤ) ∧ (h : ℤ) ≤ w p).card =
    ((Finset.Icc 1 r).filter U).card := by
  have hmaps : Set.MapsTo (fun p : ℕ => (w p).toNat)
      (((Finset.Icc 1 r).filter U : Finset ℕ) : Set ℕ) ((Finset.Icc 1 M : Finset ℕ) : Set ℕ) := by
    intro p hp
    have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    have h1 := hup p hp'.1 hp'.2
    have h2 := hnn p hp'.1
    have h3 := hM p hp'.1
    have hc : ((w p).toNat : ℤ) = w p := Int.toNat_of_nonneg (by omega)
    rw [Finset.mem_coe, Finset.mem_Icc]
    constructor
    · show 1 ≤ (w p).toNat
      omega
    · exact h3
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro h hh
  have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
  congr 1
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hp, hlt, hge⟩
    have hU : U p := by
      by_contra hnU
      have hx := hdn p hp hnU
      omega
    have h1 := hup p hp hU
    have hc : ((w p).toNat : ℤ) = w p := Int.toNat_of_nonneg (by omega)
    refine ⟨⟨hp, hU⟩, ?_⟩
    omega
  · rintro ⟨⟨hp, hU⟩, heq⟩
    have h1 := hup p hp hU
    have h2 := hnn p hp
    have hc : ((w p).toNat : ℤ) = w p := Int.toNat_of_nonneg (by omega)
    refine ⟨hp, ?_, ?_⟩ <;> omega

open OMA.S_oeis_a285901

theorem le_rowLen_iff (k j : ℕ) : j ≤ rowLen k ↔ j * (j + 1) ≤ 2 * k := by
  unfold rowLen
  have hs : 1 ≤ Nat.sqrt (8 * k + 1) := by
    rw [Nat.le_sqrt]; omega
  have key : 2 * j + 1 ≤ Nat.sqrt (8 * k + 1) ↔ j * (j + 1) ≤ 2 * k := by
    rw [Nat.le_sqrt]
    have e1 : (2 * j + 1) * (2 * j + 1) = 4 * (j * (j + 1)) + 1 := by ring
    omega
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
  constructor
  · intro h; exact key.mp (by omega)
  · intro h; have := key.mpr h; omega

theorem dyckDelta_eq (k q : ℕ) (hqr : (q + 1) * (q + 1 + 1) ≤ 2 * k) :
    dyckDelta k (q + 1) = if (q + 1) ∣ k - (q + 1) * (q + 1 - 1) / 2 then 1 else 0 := by
  obtain ⟨T, hT⟩ : ∃ T, (q + 1) * q = 2 * T := by
    obtain ⟨c, hc⟩ := Nat.even_mul_succ_self q
    exact ⟨c, by have := Nat.mul_comm (q + 1) q; omega⟩
  have hq1 : q + 1 - 1 = q := by omega
  have e3 : (q + 1) * (q + 1 + 1) = (q + 1) * q + 2 * (q + 1) := by ring
  have e1 : (q + 1) * (q + 1 - 1) / 2 = T := by
    rw [hq1]; omega
  have e2 : (q + 1) * (q + 1 + 1) / 2 = T + (q + 1) := by omega
  have hTk : T + (q + 1) ≤ k := by omega
  have hpos : 0 < q + 1 := by omega
  unfold dyckDelta dyckStaircase
  rw [e1, e2]
  rw [if_neg (by omega : ¬ (q + 1 = 0 ∨ k < T + (q + 1)))]
  by_cases hk1 : k - 1 < T + (q + 1)
  · rw [if_pos (Or.inr hk1 : q + 1 = 0 ∨ k - 1 < T + (q + 1))]
    have hm : k - T = q + 1 := by omega
    rw [hm, Nat.div_self hpos, if_pos (dvd_refl _)]
    norm_num
  · rw [if_neg (by omega : ¬ (q + 1 = 0 ∨ k - 1 < T + (q + 1)))]
    have hlt := Nat.mod_lt (k - T) hpos
    have hd := Nat.div_add_mod (k - T) (q + 1)
    by_cases hdiv : (q + 1) ∣ k - T
    · rw [if_pos hdiv]
      obtain ⟨c, hc⟩ := hdiv
      rcases c with _ | c'
      · have h0 : k - T = 0 := by simpa using hc
        omega
      · have e4 : (q + 1) * (c' + 1) = (q + 1) * c' + (q + 1) := by ring
        have h1 : (k - T) / (q + 1) = c' + 1 := by
          rw [hc]; exact Nat.mul_div_cancel_left _ hpos
        have h2 : (k - 1 - T) / (q + 1) = c' := by
          have h3 : k - 1 - T = q + (q + 1) * c' := by omega
          rw [h3, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega : q < q + 1),
            Nat.zero_add]
        rw [h1, h2]
        omega
    · rw [if_neg hdiv]
      have hr : (k - T) % (q + 1) ≠ 0 := fun h0 => hdiv (Nat.dvd_of_mod_eq_zero h0)
      have h2 : (k - 1 - T) / (q + 1) = (k - T) / (q + 1) := by
        have h3 : k - 1 - T = ((k - T) % (q + 1) - 1) + (q + 1) * ((k - T) / (q + 1)) := by
          omega
        rw [h3, Nat.add_mul_div_left _ _ hpos,
          Nat.div_eq_of_lt (by omega : (k - T) % (q + 1) - 1 < q + 1), Nat.zero_add]
      rw [h2]
      exact sub_self _

theorem srsWidth_zero (k : ℕ) : srsWidth k 0 = 0 := by
  unfold srsWidth
  apply Finset.sum_eq_zero
  intro i hi
  have := Finset.mem_Icc.mp hi
  omega

theorem srsWidth_succ (k j : ℕ) :
    srsWidth k (j + 1) = srsWidth k j + (-1 : ℤ) ^ j * dyckDelta k (j + 1) := by
  unfold srsWidth
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1), Nat.add_sub_cancel]

theorem width_step (k j : ℕ) (hj : (j + 1) * (j + 1 + 1) ≤ 2 * k) :
    (Odd (j + 1) ∧ (j + 1) ∣ k - (j + 1) * (j + 1 - 1) / 2 →
      srsWidth k (j + 1) = srsWidth k j + 1) ∧
    (¬ (Odd (j + 1) ∧ (j + 1) ∣ k - (j + 1) * (j + 1 - 1) / 2) →
      srsWidth k (j + 1) ≤ srsWidth k j) := by
  rw [srsWidth_succ, dyckDelta_eq k j hj]
  rcases Nat.even_or_odd j with hje | hjo
  · have hodd : Odd (j + 1) := hje.add_one
    rw [hje.neg_one_pow]
    by_cases hd : (j + 1) ∣ k - (j + 1) * (j + 1 - 1) / 2
    · rw [if_pos hd]
      exact ⟨fun _ => by omega, fun h => absurd ⟨hodd, hd⟩ h⟩
    · rw [if_neg hd]
      exact ⟨fun h => absurd h.2 hd, fun _ => by omega⟩
  · have hnodd : ¬ Odd (j + 1) := Nat.not_odd_iff_even.mpr hjo.add_one
    rw [hjo.neg_one_pow]
    by_cases hd : (j + 1) ∣ k - (j + 1) * (j + 1 - 1) / 2
    · rw [if_pos hd]
      exact ⟨fun h => absurd h.1 hnodd, fun _ => by omega⟩
    · rw [if_neg hd]
      exact ⟨fun h => absurd h.1 hnodd, fun _ => by omega⟩

theorem srsWidth_eq_card (k j : ℕ) (hj : j * (j + 1) ≤ 2 * k) :
    srsWidth k j =
      (((Finset.Icc 1 j).filter fun i => Odd i ∧ i ∣ k - i * (i - 1) / 2).card : ℤ) -
      (((Finset.Icc 1 j).filter fun i => Even i ∧ i ∣ k - i * (i - 1) / 2).card : ℤ) := by
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  unfold srsWidth
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_Icc.mp hi
  obtain ⟨q, rfl⟩ : ∃ q, i = q + 1 := ⟨i - 1, by omega⟩
  have hq : (q + 1) * (q + 1 + 1) ≤ 2 * k :=
    le_trans (Nat.mul_le_mul hi'.2 (by omega : q + 1 + 1 ≤ j + 1)) hj
  rw [dyckDelta_eq k q hq]
  have e : q + 1 - 1 = q := by omega
  rw [e]
  rcases Nat.even_or_odd q with hqe | hqo
  · have hodd : Odd (q + 1) := hqe.add_one
    have hnev : ¬ Even (q + 1) := Nat.not_even_iff_odd.mpr hodd
    rw [hqe.neg_one_pow]
    by_cases hd : (q + 1) ∣ k - (q + 1) * q / 2
    · simp [hd, hodd, hnev]
    · simp [hd]
  · have hev : Even (q + 1) := hqo.add_one
    have hnodd : ¬ Odd (q + 1) := Nat.not_odd_iff_even.mpr hev
    rw [hqo.neg_one_pow]
    by_cases hd : (q + 1) ∣ k - (q + 1) * q / 2
    · simp [hd, hev, hnodd]
    · simp [hd]

theorem even_term (k i : ℕ) (hev : Even i) (hi1 : 1 ≤ i) (hik : i * (i + 1) ≤ 2 * k)
    (hd : i ∣ k - i * (i - 1) / 2) :
    ∃ n t : ℕ, i = 2 * (n + 1) ∧ k = (n + 1) * (2 * n + 1 + 2 * t) := by
  obtain ⟨m, hm⟩ := hev
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  subst hm
  have e0 : n + 1 + (n + 1) - 1 = 2 * n + 1 := by omega
  have eA : (n + 1 + (n + 1)) * (2 * n + 1) = 2 * ((n + 1) * (2 * n + 1)) := by ring
  have eB : (n + 1 + (n + 1)) * (n + 1 + (n + 1) + 1) =
      2 * ((n + 1) * (2 * n + 1)) + 4 * (n + 1) := by ring
  rw [e0] at hd
  have eC : (n + 1 + (n + 1)) * (2 * n + 1) / 2 = (n + 1) * (2 * n + 1) := by omega
  rw [eC] at hd
  obtain ⟨t, ht⟩ := hd
  refine ⟨n, t, by omega, ?_⟩
  have eD : (n + 1) * (2 * n + 1 + 2 * t) =
      (n + 1) * (2 * n + 1) + (n + 1 + (n + 1)) * t := by ring
  omega

theorem even_term_val (k i : ℕ) (hev : Even i) (hi1 : 1 ≤ i) (hik : i * (i + 1) ≤ 2 * k)
    (hd : i ∣ k - i * (i - 1) / 2) : i.factorization 2 = k.factorization 2 + 1 := by
  obtain ⟨n, t, hin, hkn⟩ := even_term k i hev hi1 hik hd
  have hn0 : n + 1 ≠ 0 := by omega
  have hq0 : 2 * n + 1 + 2 * t ≠ 0 := by omega
  have hq2 : ¬ 2 ∣ 2 * n + 1 + 2 * t := by omega
  rw [hin, hkn, Nat.factorization_mul (by norm_num : (2 : ℕ) ≠ 0) hn0,
    Nat.factorization_mul hn0 hq0, Finsupp.add_apply, Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hq2]
  omega

theorem oddpart_mem (k j i o n t : ℕ) (hij : i ≤ j) (hin : i = 2 * (n + 1))
    (hkn : k = (n + 1) * (2 * n + 1 + 2 * t)) (ho_dvd : o ∣ i) (ho_pos : 0 < o) (ho_le : o ≤ i)
    (ho_nd : ¬ 2 ∣ o) :
    o ∈ (((Finset.Icc 1 j).filter fun i => Odd i ∧ i ∣ k - i * (i - 1) / 2 : Finset ℕ) : Set ℕ) := by
  have ho_odd : Odd o := Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp ho_nd)
  have hcop : Nat.Coprime o 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ho_nd).symm
  have hon : o ∣ n + 1 := Nat.Coprime.dvd_of_dvd_mul_left hcop (by rw [← hin]; exact ho_dvd)
  have hok : o ∣ k := by rw [hkn]; exact Dvd.dvd.mul_right hon _
  obtain ⟨c, hc⟩ := ho_odd
  have h2 : (2 : ℕ) ∣ o - 1 := ⟨c, by omega⟩
  have h3 : o ∣ o * (o - 1) / 2 := by
    rw [Nat.mul_div_assoc o h2]
    exact Dvd.intro _ rfl
  rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨by omega, by omega⟩, ⟨c, hc⟩, Nat.dvd_sub hok h3⟩

theorem srsWidth_nonneg (k j : ℕ) (hj : j * (j + 1) ≤ 2 * k) : 0 ≤ srsWidth k j := by
  rw [srsWidth_eq_card k j hj]
  have hle : ((Finset.Icc 1 j).filter fun i => Even i ∧ i ∣ k - i * (i - 1) / 2).card ≤
      ((Finset.Icc 1 j).filter fun i => Odd i ∧ i ∣ k - i * (i - 1) / 2).card := by
    apply Finset.card_le_card_of_injOn (fun i => i / 2 ^ (i.factorization 2))
    · intro i hi
      have hi' := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
      have hi1 := Finset.mem_Icc.mp hi'.1
      have hik : i * (i + 1) ≤ 2 * k :=
        le_trans (Nat.mul_le_mul hi1.2 (by omega : i + 1 ≤ j + 1)) hj
      obtain ⟨n, t, hin, hkn⟩ := even_term k i hi'.2.1 hi1.1 hik hi'.2.2
      have hi0 : i ≠ 0 := by omega
      exact oddpart_mem k j i (i / 2 ^ (i.factorization 2)) n t hi1.2 hin hkn
        (Nat.ordCompl_dvd i 2) (Nat.ordCompl_pos 2 hi0) (Nat.ordCompl_le i 2)
        (Nat.not_dvd_ordCompl Nat.prime_two hi0)
    · intro a ha b hb hab
      have ha' := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
      have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
      have ha1 := Finset.mem_Icc.mp ha'.1
      have hb1 := Finset.mem_Icc.mp hb'.1
      have hak : a * (a + 1) ≤ 2 * k :=
        le_trans (Nat.mul_le_mul ha1.2 (by omega : a + 1 ≤ j + 1)) hj
      have hbk : b * (b + 1) ≤ 2 * k :=
        le_trans (Nat.mul_le_mul hb1.2 (by omega : b + 1 ≤ j + 1)) hj
      have hva := even_term_val k a ha'.2.1 ha1.1 hak ha'.2.2
      have hvb := even_term_val k b hb'.2.1 hb1.1 hbk hb'.2.2
      have hv : a.factorization 2 = b.factorization 2 := by omega
      have hab' : a / 2 ^ (a.factorization 2) = b / 2 ^ (b.factorization 2) := hab
      calc a = 2 ^ (a.factorization 2) * (a / 2 ^ (a.factorization 2)) :=
            (Nat.ordProj_mul_ordCompl_eq_self a 2).symm
        _ = 2 ^ (b.factorization 2) * (b / 2 ^ (b.factorization 2)) := by rw [hab', hv]
        _ = b := Nat.ordProj_mul_ordCompl_eq_self b 2
  omega

theorem sum_consec (s l : ℕ) :
    (Finset.range l).sum (fun i => s + i) = l * s + l * (l - 1) / 2 := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    Finset.sum_range_id]

theorem consec_fwd (k s l : ℕ) (hs : 1 ≤ s) (hl : 1 ≤ l)
    (hsum : (Finset.range l).sum (fun i => s + i) = k) :
    l * (l + 1) ≤ 2 * k ∧ l ∣ k - l * (l - 1) / 2 ∧ l * s = k - l * (l - 1) / 2 := by
  rw [sum_consec] at hsum
  obtain ⟨q, rfl⟩ : ∃ q, l = q + 1 := ⟨l - 1, by omega⟩
  obtain ⟨T, hT⟩ : ∃ T, (q + 1) * q = 2 * T := by
    obtain ⟨c, hc⟩ := Nat.even_mul_succ_self q
    exact ⟨c, by have := Nat.mul_comm (q + 1) q; omega⟩
  have hq1 : q + 1 - 1 = q := by omega
  rw [hq1] at hsum ⊢
  have e3 : (q + 1) * (q + 1 + 1) = (q + 1) * q + 2 * (q + 1) := by ring
  have e5 := Nat.mul_le_mul_left (q + 1) hs
  have hmain : (q + 1) * s = k - (q + 1) * q / 2 := by omega
  refine ⟨by omega, ?_, hmain⟩
  exact Dvd.intro s hmain

theorem consec_bwd (k l : ℕ) (hl : 1 ≤ l) (hlk : l * (l + 1) ≤ 2 * k)
    (hd : l ∣ k - l * (l - 1) / 2) :
    ∃ s, 1 ≤ s ∧ s ≤ k ∧ l ≤ k ∧ (Finset.range l).sum (fun i => s + i) = k := by
  obtain ⟨q, rfl⟩ : ∃ q, l = q + 1 := ⟨l - 1, by omega⟩
  obtain ⟨T, hT⟩ : ∃ T, (q + 1) * q = 2 * T := by
    obtain ⟨c, hc⟩ := Nat.even_mul_succ_self q
    exact ⟨c, by have := Nat.mul_comm (q + 1) q; omega⟩
  have hq1 : q + 1 - 1 = q := by omega
  have e3 : (q + 1) * (q + 1 + 1) = (q + 1) * q + 2 * (q + 1) := by ring
  rw [hq1] at hd
  obtain ⟨s, hs⟩ := hd
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · rw [h0, Nat.mul_zero] at hs; omega
    · exact h0
  have e5 := Nat.mul_le_mul_left (q + 1) hs1
  have e6 := Nat.mul_le_mul_right s (by omega : 1 ≤ q + 1)
  refine ⟨s, hs1, by omega, by omega, ?_⟩
  rw [sum_consec, hq1]
  omega

theorem oddConsec_eq (k : ℕ) :
    oddConsecPartitions k =
      ((Finset.Icc 1 (rowLen k)).filter fun p => Odd p ∧ p ∣ k - p * (p - 1) / 2).card := by
  unfold oddConsecPartitions
  apply Finset.card_bij (fun (p : ℕ × ℕ) _ => p.2)
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hp1, hp2⟩, hodd, hsum⟩ := hp
    have h1 := Finset.mem_Icc.mp hp1
    have h2 := Finset.mem_Icc.mp hp2
    obtain ⟨ha, hb, _⟩ := consec_fwd k p.1 p.2 h1.1 h2.1 hsum
    show p.2 ∈ _
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨h2.1, (le_rowLen_iff k p.2).mpr ha⟩, hodd, hb⟩
  · intro p hp q hq hpq
    rw [Finset.mem_filter, Finset.mem_product] at hp hq
    obtain ⟨⟨hp1, hp2⟩, hpodd, hpsum⟩ := hp
    obtain ⟨⟨hq1, hq2⟩, hqodd, hqsum⟩ := hq
    have h2 : p.2 = q.2 := hpq
    have hpf := consec_fwd k p.1 p.2 (Finset.mem_Icc.mp hp1).1 (Finset.mem_Icc.mp hp2).1 hpsum
    have hqf := consec_fwd k q.1 q.2 (Finset.mem_Icc.mp hq1).1 (Finset.mem_Icc.mp hq2).1 hqsum
    have hq3 := hqf.2.2
    rw [← h2] at hq3
    have h1 : p.1 = q.1 :=
      Nat.eq_of_mul_eq_mul_left (Finset.mem_Icc.mp hp2).1 (hpf.2.2.trans hq3.symm)
    exact Prod.ext h1 h2
  · intro b hb
    rw [Finset.mem_filter, Finset.mem_Icc] at hb
    obtain ⟨⟨hb1, hb2⟩, hodd, hd⟩ := hb
    obtain ⟨s, hs1, hsk, hbk, hsum⟩ := consec_bwd k b hb1 ((le_rowLen_iff k b).mp hb2) hd
    refine ⟨(s, b), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨Finset.mem_Icc.mpr ⟨hs1, hsk⟩, Finset.mem_Icc.mpr ⟨hb1, hbk⟩⟩, hodd, hsum⟩

theorem octant_eq (k : ℕ) :
    octantSubparts k =
      ((Finset.Icc 1 (rowLen k)).filter fun p => Odd p ∧ p ∣ k - p * (p - 1) / 2).card := by
  unfold octantSubparts
  have hlayer : ∀ h ∈ Finset.Icc 1 (maxWidth k), layerSubparts k h =
      ((Finset.Icc 1 (rowLen k)).filter fun p : ℕ =>
        srsWidth k (p - 1) < (h : ℤ) ∧ (h : ℤ) ≤ srsWidth k p).card := by
    intro h hh
    exact layer_count (rowLen k) (srsWidth k) h (Finset.mem_Icc.mp hh).1 (srsWidth_zero k) _
  refine (Finset.sum_congr rfl hlayer).trans ?_
  apply crossing_count (rowLen k) (maxWidth k) (srsWidth k)
    (fun p => Odd p ∧ p ∣ k - p * (p - 1) / 2)
  · intro p hp hU
    have hp' := Finset.mem_Icc.mp hp
    obtain ⟨j, rfl⟩ : ∃ j, p = j + 1 := ⟨p - 1, by omega⟩
    have hj := (le_rowLen_iff k (j + 1)).mp hp'.2
    have hq1 : j + 1 - 1 = j := by omega
    rw [hq1]
    exact (width_step k j hj).1 hU
  · intro p hp hU
    have hp' := Finset.mem_Icc.mp hp
    obtain ⟨j, rfl⟩ : ∃ j, p = j + 1 := ⟨p - 1, by omega⟩
    have hj := (le_rowLen_iff k (j + 1)).mp hp'.2
    have hq1 : j + 1 - 1 = j := by omega
    rw [hq1]
    exact (width_step k j hj).2 hU
  · intro p hp
    have hp' := Finset.mem_Icc.mp hp
    obtain ⟨j, rfl⟩ : ∃ j, p = j + 1 := ⟨p - 1, by omega⟩
    have hj := (le_rowLen_iff k (j + 1)).mp hp'.2
    have hq1 : j + 1 - 1 = j := by omega
    rw [hq1]
    apply srsWidth_nonneg
    have hmono : j * (j + 1) ≤ (j + 1) * (j + 1 + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  · intro p hp
    unfold maxWidth
    exact Finset.le_sup (f := fun j => (srsWidth k j).toNat) hp

end OMAProofA285901

theorem OMA.solution : type_of% @OMA.S_oeis_a285901.main := by
  intro n _
  unfold OMA.S_oeis_a285901.a285901
  apply Finset.sum_congr rfl
  intro k _
  exact (OMAProofA285901.oddConsec_eq k).trans (OMAProofA285901.octant_eq k).symm
