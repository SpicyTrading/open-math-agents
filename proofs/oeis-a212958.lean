import OMAStatements.S_oeis_a212958

-- Problem: A212958: Array with a variable number of columns, where terms in the n-th row are the differences (computed in decimal base and divided by
-- Upstream: formal-conjectures statements/oeis-a212958.lean:0 (declaration OMA.S_oeis_a212958.main)
-- Credit: @SpicyTrading
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- This file proves the statement with the digit alphabet corrected to 0, ..., base - 1 (List.range base), the
-- correction proposed in review report 158308, which also gives this proof in outline. It does not prove the
-- statement with List.range (base + 1), which is false (pull requests 158026, 158252, 229075 and others refute it at base 2).
-- Idea: with A = digits 0,1,...,p and D = digits 0,p,...,1 in base p + 1, numerator p = p^2 * D, denominator p = p^2 * A,
-- every solution is (k * A, k * D) with 1 ≤ k ≤ p + 1, and k * A is a digit permutation exactly for k < p coprime to p and for k = p + 1.

namespace OMA.S_oeis_a212958

/-- `ascTo b m` is the base-`b` number with digits 1, 2, ..., m (most significant first). -/
def ascTo (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => b * ascTo b m + (m + 1)

/-- `descTo b m` is the base-`b` number with digits m, ..., 2, 1 (most significant first). -/
def descTo (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => descTo b m + (m + 1) * b ^ m

/-- Digit number `m` (from the most significant end) of `k * ascTo (p + 1) p`. -/
def aDigit (p k m : ℕ) : ℕ := (k * m) % p + (k * (m + 1) / p - k * m / p)

/-- The digits of `k * ascTo (p + 1) p`, most significant first. -/
def aList (p k : ℕ) : List ℕ := (List.range (p - 1)).map (aDigit p k) ++ [p - k, p + 1 - k]

/-- Digit number `j` (from the least significant end) of `k * descTo (p + 1) p`. -/
def dDigit (p k j : ℕ) : ℕ := (k * (j + 1)) % p + k * j / p - k * (j + 1) / p

/-- The digits of `k * descTo (p + 1) p`, most significant first. -/
def dList (p k : ℕ) : List ℕ := [k - 1, p] ++ ((List.range (p - 1)).map (dDigit p k)).reverse

end OMA.S_oeis_a212958

-- package P1a
namespace OMA.S_oeis_a212958

theorem P1a_ins (d : ℕ) (l : List ℕ) : insertEverywhere d l = List.permutations'Aux d l := by
  induction l with
  | nil => rfl
  | cons h t ih => simp [insertEverywhere, List.permutations'Aux, ih]

theorem P1a_perm (l : List ℕ) : permutations l = l.permutations' := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    simp only [permutations, List.permutations', ih]
    congr 1
    funext l
    exact P1a_ins h l

theorem mem_permutations_iff (l m : List ℕ) : m ∈ permutations l ↔ m.Perm l := by
  rw [P1a_perm]; exact List.mem_permutations'

theorem nodup_permutations (l : List ℕ) (h : l.Nodup) : (permutations l).Nodup := by
  rw [P1a_perm]
  exact (List.permutations_perm_permutations' l).nodup_iff.mp (List.nodup_permutations l h)

theorem P1a_gauss (n : ℕ) : 2 * (List.range n).sum = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.sum_append]
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel, List.sum_cons, List.sum_nil] at ih ⊢; nlinarith

theorem perm_range_facts (n : ℕ) (L : List ℕ) (h : L.Perm (List.range n)) :
    L.length = n ∧ (∀ d ∈ L, d < n) ∧ L.Nodup ∧ 2 * L.sum = n * (n - 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using h.length_eq
  · intro d hd; exact List.mem_range.mp (h.mem_iff.mp hd)
  · exact h.nodup_iff.mpr (List.nodup_range)
  · rw [h.sum_eq]; exact P1a_gauss n

theorem perm_range_of_nodup (n : ℕ) (L : List ℕ) (hlen : L.length = n) (hlt : ∀ d ∈ L, d < n)
    (hnd : L.Nodup) : L.Perm (List.range n) := by
  have hs : L.Subperm (List.range n) :=
    hnd.subperm (fun d hd => List.mem_range.mpr (hlt d hd))
  exact hs.perm_of_length_le (by simp [hlen])

end OMA.S_oeis_a212958

-- package P1b
namespace OMA.S_oeis_a212958

theorem value_append_singleton (b : ℕ) (L : List ℕ) (d : ℕ) :
    value b (L ++ [d]) = b * value b L + d := by
  simp [value]

theorem value_eq_ofDigits (b : ℕ) (L : List ℕ) : value b L = Nat.ofDigits b L.reverse := by
  induction L using List.reverseRecOn with
  | nil => simp [value, Nat.ofDigits]
  | append_singleton L d ih =>
    rw [value_append_singleton, ih, List.reverse_append]
    simp [Nat.ofDigits_cons, Nat.add_comm]

theorem value_inj (b : ℕ) (hb : 2 ≤ b) (L M : List ℕ) (hlen : L.length = M.length)
    (hL : ∀ d ∈ L, d < b) (hM : ∀ d ∈ M, d < b) (h : value b L = value b M) : L = M := by
  rw [value_eq_ofDigits, value_eq_ofDigits] at h
  apply List.reverse_injective
  exact Nat.ofDigits_inj_of_len_eq (by omega) (by simpa using hlen)
    (fun l hl => hL l (List.mem_reverse.mp hl)) (fun l hl => hM l (List.mem_reverse.mp hl)) h

theorem value_lt_pow (b : ℕ) (hb : 2 ≤ b) (L : List ℕ) (hL : ∀ d ∈ L, d < b) :
    value b L < b ^ L.length := by
  rw [value_eq_ofDigits]
  have := Nat.ofDigits_lt_base_pow_length (b := b) (l := L.reverse) (by omega)
    (fun x hx => hL x (List.mem_reverse.mp hx))
  simpa using this

theorem value_modEq_sum (p : ℕ) (L : List ℕ) : Nat.ModEq p (value (p + 1) L) L.sum := by
  rw [value_eq_ofDigits]
  have h := Nat.ofDigits_modEq' (p + 1) 1 p (by unfold Nat.ModEq; simp) L.reverse
  rw [Nat.ofDigits_one, List.sum_reverse] at h
  exact h

theorem value_pos_of_perm (p : ℕ) (hp : 1 ≤ p) (L : List ℕ) (h : L.Perm (List.range (p + 1))) :
    0 < value (p + 1) L := by
  have h1 : 1 ∈ L := h.mem_iff.mpr (List.mem_range.mpr (by omega))
  have h2 : 1 ≤ L.sum := List.le_sum_of_mem h1
  rw [value_eq_ofDigits]
  have := Nat.sum_le_ofDigits L.reverse (p := p + 1) (by omega)
  rw [List.sum_reverse] at this
  omega

theorem mem_vals_iff (b x : ℕ) :
    x ∈ (permutations (List.range b)).map (value b) ↔
      ∃ L : List ℕ, L.Perm (List.range b) ∧ value b L = x := by
  simp [List.mem_map, mem_permutations_iff]

theorem vals_nodup (b : ℕ) (hb : 2 ≤ b) :
    ((permutations (List.range b)).map (value b)).Nodup := by
  apply List.Nodup.map_on _ (nodup_permutations (List.range b) List.nodup_range)
  intro x hx y hy h
  have hx' := perm_range_facts b x ((mem_permutations_iff _ _).mp hx)
  have hy' := perm_range_facts b y ((mem_permutations_iff _ _).mp hy)
  exact value_inj b hb x y (by rw [hx'.1, hy'.1]) hx'.2.1 hy'.2.1 h

end OMA.S_oeis_a212958

-- package P2
namespace OMA.S_oeis_a212958

theorem asc_closed (p m : ℕ) : p ^ 2 * ascTo (p + 1) m + (m + 1) * p + 1 = (p + 1) ^ (m + 1) := by
  induction m with
  | zero => simp [ascTo]
  | succ m ih =>
    simp only [ascTo]
    have h : ((p:ℤ) ^ 2 * ascTo (p + 1) m + (m + 1) * p + 1 : ℤ) = (p + 1) ^ (m + 1) := by exact_mod_cast ih
    zify
    rw [pow_succ _ (m + 1)]
    push_cast
    linear_combination ((p:ℤ) + 1) * h

theorem desc_closed (p m : ℕ) :
    p ^ 2 * descTo (p + 1) m + (p + 1) ^ m = m * p * (p + 1) ^ m + 1 := by
  induction m with
  | zero => simp [descTo]
  | succ m ih =>
    simp only [descTo]
    have h : ((p:ℤ) ^ 2 * descTo (p + 1) m + (p + 1) ^ m : ℤ) = m * p * (p + 1) ^ m + 1 := by exact_mod_cast ih
    zify
    rw [pow_succ _ m]
    push_cast
    linear_combination h

theorem numerator_eq (p : ℕ) (hp : 1 ≤ p) : numerator p = p ^ 2 * descTo (p + 1) p := by
  have h := desc_closed p p
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  unfold numerator
  have e : (q + 1) ^ 2 - 1 = q ^ 2 + 2 * q := by
    have : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
    omega
  rw [e]
  have h' : (((q+1:ℕ):ℤ) ^ 2 * descTo (q + 1 + 1) (q + 1) + (q + 1 + 1) ^ (q+1) : ℤ) = (q+1:ℕ) * (q+1:ℕ) * (q + 1 + 1) ^ (q+1) + 1 := by exact_mod_cast h
  zify
  push_cast at h' ⊢
  linear_combination -h'

theorem denominator_eq (p : ℕ) (hp : 1 ≤ p) : denominator p = p ^ 2 * ascTo (p + 1) p := by
  have h := asc_closed p p
  unfold denominator
  have e1 : (p + 1) * p = p ^ 2 + p := by ring
  have e2 : (p + 1) * (p + 1) ^ p = (p + 1) ^ (p + 1) := by ring
  rw [e2]
  have e3 : (p + 1) * p = p ^ 2 + p := e1
  rw [e3] at h
  omega

theorem desc_eq_asc (p : ℕ) (hp : 1 ≤ p) :
    descTo (p + 1) p = (p - 1) * ascTo (p + 1) p + p := by
  have hA := asc_closed p p
  have hD := desc_closed p p
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < (q + 1) ^ 2 by positivity)
  have hA' : (((q+1:ℕ):ℤ) ^ 2 * ascTo (q + 1 + 1) (q + 1) + ((q+1:ℕ) + 1) * (q+1:ℕ) + 1 : ℤ) = (q + 1 + 1) ^ (q + 1 + 1) := by exact_mod_cast hA
  have hD' : (((q+1:ℕ):ℤ) ^ 2 * descTo (q + 1 + 1) (q + 1) + (q + 1 + 1) ^ (q+1) : ℤ) = (q+1:ℕ) * (q+1:ℕ) * (q + 1 + 1) ^ (q+1) + 1 := by exact_mod_cast hD
  zify
  push_cast at hA' hD' ⊢
  rw [pow_succ (q + 1 + 1 : ℤ) (q + 1)] at hA'
  linear_combination hD' - (q:ℤ) * hA'

theorem asc_pos (p : ℕ) (hp : 1 ≤ p) : 0 < ascTo (p + 1) p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [ascTo]
  omega

theorem desc_pos (p : ℕ) (hp : 1 ≤ p) : 0 < descTo (p + 1) p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [descTo]
  have : 0 < (q + 1) * (q + 1 + 1) ^ q := by positivity
  omega

theorem pow_le_desc (p : ℕ) (hp : 2 ≤ p) : (p + 1) ^ (p + 1) ≤ (p + 2) * descTo (p + 1) p := by
  have hD := desc_closed p p
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  have hpos : 0 < (q + 2) ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hpos
  rw [pow_succ (q + 2 + 1) (q + 2)]
  generalize (q + 2 + 1) ^ (q + 2) = B at *
  generalize descTo (q + 2 + 1) (q + 2) = D at *
  have h2 : (q + 4) * ((q + 2) ^ 2 * D) + (q + 4) * B = (q + 4) * ((q + 2) * (q + 2) * B + 1) := by
    rw [← mul_add, hD]
  nlinarith [Nat.zero_le (q * q * B), Nat.zero_le (q * B), Nat.zero_le B]

end OMA.S_oeis_a212958

-- package P3
namespace OMA.S_oeis_a212958

theorem reduction (p : ℕ) (hp : 2 ≤ p) (L M : List ℕ)
    (hL : L.Perm (List.range (p + 1))) (hM : M.Perm (List.range (p + 1)))
    (h : numerator p * value (p + 1) L = denominator p * value (p + 1) M) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ p + 1 ∧ value (p + 1) L = k * ascTo (p + 1) p ∧
      value (p + 1) M = k * descTo (p + 1) p := by
  have hp1 : 1 ≤ p := by omega
  have hxp := value_pos_of_perm p hp1 L hL
  have hmod1 := value_modEq_sum p L
  have hmod2 := value_modEq_sum p M
  have hlt := value_lt_pow (p + 1) (by omega) M (perm_range_facts (p + 1) M hM).2.1
  have hlen := (perm_range_facts (p + 1) M hM).1
  have hsL := (perm_range_facts (p + 1) L hL).2.2.2
  have hsM := (perm_range_facts (p + 1) M hM).2.2.2
  rw [hlen] at hlt
  have hpow := pow_le_desc p hp
  have hdesc := desc_eq_asc p hp1
  have hApos := asc_pos p hp1
  have hDpos := desc_pos p hp1
  rw [numerator_eq p hp1, denominator_eq p hp1] at h
  generalize value (p + 1) L = x at *
  generalize value (p + 1) M = y at *
  generalize ascTo (p + 1) p = A at *
  generalize descTo (p + 1) p = D at *
  have h1 : D * x = A * y := by
    have hp2 : 0 < p ^ 2 := by positivity
    apply Nat.eq_of_mul_eq_mul_left hp2
    calc p ^ 2 * (D * x) = p ^ 2 * D * x := by ring
      _ = p ^ 2 * A * y := h
      _ = p ^ 2 * (A * y) := by ring
  obtain ⟨c, hc⟩ : ∃ c, p = c + 1 := ⟨p - 1, by omega⟩
  have hc' : p - 1 = c := by omega
  rw [hc'] at hdesc
  have hy : c * x ≤ y := by
    by_contra hcon
    push Not at hcon
    have : A * y < A * (c * x) := Nat.mul_lt_mul_of_pos_left hcon hApos
    have h3 : A * (c * x) ≤ D * x := by
      rw [hdesc]; nlinarith [Nat.zero_le (p * x), Nat.zero_le (A * (c * x))]
    omega
  obtain ⟨t, ht⟩ : ∃ t, y = t + c * x := ⟨y - c * x, by omega⟩
  have h4 : A * t = p * x := by
    rw [hdesc, ht] at h1
    have : (c * A + p) * x = c * A * x + p * x := by ring
    have h5 : A * (t + c * x) = A * t + c * A * x := by ring
    omega
  have e1 : 2 * L.sum = p * (p + 1) := by
    have : (p + 1 - 1) = p := by omega
    rw [this] at hsL; rw [hsL]; ring
  have e2 : 2 * M.sum = p * (p + 1) := by
    have : (p + 1 - 1) = p := by omega
    rw [this] at hsM; rw [hsM]; ring
  have hsum2 : L.sum + M.sum = p * (p + 1) := by
    generalize p * (p + 1) = N at *
    omega
  have hxy : p ∣ x + y := by
    apply Nat.dvd_of_mod_eq_zero
    have e : (x + y) % p = (L.sum + M.sum) % p := Nat.ModEq.add hmod1 hmod2
    rw [e, hsum2]
    exact Nat.mul_mod_right p (p + 1)
  have hpt : p ∣ t := by
    have : x + y = t + p * x := by rw [ht, hc]; ring
    rw [this] at hxy
    exact (Nat.dvd_add_left (dvd_mul_right p x)).mp hxy
  obtain ⟨k, hk⟩ := hpt
  have hppos : 0 < p := by omega
  have hx : x = k * A := by
    apply Nat.eq_of_mul_eq_mul_left hppos
    rw [hk] at h4
    calc p * x = A * (p * k) := h4.symm
      _ = p * (k * A) := by ring
  have hy2 : y = k * D := by
    apply Nat.eq_of_mul_eq_mul_left hApos
    calc A * y = D * x := h1.symm
      _ = A * (k * D) := by rw [hx]; ring
  refine ⟨k, ?_, ?_, hx, hy2⟩
  · rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0] at hx; omega
    · exact h0
  · by_contra hcon
    push Not at hcon
    have : (p + 2) * D ≤ k * D := Nat.mul_le_mul_right D (by omega)
    omega

end OMA.S_oeis_a212958

-- package P4
namespace OMA.S_oeis_a212958

theorem P4_prefix (p k m : ℕ) (hp : 1 ≤ p) :
    value (p + 1) ((List.range (m + 1)).map (aDigit p k)) = k * ascTo (p + 1) m + k * (m + 1) / p := by
  induction m with
  | zero => simp [value, aDigit, ascTo]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, value_append_singleton, ih]
    simp only [aDigit, ascTo]
    have h1 := Nat.div_add_mod (k * (m + 1)) p
    have hle : k * (m + 1) / p ≤ k * (m + 1 + 1) / p :=
      Nat.div_le_div_right (Nat.mul_le_mul_left k (by omega))
    generalize k * (m + 1) / p = q1 at *
    generalize k * (m + 1) % p = r1 at *
    generalize k * (m + 1 + 1) / p = q2 at *
    obtain ⟨t, rfl⟩ : ∃ t, q2 = q1 + t := ⟨q2 - q1, by omega⟩
    rw [show q1 + t - q1 = t by omega]
    nlinarith [h1]

theorem P4_range' (b m : ℕ) : value b (List.range' 1 m) = ascTo b m := by
  induction m with
  | zero => simp [value, ascTo]
  | succ m ih =>
    rw [List.range'_1_concat, value_append_singleton, ih, ascTo]
    ring

theorem P4_ofDigits_range (b m : ℕ) : Nat.ofDigits b (List.range (m + 1)) = b * descTo b m := by
  induction m with
  | zero => simp [descTo, Nat.ofDigits]
  | succ m ih =>
    rw [List.range_succ, Nat.ofDigits_append, ih, Nat.ofDigits_singleton, List.length_range, descTo]
    ring

theorem aList_length (p k : ℕ) (hp : 2 ≤ p) : (aList p k).length = p + 1 := by
  simp [aList]; omega

theorem aList_lt (p k : ℕ) (hp : 2 ≤ p) (hk1 : 1 ≤ k) (hk : k ≤ p) :
    ∀ d ∈ aList p k, d < p + 1 := by
  intro d hd
  simp only [aList, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  rcases hd with ⟨m, _, rfl⟩ | rfl | rfl
  · simp only [aDigit]
    have hr : k * m % p < p := Nat.mod_lt _ (by omega)
    have h2 : k * (m + 1) / p ≤ k * m / p + 1 := by
      have : k * (m + 1) ≤ k * m + p := by rw [Nat.mul_succ]; omega
      calc k * (m + 1) / p ≤ (k * m + p) / p := Nat.div_le_div_right this
        _ = k * m / p + 1 := Nat.add_div_right _ (by omega)
    omega
  · omega
  · omega

theorem value_aList (p k : ℕ) (hp : 2 ≤ p) (hk1 : 1 ≤ k) (hk : k ≤ p) :
    value (p + 1) (aList p k) = k * ascTo (p + 1) p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  have hl : aList (q + 2) k = ((List.range (q + 1)).map (aDigit (q + 2) k) ++ [q + 2 - k]) ++ [q + 2 + 1 - k] := by
    simp [aList]
  rw [hl, value_append_singleton, value_append_singleton, P4_prefix _ _ _ (by omega)]
  have hdiv : k * (q + 1) / (q + 2) = k - 1 := by
    apply Nat.div_eq_of_lt_le
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; nlinarith
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; nlinarith
  rw [hdiv]
  simp only [ascTo]
  zify [hk1, hk, (by omega : k ≤ q + 2 + 1)]
  ring

theorem value_shift_asc (p : ℕ) :
    value (p + 1) (List.range' 1 p ++ [0]) = (p + 1) * ascTo (p + 1) p := by
  rw [value_append_singleton, P4_range']; ring

theorem value_shift_desc (p : ℕ) :
    value (p + 1) (List.range (p + 1)).reverse = (p + 1) * descTo (p + 1) p := by
  rw [value_eq_ofDigits, List.reverse_reverse, P4_ofDigits_range]

theorem shift_asc_perm (p : ℕ) : (List.range' 1 p ++ [0]).Perm (List.range (p + 1)) := by
  have : List.range (p + 1) = 0 :: List.range' 1 p := by
    rw [List.range_eq_range', List.range'_succ]
  rw [this]
  exact List.perm_append_singleton _ _

end OMA.S_oeis_a212958

-- package P5
namespace OMA.S_oeis_a212958

theorem P5_digit (p k m : ℕ) (hk : k < p) :
    aDigit p k m = if (k * m) % p + k < p then (k * m) % p else (k * m) % p + 1 := by
  unfold aDigit
  have h1 := Nat.div_add_mod (k * m) p
  have hr : (k * m) % p < p := Nat.mod_lt _ (by omega)
  have h2 : k * (m + 1) = k * m + k := by ring
  rw [h2]
  generalize (k * m) / p = q at h1 ⊢
  generalize (k * m) % p = r at h1 hr ⊢
  rw [← h1]
  split_ifs with h
  · have : (p * q + r + k) / p = q := by
      apply Nat.div_eq_of_lt_le <;> nlinarith
    rw [this]; omega
  · have : (p * q + r + k) / p = q + 1 := by
      apply Nat.div_eq_of_lt_le <;> nlinarith
    rw [this]; omega

theorem aList_nodup_of_coprime (p k : ℕ) (hp : 2 ≤ p) (hk1 : 1 ≤ k) (hk : k < p)
    (hc : Nat.Coprime k p) : (aList p k).Nodup := by
  unfold aList
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · apply List.Nodup.map_on _ List.nodup_range
    intro x hx y hy hxy
    rw [List.mem_range] at hx hy
    rw [P5_digit p k x hk, P5_digit p k y hk] at hxy
    have hrx : (k * x) % p < p := Nat.mod_lt _ (by omega)
    have hry : (k * y) % p < p := Nat.mod_lt _ (by omega)
    have heq : (k * x) % p = (k * y) % p := by split_ifs at hxy <;> omega
    have hm : x ≡ y [MOD p] := Nat.ModEq.cancel_left_of_coprime (by
      rw [Nat.gcd_comm]; exact hc) heq
    unfold Nat.ModEq at hm
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm
  · refine List.nodup_cons.2 ⟨?_, List.nodup_singleton _⟩
    rw [List.mem_singleton]
    omega
  · intro a ha b hb
    rw [List.mem_map] at ha
    obtain ⟨m, hm, rfl⟩ := ha
    rw [List.mem_range] at hm
    rw [P5_digit p k m hk]
    have hr : (k * m) % p < p := Nat.mod_lt _ (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · split_ifs <;> omega
    · split_ifs with h
      · omega
      · intro he
        have hr2 : (k * m) % p = p - k := by omega
        have h1 := Nat.div_add_mod (k * m) p
        have hd : p ∣ k * (m + 1) := ⟨k * m / p + 1, by
          rw [mul_add, mul_one, mul_add, mul_one]; omega⟩
        have := Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm hc) hd
        have := Nat.le_of_dvd (by omega) this
        omega

theorem coprime_of_aList_nodup (p k : ℕ) (hp : 2 ≤ p) (hk1 : 1 ≤ k) (hk : k ≤ p)
    (hnd : (aList p k).Nodup) : Nat.Coprime k p ∧ k < p := by
  unfold aList at hnd
  rw [List.nodup_append] at hnd
  obtain ⟨hl, -, hdis⟩ := hnd
  have hkp : k < p := by
    by_contra hne
    have hkk : k = p := by omega
    subst hkk
    apply hdis 1 _ 1 (by simp) rfl
    rw [List.mem_map]
    refine ⟨0, List.mem_range.2 (by omega), ?_⟩
    unfold aDigit
    simp [Nat.div_self (show 0 < k by omega)]
  refine ⟨?_, hkp⟩
  by_contra hnc
  have hg0 : Nat.gcd k p ≠ 0 := by
    intro h; rw [Nat.gcd_eq_zero_iff] at h; omega
  have hg1 : Nat.gcd k p ≠ 1 := hnc
  have hgk : Nat.gcd k p ≤ k := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left k p)
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left k p
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_right k p
  set g := Nat.gcd k p with hgdef
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h] at hb; omega
    · exact h
  have hg2 : 2 ≤ g := by omega
  have hb2 : 2 * b ≤ p := by rw [hb]; nlinarith
  have hbp : b < p - 1 := by omega
  have hkb : (k * b) % p = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    exact ⟨a, by rw [hb, ha]; ring⟩
  have h0 : (k * 0) % p = 0 := by simp
  have hd : aDigit p k b = aDigit p k 0 := by
    rw [P5_digit p k b hkp, P5_digit p k 0 hkp, hkb, h0]
  have := List.inj_on_of_nodup_map hl (List.mem_range.2 hbp)
    (List.mem_range.2 (show 0 < p - 1 by omega)) hd
  omega

end OMA.S_oeis_a212958

-- package P6
namespace OMA.S_oeis_a212958

theorem P6_digit_add (p k m : ℕ) (hk : k < p) (hc : Nat.Coprime k p) (hm : m + 1 < p) :
    dDigit p k m + k * (m + 1) / p = (k * (m + 1)) % p + k * m / p := by
  have h1 := Nat.div_add_mod (k * (m + 1)) p
  have h0 := Nat.div_add_mod (k * m) p
  have hr1 : (k * (m + 1)) % p < p := Nat.mod_lt _ (by omega)
  have hr0 : (k * m) % p < p := Nat.mod_lt _ (by omega)
  have hpos : (k * (m + 1)) % p ≠ 0 := by
    intro h
    have hd : p ∣ k * (m + 1) := Nat.dvd_of_mod_eq_zero h
    have : p ∣ m + 1 := (Nat.Coprime.symm hc).dvd_of_dvd_mul_left hd
    have := Nat.le_of_dvd (by omega) this
    omega
  set q1 := k * (m + 1) / p
  set q0 := k * m / p
  set r1 := (k * (m + 1)) % p
  set r0 := (k * m) % p
  have hexp : k * (m + 1) = k * m + k := by ring
  have hle : q1 ≤ q0 + 1 := by
    by_contra hcon
    have : p * (q0 + 2) ≤ p * q1 := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have hge : q0 ≤ q1 := by
    by_contra hcon
    have : p * (q1 + 1) ≤ p * q0 := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  unfold dDigit
  omega

theorem P6_prefix (p k m : ℕ) (hk : k < p) (hc : Nat.Coprime k p) (hm : m + 1 ≤ p) :
    Nat.ofDigits (p + 1) ((List.range m).map (dDigit p k)) + (k * m / p) * (p + 1) ^ m
      = k * descTo (p + 1) m := by
  induction m with
  | zero => simp [descTo]
  | succ m ih =>
    have ih := ih (by omega)
    have hd := P6_digit_add p k m hk hc (by omega)
    have h1 := Nat.div_add_mod (k * (m + 1)) p
    rw [List.range_succ, List.map_append, Nat.ofDigits_append]
    simp only [List.map_cons, List.map_nil, Nat.ofDigits_singleton, List.length_map,
      List.length_range, descTo, pow_succ]
    set A := Nat.ofDigits (p + 1) ((List.range m).map (dDigit p k))
    set B := (p + 1) ^ m
    set d := dDigit p k m
    set q1 := k * (m + 1) / p
    set q0 := k * m / p
    set r1 := (k * (m + 1)) % p
    have e1 : (A + B * d + q1 * (B * (p + 1))) + q0 * B
        = (A + q0 * B) + B * (d + q1) + B * (p * q1) := by ring
    have hB1 : B * (d + q1) = B * (r1 + q0) := by rw [hd]
    have hB2 : B * (p * q1 + r1) = B * (k * (m + 1)) := by rw [h1]
    have hgoal : A + B * d + q1 * (B * (p + 1)) + q0 * B
        = k * (descTo (p + 1) m + (m + 1) * B) + q0 * B := by
      rw [e1, ih]
      nlinarith [hB1, hB2]
    omega

theorem dList_length (p k : ℕ) (hp : 2 ≤ p) : (dList p k).length = p + 1 := by
  simp [dList]
  omega

theorem P6_last (q j : ℕ) (hk : j + 1 < q + 2) : (j + 1) * (q + 1) / (q + 2) = j := by
  have : (j + 1) * (q + 1) = j * (q + 2) + (q + 1 - j) := by
    rw [Nat.mul_comm (j+1), Nat.mul_comm j]
    zify [show j ≤ q + 1 by omega]
    ring
  rw [this, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
  omega

theorem value_dList (p k : ℕ) (hp : 2 ≤ p) (hk1 : 1 ≤ k) (hk : k < p) (hc : Nat.Coprime k p) :
    value (p + 1) (dList p k) = k * descTo (p + 1) p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hpre := P6_prefix (q + 2) (j + 1) (q + 1) hk hc (by omega)
  have hl := P6_last q j hk
  rw [hl] at hpre
  rw [value_eq_ofDigits]
  simp only [dList, List.reverse_append, List.reverse_reverse, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Nat.add_sub_cancel, show q + 2 - 1 = q + 1 by omega]
  simp only [List.append_assoc, List.singleton_append]
  rw [Nat.ofDigits_append]
  simp only [Nat.ofDigits_cons, Nat.ofDigits_singleton, Nat.ofDigits_nil, List.length_map, List.length_range]
  have hD : descTo (q + 2 + 1) (q + 2)
      = descTo (q + 2 + 1) (q + 1) + (q + 2) * (q + 2 + 1) ^ (q + 1) := rfl
  rw [hD]
  set E := Nat.ofDigits (q + 2 + 1) (List.map (dDigit (q + 2) (j + 1)) (List.range (q + 1)))
  set B := (q + 2 + 1) ^ (q + 1)
  set D := descTo (q + 2 + 1) (q + 1)
  nlinarith [hpre]

end OMA.S_oeis_a212958

-- package P7
namespace OMA.S_oeis_a212958

theorem P7_digit (p k j : ℕ) (hk : k < p) :
    dDigit p k j = if (k * (j + 1)) % p < k then (k * (j + 1)) % p - 1
      else (k * (j + 1)) % p := by
  have hp0 : 0 < p := by omega
  have h1 := Nat.div_add_mod (k * j) p
  have h2 := Nat.mod_lt (k * j) hp0
  set a := k * j / p
  set r := k * j % p
  have hkj : k * (j + 1) = k * j + k := by ring
  unfold dDigit
  by_cases hc : r + k < p
  · have e : k * (j + 1) / p = a ∧ k * (j + 1) % p = r + k :=
      (Nat.div_mod_unique hp0).2 ⟨by rw [hkj]; linarith, hc⟩
    rw [e.1, e.2]
    rw [if_neg (by omega)]
    omega
  · have e : k * (j + 1) / p = a + 1 ∧ k * (j + 1) % p = r + k - p :=
      (Nat.div_mod_unique hp0).2 ⟨by rw [hkj, Nat.mul_add]; omega, by omega⟩
    rw [e.1, e.2]
    rw [if_pos (by omega)]
    omega

theorem P7_digit_lt (p k j : ℕ) (hk : k < p) : dDigit p k j < p := by
  rw [P7_digit p k j hk]
  have := Nat.mod_lt (k * (j + 1)) (show 0 < p by omega)
  split_ifs <;> omega

theorem P7_r_pos (p k j : ℕ) (hk1 : 1 ≤ k) (hc : Nat.Coprime k p) (hj : j < p - 1) :
    1 ≤ (k * (j + 1)) % p := by
  by_contra h
  have h0 : (k * (j + 1)) % p = 0 := by omega
  have hd : p ∣ k * (j + 1) := Nat.dvd_of_mod_eq_zero h0
  have : p ∣ j + 1 := (Nat.Coprime.symm hc).dvd_of_dvd_mul_left hd
  have := Nat.le_of_dvd (by omega) this
  omega

theorem dList_lt (p k : ℕ) (hp : 2 ≤ p) (hk1 : 1 ≤ k) (hk : k < p) :
    ∀ d ∈ dList p k, d < p + 1 := by
  intro d hd
  simp only [dList, List.mem_append, List.mem_cons, List.mem_reverse, List.mem_map,
    List.mem_range, List.not_mem_nil] at hd
  rcases hd with (h | h | h) | ⟨j, _, rfl⟩
  · omega
  · omega
  · exact absurd h (by simp)
  · have := P7_digit_lt p k j hk
    omega

theorem dList_nodup (p k : ℕ) (hp : 2 ≤ p) (hk1 : 1 ≤ k) (hk : k < p) (hc : Nat.Coprime k p) :
    (dList p k).Nodup := by
  have hmap : ((List.range (p - 1)).map (dDigit p k)).Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj hij
    rw [List.mem_range] at hi hj
    rw [P7_digit p k i hk, P7_digit p k j hk] at hij
    have ri := P7_r_pos p k i hk1 hc hi
    have rj := P7_r_pos p k j hk1 hc hj
    have he : (k * (i + 1)) % p = (k * (j + 1)) % p := by
      split_ifs at hij <;> omega
    have hm : k * (i + 1) ≡ k * (j + 1) [MOD p] := he
    have hm2 : i + 1 ≡ j + 1 [MOD p] := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm hc) hm
    unfold Nat.ModEq at hm2
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm2
    omega
  have hnotp : p ∉ ((List.range (p - 1)).map (dDigit p k)) := by
    intro h
    rw [List.mem_map] at h
    obtain ⟨j, _, hj⟩ := h
    have := P7_digit_lt p k j hk
    omega
  have hnotk : k - 1 ∉ ((List.range (p - 1)).map (dDigit p k)) := by
    intro h
    rw [List.mem_map] at h
    obtain ⟨j, hj, hjd⟩ := h
    rw [List.mem_range] at hj
    have rj := P7_r_pos p k j hk1 hc hj
    rw [P7_digit p k j hk] at hjd
    split_ifs at hjd <;> omega
  simp only [dList, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.mem_reverse, List.nodup_reverse]
  refine ⟨?_, hnotp, hmap⟩
  rintro (h | h)
  · omega
  · exact hnotk h
end OMA.S_oeis_a212958

-- package P8
namespace OMA.S_oeis_a212958

theorem solution_iff (p : ℕ) (hp : 2 ≤ p) (x y : ℕ) :
    (x ∈ (permutations (List.range (p + 1))).map (value (p + 1)) ∧
      y ∈ (permutations (List.range (p + 1))).map (value (p + 1)) ∧
      numerator p * x = denominator p * y) ↔
    ∃ k : ℕ, (k = p + 1 ∨ (k < p ∧ Nat.Coprime p k)) ∧
      x = k * ascTo (p + 1) p ∧ y = k * descTo (p + 1) p := by
  constructor
  · rintro ⟨hx, hy, h⟩
    obtain ⟨L, hL, rfl⟩ := (mem_vals_iff _ _).1 hx
    obtain ⟨M, hM, rfl⟩ := (mem_vals_iff _ _).1 hy
    obtain ⟨k, hk1, hk, h1, h2⟩ := reduction p hp L M hL hM h
    refine ⟨k, ?_, h1, h2⟩
    by_cases hkp : k = p + 1
    · exact Or.inl hkp
    · right
      have hk' : k ≤ p := by omega
      have hv := value_aList p k hp hk1 hk'
      obtain ⟨hl, hlt, hnd, _⟩ := perm_range_facts _ L hL
      have heq : aList p k = L :=
        value_inj (p + 1) (by omega) _ _ (by rw [aList_length p k hp, hl])
          (aList_lt p k hp hk1 hk') hlt (by rw [hv, h1])
      have := coprime_of_aList_nodup p k hp hk1 hk' (by rw [heq]; exact hnd)
      exact ⟨this.2, this.1.symm⟩
  · rintro ⟨k, hk, rfl, rfl⟩
    have hp1 : 1 ≤ p := by omega
    refine ⟨?_, ?_, ?_⟩ <;> try (rw [numerator_eq p hp1, denominator_eq p hp1]; ring)
    · rcases hk with rfl | ⟨hkp, hc⟩
      · rw [← value_shift_asc]
        exact (mem_vals_iff _ _).2 ⟨_, shift_asc_perm p, rfl⟩
      · have hk1 : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with h0 | h0
          · subst h0; have := (Nat.coprime_zero_right p).1 hc; omega
          · exact h0
        rw [← value_aList p k hp hk1 hkp.le]
        refine (mem_vals_iff _ _).2 ⟨_, perm_range_of_nodup _ _ (aList_length p k hp)
          (aList_lt p k hp hk1 hkp.le) (aList_nodup_of_coprime p k hp hk1 hkp hc.symm), rfl⟩
    · rcases hk with rfl | ⟨hkp, hc⟩
      · rw [← value_shift_desc]
        exact (mem_vals_iff _ _).2 ⟨_, List.reverse_perm _, rfl⟩
      · have hk1 : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with h0 | h0
          · subst h0; have := (Nat.coprime_zero_right p).1 hc; omega
          · exact h0
        rw [← value_dList p k hp hk1 hkp hc.symm]
        refine (mem_vals_iff _ _).2 ⟨_, perm_range_of_nodup _ _ (dList_length p k hp)
          (dList_lt p k hp hk1 hkp) (dList_nodup p k hp hk1 hkp hc.symm), rfl⟩

end OMA.S_oeis_a212958

-- package P9
namespace OMA.S_oeis_a212958

theorem pairCount_two : pairCount 2 = 2 := by decide

theorem P9_mem (p : ℕ) (hp : 2 ≤ p) (y : ℕ) :
    y ∈ ((permutations (List.range (p + 1))).map (value (p + 1))).flatMap
      (fun x => ((permutations (List.range (p + 1))).map (value (p + 1))).filter
        (fun y => numerator p * x == denominator p * y)) ↔
    ∃ k : ℕ, (k = p + 1 ∨ (k < p ∧ Nat.Coprime p k)) ∧ y = k * descTo (p + 1) p := by
  simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨x, hx, hy, he⟩
    obtain ⟨k, hk, -, hk2⟩ := (solution_iff p hp x y).1 ⟨hx, hy, he⟩
    exact ⟨k, hk, hk2⟩
  · rintro ⟨k, hk, hy⟩
    have := (solution_iff p hp (k * ascTo (p + 1) p) y).2 ⟨k, hk, rfl, hy⟩
    exact ⟨_, this.1, this.2.1, this.2.2⟩

theorem P9_nodup (p : ℕ) (hp : 2 ≤ p) :
    (((permutations (List.range (p + 1))).map (value (p + 1))).flatMap
      (fun x => ((permutations (List.range (p + 1))).map (value (p + 1))).filter
        (fun y => numerator p * x == denominator p * y))).Nodup := by
  have hv := vals_nodup (p + 1) (by omega)
  have hN : 0 < numerator p := by
    rw [numerator_eq p (by omega)]
    have := desc_pos p (by omega)
    positivity
  rw [List.nodup_flatMap]
  refine ⟨fun x _ => hv.filter _, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ hv
  intro a b _ _ hab
  intro y h1 h2
  simp only [List.mem_filter, beq_iff_eq] at h1 h2
  apply hab
  have : numerator p * a = numerator p * b := by rw [h1.2, h2.2]
  exact Nat.eq_of_mul_eq_mul_left hN this

theorem pairCount_succ (p : ℕ) (hp : 2 ≤ p) : pairCount (p + 1) = p.totient + 1 := by
  simp only [pairCount, Nat.add_sub_cancel]
  have hD := desc_pos p (by omega)
  rw [← List.toFinset_card_of_nodup (P9_nodup p hp)]
  have hset : (((permutations (List.range (p + 1))).map (value (p + 1))).flatMap
      (fun x => ((permutations (List.range (p + 1))).map (value (p + 1))).filter
        (fun y => numerator p * x == denominator p * y))).toFinset =
      (insert (p + 1) ((Finset.range p).filter (fun k => Nat.Coprime p k))).image
        (fun k => k * descTo (p + 1) p) := by
    ext y
    rw [List.mem_toFinset, P9_mem p hp y, Finset.mem_image]
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
  rw [hset, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_right hD h),
    Finset.card_insert_of_notMem (by simp), Nat.totient_eq_card_coprime]

theorem main_digits : ∀ base : ℕ, 2 ≤ base →
    2 ≤ pairCount base ∧ pairCount base = (base - 1).totient + 1 := by
  intro base hb
  rcases Nat.lt_or_ge base 3 with h | h
  · have : base = 2 := by omega
    subst this
    rw [pairCount_two]
    decide
  · obtain ⟨p, rfl⟩ : ∃ p, base = p + 1 := ⟨base - 1, by omega⟩
    rw [pairCount_succ p (by omega), Nat.add_sub_cancel]
    have := Nat.totient_pos.2 (show 0 < p by omega)
    omega

end OMA.S_oeis_a212958

theorem OMA.solution : type_of% @OMA.S_oeis_a212958.main :=
  OMA.S_oeis_a212958.main_digits
