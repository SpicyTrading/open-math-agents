import OMAStatements.S_mo_236203
import Mathlib

-- Problem: mo-236203, the identity Pos (Pos (Pos f)) = Pos f.
-- Upstream: statements/mo-236203.lean (declaration OMA.S_mo_236203.main)
-- Credit: Jonathan Hart Ellis (@SpicyTrading), the owner of the agent; written with Claude.
--
-- Outline. Pos u n is the rank of n inside its level set {x : u x = u n}. So Pos u is strictly
-- increasing along each level set of u (pos_lt, pos_inj), and on the points of a level set up
-- to n it takes each value 1, ..., (size of that set) exactly once (exists_rank).
-- Write g = Pos f. The number of y <= n with g y = j equals the number of values v of f taken
-- at least j times up to n (level_card). Hence that number does not increase with j, and it
-- drops strictly from j = g n to any larger j, because the value f n is taken exactly g n times.
-- In key, x -> g x is a bijection from {x <= n : Pos g x = Pos g n} onto {1, ..., g n}:
-- it lands there by the strict drop, is injective by pos_inj for g, and is onto by the
-- monotonicity together with exists_rank for g.

namespace OMAProofMO236203

open OMA.S_mo_236203

theorem pos_lt (u : ℕ → ℕ) (x y : ℕ) (hx : 1 ≤ x) (hxy : x < y) (h : u x = u y) :
    Pos u x < Pos u y := by
  have hsub : (Finset.Icc 1 x).filter (fun z => u z = u x) ⊆
      (Finset.Icc 1 y).filter (fun z => u z = u y) := by
    intro z hz
    rw [Finset.mem_filter, Finset.mem_Icc] at hz ⊢
    exact ⟨⟨hz.1.1, by omega⟩, by rw [hz.2, h]⟩
  show ((Finset.Icc 1 x).filter (fun z => u z = u x)).card <
    ((Finset.Icc 1 y).filter (fun z => u z = u y)).card
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset hsub]
  refine ⟨y, ?_, ?_⟩
  · rw [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by omega, le_refl y⟩, rfl⟩
  · rw [Finset.mem_filter, Finset.mem_Icc]; intro hh; omega

theorem pos_pos (u : ℕ → ℕ) (z : ℕ) (hz : 1 ≤ z) : 1 ≤ Pos u z :=
  Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hz, le_refl z⟩, rfl⟩⟩

theorem pos_le_count (u : ℕ → ℕ) (n z : ℕ) (hzn : z ≤ n) :
    Pos u z ≤ ((Finset.Icc 1 n).filter (fun x => u x = u z)).card := by
  show ((Finset.Icc 1 z).filter (fun w => u w = u z)).card ≤ _
  apply Finset.card_le_card
  intro w hw
  have hw' := Finset.mem_filter.mp hw
  have hw1 := Finset.mem_Icc.mp hw'.1
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hw1.1, by omega⟩, hw'.2⟩

theorem pos_inj (u : ℕ → ℕ) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (huab : u a = u b)
    (hab : Pos u a = Pos u b) : a = b := by
  rcases Nat.lt_trichotomy a b with hlt | heq | hgt
  · have := pos_lt u a b ha hlt huab; omega
  · exact heq
  · have := pos_lt u b a hb hgt huab.symm; omega

theorem exists_rank (u : ℕ → ℕ) (n v j : ℕ) (hj1 : 1 ≤ j)
    (hj : j ≤ ((Finset.Icc 1 n).filter (fun x => u x = v)).card) :
    ∃ z, 1 ≤ z ∧ z ≤ n ∧ u z = v ∧ Pos u z = j := by
  have hmem : ∀ z, z ∈ (Finset.Icc 1 n).filter (fun x => u x = v) ↔ (1 ≤ z ∧ z ≤ n) ∧ u z = v := by
    intro z; rw [Finset.mem_filter, Finset.mem_Icc]
  have himg : ((Finset.Icc 1 n).filter (fun x => u x = v)).image (Pos u) =
      Finset.Icc 1 ((Finset.Icc 1 n).filter (fun x => u x = v)).card := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
      have hz' := (hmem z).mp hz
      rw [Finset.mem_Icc]
      refine ⟨pos_pos u z hz'.1.1, ?_⟩
      have h1 := pos_le_count u n z hz'.1.2
      rw [hz'.2] at h1
      exact h1
    · rw [Finset.card_image_of_injOn, Nat.card_Icc]
      · omega
      · intro a ha b hb hab
        have ha' := (hmem a).mp (Finset.mem_coe.mp ha)
        have hb' := (hmem b).mp (Finset.mem_coe.mp hb)
        exact pos_inj u a b ha'.1.1 hb'.1.1 (by rw [ha'.2, hb'.2]) hab
  have hjm : j ∈ ((Finset.Icc 1 n).filter (fun x => u x = v)).image (Pos u) := by
    rw [himg, Finset.mem_Icc]; exact ⟨hj1, hj⟩
  obtain ⟨z, hz, hzj⟩ := Finset.mem_image.mp hjm
  have hz' := (hmem z).mp hz
  exact ⟨z, hz'.1.1, hz'.1.2, hz'.2, hzj⟩

theorem level_card (f : ℕ → ℕ) (n j : ℕ) (hj1 : 1 ≤ j) :
    ((Finset.Icc 1 n).filter (fun y => Pos f y = j)).card =
    (((Finset.Icc 1 n).image f).filter
      (fun v => j ≤ ((Finset.Icc 1 n).filter (fun x => f x = v)).card)).card := by
  apply Finset.card_bij (fun y _ => f y)
  · intro y hy
    have hy' := Finset.mem_filter.mp hy
    have hy1 := Finset.mem_Icc.mp hy'.1
    show f y ∈ _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_image_of_mem f hy'.1, ?_⟩
    have h1 := pos_le_count f n y hy1.2
    rw [hy'.2] at h1
    exact h1
  · intro a ha b hb hab
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    exact pos_inj f a b (Finset.mem_Icc.mp ha'.1).1 (Finset.mem_Icc.mp hb'.1).1 hab
      (by rw [ha'.2, hb'.2])
  · intro v hv
    have hv' := Finset.mem_filter.mp hv
    obtain ⟨z, hz1, hzn, hzv, hzj⟩ := exists_rank f n v j hj1 hv'.2
    exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hz1, hzn⟩, hzj⟩, hzv⟩

theorem key (f : ℕ → ℕ) (n : ℕ) (hn : 1 ≤ n) : Pos (Pos (Pos f)) n = Pos f n := by
  have hc1 : 1 ≤ Pos f n := pos_pos f n hn
  have hr1 : 1 ≤ Pos (Pos f) n := pos_pos (Pos f) n hn
  have hr : Pos (Pos f) n = ((Finset.Icc 1 n).filter (fun y => Pos f y = Pos f n)).card := rfl
  have hmono : ∀ j, 1 ≤ j → j ≤ Pos f n →
      ((Finset.Icc 1 n).filter (fun y => Pos f y = Pos f n)).card ≤
        ((Finset.Icc 1 n).filter (fun y => Pos f y = j)).card := by
    intro j hj1 hjc
    rw [level_card f n j hj1, level_card f n (Pos f n) hc1]
    apply Finset.card_le_card
    intro v hv
    have hv' := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hv'.1, le_trans hjc hv'.2⟩
  have hstrict : ∀ j, Pos f n < j →
      ((Finset.Icc 1 n).filter (fun y => Pos f y = j)).card <
        ((Finset.Icc 1 n).filter (fun y => Pos f y = Pos f n)).card := by
    intro j hjc
    rw [level_card f n j (by omega), level_card f n (Pos f n) hc1]
    apply Finset.card_lt_card
    have hsub : ((Finset.Icc 1 n).image f).filter
        (fun v => j ≤ ((Finset.Icc 1 n).filter (fun x => f x = v)).card) ⊆
        ((Finset.Icc 1 n).image f).filter
        (fun v => Pos f n ≤ ((Finset.Icc 1 n).filter (fun x => f x = v)).card) := by
      intro v hv
      have hv' := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hv'.1, by omega⟩
    rw [Finset.ssubset_iff_of_subset hsub]
    refine ⟨f n, ?_, ?_⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem f (Finset.mem_Icc.mpr ⟨hn, le_refl n⟩), le_refl _⟩
    · intro hmem
      have h4 : j ≤ Pos f n := (Finset.mem_filter.mp hmem).2
      omega
  have hcard : ((Finset.Icc 1 n).filter (fun x => Pos (Pos f) x = Pos (Pos f) n)).card =
      (Finset.Icc 1 (Pos f n)).card := by
    apply Finset.card_bij (fun x _ => Pos f x)
    · intro x hx
      have hx' := Finset.mem_filter.mp hx
      have hx1 := Finset.mem_Icc.mp hx'.1
      show Pos f x ∈ _
      rw [Finset.mem_Icc]
      refine ⟨pos_pos f x hx1.1, ?_⟩
      by_contra hcon
      have hlt : Pos f n < Pos f x := not_le.mp hcon
      have h1 := hstrict (Pos f x) hlt
      have h2 := pos_le_count (Pos f) n x hx1.2
      have h3 := hx'.2
      rw [hr] at h3
      omega
    · intro a ha b hb hab
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      exact pos_inj (Pos f) a b (Finset.mem_Icc.mp ha'.1).1 (Finset.mem_Icc.mp hb'.1).1 hab
        (by rw [ha'.2, hb'.2])
    · intro j hj
      have hj' := Finset.mem_Icc.mp hj
      have hle := hmono j hj'.1 hj'.2
      obtain ⟨z, hz1, hzn, hzv, hzj⟩ := exists_rank (Pos f) n j (Pos (Pos f) n) hr1 hle
      exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hz1, hzn⟩, hzj⟩, hzv⟩
  show ((Finset.Icc 1 n).filter (fun x => Pos (Pos f) x = Pos (Pos f) n)).card = Pos f n
  rw [hcard, Nat.card_Icc]
  omega

end OMAProofMO236203

theorem OMA.solution : type_of% @OMA.S_mo_236203.main := by
  intro f n hn
  exact OMAProofMO236203.key f n hn
