import Mathlib

namespace OMA.S_oeis_a212958

/-- Interpret a list of digits, most significant first, in the given base. -/
def value (base : ℕ) (digits : List ℕ) : ℕ :=
  digits.foldl (fun a d => base * a + d) 0

/-- The prescribed ratio A221740(p)/A221741(p), before reduction. -/
def numerator (p : ℕ) : ℕ := (p ^ 2 - 1) * (p + 1) ^ p + 1

def denominator (p : ℕ) : ℕ := (p + 1) * (p + 1) ^ p - p ^ 2 - p - 1

/-- Insert a digit at each position of a list. -/
def insertEverywhere (d : ℕ) : List ℕ → List (List ℕ)
  | [] => [[d]]
  | h :: t => (d :: h :: t) :: (insertEverywhere d t).map (h :: ·)

/-- Enumerate every permutation of a list of distinct digits. -/
def permutations : List ℕ → List (List ℕ)
  | [] => [[]]
  | h :: t => (permutations t).flatMap (insertEverywhere h)

/-- Count ordered pairs of permutations as prescribed in the conjecture.
The alphabet is the set of base-`base` digits {0,1,...,base-1}, as in the entry's
base-4 example {0,1,2,3}. (The entry's name prints {0,1,...,n}; base n has no digit n.) -/
def pairCount (base : ℕ) : ℕ :=
  let vals := (permutations (List.range base)).map (value base)
  let p := base - 1
  (vals.flatMap fun x => vals.filter fun y =>
    numerator p * x == denominator p * y).length

/-- The first two written pair-count conjectures. -/
theorem main : ∀ base : ℕ, 2 ≤ base →
    2 ≤ pairCount base ∧ pairCount base = (base - 1).totient + 1 := by
  sorry

end OMA.S_oeis_a212958
