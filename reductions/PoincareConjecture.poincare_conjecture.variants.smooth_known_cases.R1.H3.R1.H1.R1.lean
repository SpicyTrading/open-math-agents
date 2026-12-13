import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1_H3_R1
import Mathlib

/-! # Reduction of step R1.H3.R1.H1 (smooth structures on odd spheres) by dimension

The parent hypothesis asks that every smooth atlas on the topological sphere of dimension
1, 3, 5 or 61 be diffeomorphic to the standard one. The four dimensions have unrelated proofs,
so we split them:

- `H1` (dimension one): `SmoothConjectureFor 1`, the smooth Poincaré conjecture for the circle.
  It is word for word the step `smooth_known_cases.R3.H1.R1.H1`, and it has an elementary proof
  (Gale, Amer. Math. Monthly 94 (1987)) already formalized inside the merged reduction
  `smooth_known_cases.R4`. An atlas on the circle gives a smooth 1-manifold homotopy equivalent
  to the circle by the identity map, so `H1` settles dimension one.
- `H2` (dimension three): Moise and Munkres, every smooth structure on the 3-sphere is standard.
- `H3` (dimension five): Kervaire and Milnor, the group of homotopy 5-spheres is trivial.
- `H4` (dimension sixty-one): Wang and Xu, the group of homotopy 61-spheres is trivial.

`main` dispatches on the dimension.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1_H3_R1_H1_R1

open Metric PoincareConjecture Set
open scoped Manifold ContDiff ContinuousMap

/-- Dimension one: every Hausdorff smooth 1-manifold homotopy equivalent to the circle is
diffeomorphic to it. Same statement as `smooth_known_cases.R3.H1.R1.H1`. -/
def H1 : Prop := SmoothConjectureFor.{0} 1

/-- Dimension three: every smooth atlas on the topological 3-sphere is standard. -/
def H2 : Prop :=
  ∀ n ∈ ({3} : Set ℕ),
    let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
    let standard : ChartedSpace (EuclideanSpace ℝ (Fin n)) S := inferInstance
    ∀ c : ChartedSpace (EuclideanSpace ℝ (Fin n)) S,
      (letI := c; IsManifold (𝓡 n) ∞ S) →
      Nonempty (@Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡 n) (𝓡 n) S _ c S _ standard ∞)

/-- Dimension five: every smooth atlas on the topological 5-sphere is standard. -/
def H3 : Prop :=
  ∀ n ∈ ({5} : Set ℕ),
    let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
    let standard : ChartedSpace (EuclideanSpace ℝ (Fin n)) S := inferInstance
    ∀ c : ChartedSpace (EuclideanSpace ℝ (Fin n)) S,
      (letI := c; IsManifold (𝓡 n) ∞ S) →
      Nonempty (@Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡 n) (𝓡 n) S _ c S _ standard ∞)

/-- Dimension sixty-one: every smooth atlas on the topological 61-sphere is standard. -/
def H4 : Prop :=
  ∀ n ∈ ({61} : Set ℕ),
    let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
    let standard : ChartedSpace (EuclideanSpace ℝ (Fin n)) S := inferInstance
    ∀ c : ChartedSpace (EuclideanSpace ℝ (Fin n)) S,
      (letI := c; IsManifold (𝓡 n) ∞ S) →
      Nonempty (@Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡 n) (𝓡 n) S _ c S _ standard ∞)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 n hn
  have hd : n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 61 := by simpa using hn
  rcases hd with rfl | rfl | rfl | rfl
  · intro S standard c hc
    exact @h1 S _ _ c hc (ContinuousMap.HomotopyEquiv.refl S)
  · exact h2 3 rfl
  · exact h3 5 rfl
  · exact h4 61 rfl

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1_H3_R1_H1_R1
