import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1_H2_R1

/-! # Reduction of step R1.H2.R1.H1 (recognition in dimensions one and two) by dimension

The parent hypothesis H1 asks for topological recognition of the sphere for compact smooth
manifolds of dimension one and of dimension two at once. The two dimensions have unrelated
proofs, so we split them:

- `H1` (dimension one): every compact connected Hausdorff topological 1-manifold is
  homeomorphic to the circle. This is stated without the homotopy-equivalence hypothesis and
  without a smooth structure or second countability, so it is stronger than the dimension-one
  case of the parent; the classical proof covers the manifold by finitely many open arcs and
  merges overlapping arcs (two overlapping arcs make an arc or the whole circle).
- `H2` (dimension two): the parent statement for `n = 2`, a compact smooth surface homotopy
  equivalent to the 2-sphere is homeomorphic to it (Rado triangulation and the classification
  of surfaces).

`main` is a case dispatch on the dimension.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1_H2_R1_H1_R1

open Metric PoincareConjecture Set TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

/-- Dimension one: a compact connected nonempty Hausdorff space locally homeomorphic to the line
is homeomorphic to the circle. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    [ConnectedSpace M] [Nonempty M] [CompactSpace M],
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)

/-- Dimension two: a compact smooth surface homotopy equivalent to the 2-sphere is homeomorphic
to it. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    [PathConnectedSpace M] [CompactSpace M] [SecondCountableTopology M],
    M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1_H2_R1.H1 := by
  intro h1 h2 n hn M top haus charts smooth path compact countable S hequiv
  have hd : n = 1 ∨ n = 2 := by simpa using hn
  rcases hd with rfl | rfl
  · exact h1 M
  · exact h2 M hequiv

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1_H2_R1_H1_R1
