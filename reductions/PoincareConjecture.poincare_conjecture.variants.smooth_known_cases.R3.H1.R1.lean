import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3
import Mathlib

/-! # Reduction of step R3.H1 (smooth Poincaré in dimensions 1, 2, 3 and 5) by dimension

The parent hypothesis H1 asks for the smooth Poincaré conjecture in dimensions 1, 2, 3 and 5 at
once. The four dimensions have unrelated proofs, so we split them:

- `H1` (dimension one): `SmoothConjectureFor 1`. This has an elementary proof (Gale, Amer. Math.
  Monthly 94 (1987)), already formalized inside the merged reduction `smooth_known_cases.R4`.
- `H2` (dimension two), `H3` (dimension three), `H4` (dimension five): the smooth Poincaré
  conjecture for a simply connected manifold in that dimension (surface classification,
  Perelman, Smale with the vanishing of the group of homotopy 5-spheres). These are word for word
  the hypotheses `H1`, `H2`, `H3` of `smooth_known_cases.R4`, so one proof serves both steps.

`main` dispatches on the dimension. For `n ≥ 2` the manifold is simply connected because it is
homotopy equivalent to the sphere, and the sphere is simply connected; that lemma is copied from
`smooth_known_cases.R4` (where it is credited as adapted from `@dk8827` PR #1958, Apache-2.0).
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3_H1_R1

open Metric Set Filter PoincareConjecture TopologicalSpace Polynomial
open scoped Manifold ContDiff ContinuousMap Topology unitInterval BigOperators

/-- Dimension one: every Hausdorff smooth 1-manifold homotopy equivalent to the circle is
diffeomorphic to it. -/
def H1 : Prop := SmoothConjectureFor.{0} 1

/-- Dimension two, simply connected case (same statement as `smooth_known_cases.R4.H1`). -/
def H2 : Prop :=
  let S := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    [SimplyConnectedSpace M],
    M ≃ₕ S → Nonempty (M ≃ₘ⟮𝓡 2, 𝓡 2⟯ S)

/-- Dimension three, simply connected case (same statement as `smooth_known_cases.R4.H2`). -/
def H3 : Prop :=
  let S := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [SimplyConnectedSpace M],
    M ≃ₕ S → Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ S)

/-- Dimension five, simply connected case (same statement as `smooth_known_cases.R4.H3`). -/
def H4 : Prop :=
  let S := sphere (0 : EuclideanSpace ℝ (Fin 6)) 1
  ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 5)) M] [IsManifold (𝓡 5) ∞ M]
    [SimplyConnectedSpace M],
    M ≃ₕ S → Nonempty (M ≃ₘ⟮𝓡 5, 𝓡 5⟯ S)

section SphereSimplyConnectedGeTwo

lemma sphere_simplyConnected_ge_two {n : ℕ} (hn : 2 ≤ n) :
    SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  classical
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let S := sphere (0 : E) 1
  let i0 : Fin (n + 1) := ⟨0, by omega⟩
  let i1 : Fin (n + 1) := ⟨1, by omega⟩
  let i2 : Fin (n + 1) := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  let radial : E → E := fun y => ‖y‖⁻¹ • y
  have radial_mem : ∀ (y : E), y ≠ 0 → radial y ∈ sphere (0 : E) 1 := by
    intro y hy
    have hn0 : 0 < ‖y‖ := norm_pos_iff.2 hy
    change dist (radial y) 0 = 1
    rw [dist_zero_right, show radial y = ‖y‖⁻¹ • y from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), inv_mul_cancel₀ hn0.ne']
  have radial_fixed : ∀ (x : S), radial (x : E) = x := by
    intro x
    change ‖(x : E)‖⁻¹ • (x : E) = (x : E)
    rw [norm_eq_of_mem_sphere x, inv_one, one_smul]
  have radial_continuous : ContinuousOn radial ({0}ᶜ : Set E) :=
    (continuous_norm.continuousOn.inv₀
      (fun _ hy => norm_ne_zero_iff.2 (by simpa using hy))).smul continuous_id.continuousOn
  have radial_ratio : ∀ (u : E), u ≠ 0 → radial u i2 / radial u i1 = u i2 / u i1 := by
    intro u hu
    change ((‖u‖ : ℝ)⁻¹ * u i2) / ((‖u‖ : ℝ)⁻¹ * u i1) = _
    exact mul_div_mul_left _ _ (inv_ne_zero (norm_ne_zero_iff.2 hu))
  have bernstein_coord : ∀ (k : ℕ) (f : C(I, E)),
      ∃ P : ℝ[X], ∀ t : I, P.eval (t : ℝ) = bernsteinApproximation k f t i0 := by
    intro k f
    let l : E →L[ℝ] ℝ := EuclideanSpace.proj i0
    refine ⟨∑ j : Fin (k + 1), C (l (f (bernstein.z j))) * bernsteinPolynomial ℝ k j, fun t => ?_⟩
    change _ = l (bernsteinApproximation k f t)
    rw [bernsteinApproximation.apply, map_sum, Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro j _
    simp [bernstein, Polynomial.toContinuousMapOn, Polynomial.toContinuousMap, mul_comm]
  have omits_point : ∀ (g : C(I, E)), (∀ t, g t ≠ 0) → ∀ (P : ℝ[X]),
      (∀ t : I, P.eval (t : ℝ) = g t i0) → ∃ y : S, ∀ t : I, radial (g t) ≠ (y : E) := by
    intro g hg_ne P hP
    by_cases h : P = 0
    · let w : E := WithLp.toLp 2 (fun i => if i = i0 then 1 else 0)
      have hw0 : w i0 = 1 := by simp [w]
      have hw : w ≠ 0 := by
        intro he
        have h0 := congrArg (fun x : E => x i0) he
        simp only [hw0] at h0
        norm_num at h0
      refine ⟨⟨radial w, radial_mem w hw⟩, fun t he => ?_⟩
      have h0 : g t i0 = 0 := by simp [← hP t, h]
      have he0 := congrArg (fun x : E => x i0) he
      change ‖g t‖⁻¹ * g t i0 = ‖w‖⁻¹ * w i0 at he0
      have hp : 0 < (‖w‖ : ℝ)⁻¹ := inv_pos.2 (norm_pos_iff.2 hw)
      rw [h0, mul_zero, hw0, mul_one] at he0
      exact hp.ne' he0.symm
    · have ht : Set.Finite {t : I | P.eval (t : ℝ) = 0} :=
        (Polynomial.finite_setOfPred_isRoot h).preimage Subtype.val_injective.injOn
      let ratio (t : I) := g t i2 / g t i1
      obtain ⟨r, hr⟩ := (ht.image ratio).exists_notMem
      let w : E := WithLp.toLp 2 (fun i => if i = i1 then 1 else if i = i2 then r else 0)
      have hw0 : w i0 = 0 := by simp [w, h01, h02]
      have hw1 : w i1 = 1 := by simp [w]
      have hw2 : w i2 = r := by simp [w, h12.symm]
      have hw : w ≠ 0 := by
        intro he
        have h1 := congrArg (fun x : E => x i1) he
        simp only [hw1] at h1
        norm_num at h1
      refine ⟨⟨radial w, radial_mem w hw⟩, fun t he => ?_⟩
      have he0 := congrArg (fun x : E => x i0) he
      change ‖g t‖⁻¹ * g t i0 = ‖w‖⁻¹ * w i0 at he0
      have ht0 : P.eval (t : ℝ) = 0 := by
        rw [hP]
        rw [hw0, mul_zero] at he0
        exact (mul_eq_zero.1 he0).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 (hg_ne t)))
      have heR := congrArg (fun x : E => x i2 / x i1) he
      simp only at heR
      rw [radial_ratio _ (hg_ne t), radial_ratio w hw, hw1, hw2] at heR
      change ratio t = r / 1 at heR
      exact hr ⟨t, ht0, by simpa using heR⟩
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_cast; omega) (0 : E) zero_le_one), ?_⟩
  intro x p
  let f : C(I, E) := ⟨fun t => (p t : E), continuous_subtype_val.comp p.continuous⟩
  have hnear : ∀ᶠ k in atTop, dist (bernsteinApproximation k f) f < 1 :=
    (Metric.tendsto_nhds.1 (bernsteinApproximation_uniform f)) 1 zero_lt_one
  obtain ⟨m', hm⟩ := eventually_atTop.1 hnear
  let k := m' + 1
  let g := bernsteinApproximation k f
  have hclose (t : I) : dist (g t) (f t) < 1 :=
    (ContinuousMap.dist_apply_le_dist t).trans_lt (hm k (Nat.le_succ m'))
  have g_zero : g 0 = (x : E) := by simp [g, f, p.source]
  have g_one : g 1 = (x : E) := by
    rw [show g 1 = f 1 from bernsteinApproximation.apply_one (by simp [k]) f]
    exact congrArg Subtype.val p.target
  let B (u : I × I) : E := f u.2 + (u.1 : ℝ) • (g u.2 - f u.2)
  have B_cont : Continuous B := by unfold B; fun_prop
  have B_ne (u : I × I) : B u ≠ 0 := by
    intro h
    have hneg : (u.1 : ℝ) • (g u.2 - f u.2) = -(f u.2) := eq_neg_of_add_eq_zero_right h
    have hnorm : ‖(u.1 : ℝ) • (g u.2 - f u.2)‖ = 1 := by
      rw [hneg, norm_neg]; exact norm_eq_of_mem_sphere (p u.2)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg u.1.2.1, ← dist_eq_norm] at hnorm
    nlinarith [u.1.2.2, dist_nonneg (x := g u.2) (y := f u.2), hclose u.2]
  have g_ne (t : I) : g t ≠ 0 := by simpa [B] using B_ne (1, t)
  have g_radial_cont : Continuous (fun t => radial (g t)) :=
    radial_continuous.comp_continuous g.continuous (fun t => by simpa using g_ne t)
  let q : Path x x :=
    { toFun := fun t => ⟨radial (g t), radial_mem _ (g_ne t)⟩
      continuous_toFun := g_radial_cont.subtype_mk _
      source' := Subtype.ext (by simpa [g_zero] using radial_fixed x)
      target' := Subtype.ext (by simpa [g_one] using radial_fixed x) }
  have B_radial_cont : Continuous (fun u => radial (B u)) :=
    radial_continuous.comp_continuous B_cont (fun u => by simpa using B_ne u)
  have hpq : p.Homotopic q := ⟨{
    toFun := fun u => ⟨radial (B u), radial_mem _ (B_ne u)⟩
    continuous_toFun := B_radial_cont.subtype_mk _
    map_zero_left := fun t => Subtype.ext (by simpa [B, f] using radial_fixed (p t))
    map_one_left := fun t => Subtype.ext (by simp [B, q])
    prop' := fun t u hu => by
      rcases (show u = 0 ∨ u = 1 by simpa using hu) with rfl | rfl
      · apply Subtype.ext; simp [B, f, g_zero, p.source, radial_fixed x]
      · apply Subtype.ext; simp [B, f, g_one, p.target, radial_fixed x] }⟩
  obtain ⟨P, hP⟩ := bernstein_coord k f
  obtain ⟨y, hy⟩ := omits_point g g_ne P hP
  have hy_sub : ∀ t : I, q t ≠ y := fun t he => hy t (congrArg Subtype.val he)
  -- Punctured sphere is homeomorphic to (ℝ ∙ y)ᗮ via stereographic, hence contractible -> simply connected!
  have hPunctSC : SimplyConnectedSpace ↥(({y} : Set S)ᶜ) := by
    let est := stereographic (norm_eq_of_mem_sphere y)
    have hs : est.source = ({y} : Set S)ᶜ := stereographic_source (norm_eq_of_mem_sphere y)
    have ht : est.target = Set.univ := stereographic_target (norm_eq_of_mem_sphere y)
    let h := (Homeomorph.setCongr hs.symm).trans
      (est.toHomeomorphSourceTarget.trans
        ((Homeomorph.setCongr ht).trans (Homeomorph.Set.univ _)))
    have : SimplyConnectedSpace ↥((ℝ ∙ (y : E))ᗮ) := SimplyConnectedSpace.ofContractible _
    exact h.toHomotopyEquiv.simplyConnectedSpace
  let x' : ↥(({y} : Set S)ᶜ) := ⟨x, by simpa [q.source] using hy_sub 0⟩
  have hmem (t : I) : q t ∈ ({y} : Set S)ᶜ := by simpa using hy_sub t
  let q' : Path x' x' :=
    { toFun := fun t => ⟨q t, hmem t⟩
      continuous_toFun := q.continuous.subtype_mk hmem
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic q' (Path.refl x')
  let incl : C(↥(({y} : Set S)ᶜ), S) := ⟨Subtype.val, continuous_subtype_val⟩
  have hq : q'.map incl.continuous = q := by ext t; rfl
  have hr : (Path.refl x').map incl.continuous = Path.refl x := by ext t; rfl
  refine hpq.trans ⟨?_⟩
  simpa only [hq, hr] using H.map incl

end SphereSimplyConnectedGeTwo

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3.H1 := by
  intro h1 h2 h3 h4 n hn
  have hd : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 5 := by simpa using hn
  rcases hd with rfl | rfl | rfl | rfl
  · exact h1
  · intro M _ _ _ _ e
    have := sphere_simplyConnected_ge_two (n := 2) le_rfl
    have : SimplyConnectedSpace M := e.simplyConnectedSpace
    exact h2 M e
  · intro M _ _ _ _ e
    have := sphere_simplyConnected_ge_two (n := 3) (by norm_num)
    have : SimplyConnectedSpace M := e.simplyConnectedSpace
    exact h3 M e
  · intro M _ _ _ _ e
    have := sphere_simplyConnected_ge_two (n := 5) (by norm_num)
    have : SimplyConnectedSpace M := e.simplyConnectedSpace
    exact h4 M e

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3_H1_R1
