import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1_H2_R1_H1_R1
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Homeomorph.Lemmas

/-!
Every compact connected nonempty Hausdorff space with charts to `EuclideanSpace ℝ (Fin 1)` is
homeomorphic to the unit circle of the Euclidean plane: the `H1` step of the reduction
`PoincareConjecture.poincare_conjecture.variants.smooth_known_cases.R1.H2.R1.H1.R1`.

An arc is a continuous injective map `ℝ → M`; it is automatically open (a continuous injective
real function on an interval is strictly monotone), and every point lies on one (a chart composed
with `arctan`). The key lemma `merge`: two overlapping arcs make one arc, or the whole space is a
circle. Its proof follows one arc to the first point where it leaves the other; there the
transition function is unbounded (a bounded one would put that point in the closed image of a
compact interval), so the second arc is entered all the way to one of its ends, and by symmetry
the same happens at the other end. If the first arc re-enters the second arc beyond that point,
the two arcs close up into a loop `[0, 1] → M` that is injective on `[0, 1)` and has open and
closed image, giving a continuous bijection from `ℝ / ℤ` onto `M`; otherwise the two arcs glue
into one arc. Compactness gives a finite cover by arcs, and merging an arc with one that meets
its closure lowers the number of arcs until a circle appears.
-/

open Set Function Topology Filter

namespace OMACircleOne

variable {M : Type*} [TopologicalSpace M]

/-- A continuous injective real function on an interval cannot take values on both sides of its
value at a point that is on one side of the two arguments. -/
theorem no_cross {φ : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hc : ContinuousOn φ I)
    (hinj : InjOn φ I) {x₀ x₁ x₂ : ℝ} (h0 : x₀ ∈ I) (h1 : x₁ ∈ I) (h2 : x₂ ∈ I)
    (hside : (x₀ < x₁ ∧ x₀ < x₂) ∨ (x₁ < x₀ ∧ x₂ < x₀))
    (hv1 : φ x₁ < φ x₀) (hv2 : φ x₀ < φ x₂) : False := by
  have hsub : uIcc x₁ x₂ ⊆ I := hI.uIcc_subset h1 h2
  obtain ⟨x, hx, hφx⟩ := intermediate_value_uIcc (hc.mono hsub)
    (show φ x₀ ∈ uIcc (φ x₁) (φ x₂) from mem_uIcc.2 (Or.inl ⟨hv1.le, hv2.le⟩))
  have hxx : x = x₀ := hinj (hsub hx) h0 hφx
  rw [hxx] at hx
  rcases mem_uIcc.1 hx with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    rcases hside with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩ <;> linarith

omit [TopologicalSpace M] in
theorem range_neg_comp (e : ℝ → M) : range (fun s => e (-s)) = range e := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨-s, rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨-s, by simp⟩

variable (hch : ∀ p : M, ∃ c : OpenPartialHomeomorph M ℝ, p ∈ c.source)
include hch

/-- A continuous injective map from the line into a space with charts to the line is open. -/
theorem isOpenMap_of_injective {g : ℝ → M} (hg : Continuous g) (hi : Injective g) :
    IsOpenMap g := by
  intro O hO
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hxO, rfl⟩
  obtain ⟨c, hc⟩ := hch (g x)
  have hS : g ⁻¹' c.source ∩ O ∈ 𝓝 x :=
    inter_mem (hg.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hc)) (hO.mem_nhds hxO)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hS
  have hδ : 0 < ε / 2 := by positivity
  have hIcc : Icc (x - ε / 2) (x + ε / 2) ⊆ g ⁻¹' c.source ∩ O := by
    intro y hy
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  set k : ℝ → ℝ := fun y => c (g y) with hk
  have hkc : ContinuousOn k (Icc (x - ε / 2) (x + ε / 2)) :=
    c.continuousOn.comp hg.continuousOn (fun y hy => (hIcc hy).1)
  have hki : InjOn k (Icc (x - ε / 2) (x + ε / 2)) := by
    intro y hy z hz hyz
    exact hi (c.injOn (hIcc hy).1 (hIcc hz).1 hyz)
  have hxI : x ∈ Icc (x - ε / 2) (x + ε / 2) := ⟨by linarith, by linarith⟩
  have hlo : x - ε / 2 ∈ Icc (x - ε / 2) (x + ε / 2) := ⟨le_rfl, by linarith⟩
  have hhi : x + ε / 2 ∈ Icc (x - ε / 2) (x + ε / 2) := ⟨by linarith, le_rfl⟩
  have hle : x - ε / 2 ≤ x + ε / 2 := by linarith
  have hN : k '' Icc (x - ε / 2) (x + ε / 2) ∈ 𝓝 (k x) := by
    have hsub : uIcc (k (x - ε / 2)) (k (x + ε / 2)) ⊆ k '' Icc (x - ε / 2) (x + ε / 2) := by
      have := intermediate_value_uIcc (a := x - ε / 2) (b := x + ε / 2) (f := k)
        (by rwa [uIcc_of_le hle])
      rwa [uIcc_of_le hle] at this
    apply mem_of_superset _ hsub
    rcases hkc.strictMonoOn_of_injOn_Icc' hle hki with hm | hm
    · have h1 := hm hlo hxI (by linarith)
      have h2 := hm hxI hhi (by linarith)
      rw [uIcc_of_le (h1.trans h2).le]
      exact Icc_mem_nhds h1 h2
    · have h1 := hm hlo hxI (by linarith)
      have h2 := hm hxI hhi (by linarith)
      rw [uIcc_of_ge (h2.trans h1).le]
      exact Icc_mem_nhds h2 h1
  have hpre : c ⁻¹' (k '' Icc (x - ε / 2) (x + ε / 2)) ∩ c.source ∈ 𝓝 (g x) :=
    inter_mem ((c.continuousAt hc).preimage_mem_nhds hN) (c.open_source.mem_nhds hc)
  apply mem_of_superset hpre
  rintro z ⟨⟨y, hy, hyz⟩, hz⟩
  exact ⟨y, (hIcc hy).2, c.injOn (hIcc hy).1 hz hyz⟩

/-- Every point lies on a continuous injective image of the line. -/
theorem exists_arc (p : M) : ∃ e : ℝ → M, Continuous e ∧ Injective e ∧ p ∈ range e := by
  obtain ⟨c, hc⟩ := hch p
  have hT : c.target ∈ 𝓝 (c p) := c.open_target.mem_nhds (c.map_source hc)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hT
  set σ : ℝ → ℝ := fun u => c p + r / 2 * Real.arctan u with hσ
  have hσT : ∀ u, σ u ∈ c.target := by
    intro u
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    have habs : |Real.arctan u| < 2 := abs_lt.2
      ⟨by linarith [Real.pi_le_four, Real.neg_pi_div_two_lt_arctan u],
       by linarith [Real.pi_le_four, Real.arctan_lt_pi_div_two u]⟩
    have hsub : σ u - c p = r / 2 * Real.arctan u := by simp [hσ]
    rw [hsub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < r / 2)]
    nlinarith [abs_nonneg (Real.arctan u)]
  have hσc : Continuous σ := by
    simp only [hσ]; fun_prop
  refine ⟨fun u => c.symm (σ u), c.continuousOn_symm.comp_continuous hσc hσT, ?_, ⟨0, ?_⟩⟩
  · intro u v huv
    have h1 : σ u = σ v := by
      have := congrArg c huv
      simp only at this
      rwa [c.right_inv (hσT u), c.right_inv (hσT v)] at this
    simp only [hσ, add_right_inj] at h1
    have h2 : Real.arctan u = Real.arctan v :=
      mul_left_cancel₀ (by positivity : (r / 2 : ℝ) ≠ 0) h1
    exact Real.arctan_strictMono.injective h2
  · simp only [hσ, Real.arctan_zero, mul_zero, add_zero]
    exact c.left_inv hc

/-- The transition function from one arc to another, continuous where it is defined. -/
theorem exists_transition {e f : ℝ → M} (he : Continuous e) (hf : Continuous f)
    (hfi : Injective f) :
    ∃ h : ℝ → ℝ, ContinuousOn h (e ⁻¹' range f) ∧ (∀ s t, e s = f t → h s = t) := by
  have hemb : IsOpenEmbedding f :=
    .of_continuous_injective_isOpenMap hf hfi (isOpenMap_of_injective hch hf hfi)
  refine ⟨fun s => (hemb.toOpenPartialHomeomorph f).symm (e s), ?_, ?_⟩
  · refine (hemb.toOpenPartialHomeomorph f).continuousOn_symm.comp he.continuousOn ?_
    intro s hs
    simpa using hs
  · intro s t hst
    show (hemb.toOpenPartialHomeomorph f).symm (e s) = t
    rw [hst]
    exact hemb.toOpenPartialHomeomorph_left_inv f

/-- At an end of a piece of one arc that lies in a second arc but whose end point does not, the
second arc is entered all the way to one of its ends. -/
theorem end_lemma [T2Space M] {e f : ℝ → M} (he : Continuous e) (hf : Continuous f)
    (hfi : Injective f) {I : Set ℝ} (hI : I.OrdConnected) (hIA : ∀ s ∈ I, e s ∈ range f)
    {β : ℝ} (hβ : β ∈ closure I) (hβA : e β ∉ range f) {s₀ t₀ : ℝ} (hs₀ : s₀ ∈ I)
    (h0 : e s₀ = f t₀) :
    (∀ t, t₀ ≤ t → ∃ s ∈ I, e s = f t) ∨ (∀ t, t ≤ t₀ → ∃ s ∈ I, e s = f t) := by
  obtain ⟨h, hhc, hhf⟩ := exists_transition hch he hf hfi
  have hfh : ∀ s, e s ∈ range f → f (h s) = e s := by
    rintro s ⟨t, ht⟩
    rw [hhf s t ht.symm, ht]
  have hK : (h '' I).OrdConnected :=
    isPreconnected_iff_ordConnected.1 (hI.isPreconnected.image h (hhc.mono fun s hs => hIA s hs))
  have ht₀ : t₀ ∈ h '' I := ⟨s₀, hs₀, hhf _ _ h0⟩
  have hunb : ¬ BddAbove (h '' I) ∨ ¬ BddBelow (h '' I) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨b, hb⟩, ⟨a, ha⟩⟩ := hcon
    have hsub : MapsTo e I (f '' Icc a b) := fun s hs =>
      ⟨h s, ⟨ha ⟨s, hs, rfl⟩, hb ⟨s, hs, rfl⟩⟩, hfh s (hIA s hs)⟩
    have hcl : IsClosed (f '' Icc a b) := (isCompact_Icc.image hf).isClosed
    have hmem := map_mem_closure he hβ hsub
    rw [hcl.closure_eq] at hmem
    obtain ⟨t, -, ht⟩ := hmem
    exact hβA ⟨t, ht⟩
  rcases hunb with hu | hu
  · left
    intro t ht
    rw [not_bddAbove_iff] at hu
    obtain ⟨y, hyK, hty⟩ := hu t
    obtain ⟨s, hs, hst⟩ := hK.out ht₀ hyK ⟨ht, hty.le⟩
    exact ⟨s, hs, by rw [← hst, hfh s (hIA s hs)]⟩
  · right
    intro t ht
    rw [not_bddBelow_iff] at hu
    obtain ⟨y, hyK, hty⟩ := hu t
    obtain ⟨s, hs, hst⟩ := hK.out hyK ht₀ ⟨hty.le, ht⟩
    exact ⟨s, hs, by rw [← hst, hfh s (hIA s hs)]⟩

/-- The core of the merging argument, after normalising orientations. -/
theorem merge_core [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {e f : ℝ → M} (he : Continuous e) (hei : Injective e) (hf : Continuous f) (hfi : Injective f)
    {s₀ t₀ β : ℝ} (h0 : e s₀ = f t₀) (hsβ : s₀ < β) (hIco : ∀ s ∈ Ico s₀ β, e s ∈ range f)
    (hβ : e β ∉ range f) (H₁ : ∀ t, t₀ ≤ t → ∃ s ∈ Ico s₀ β, e s = f t)
    (hB : ∃ t, f t ∉ range e) :
    (∃ g : ℝ → M, Continuous g ∧ Injective g ∧ range g = range e ∪ range f) ∨
      Nonempty (AddCircle (1 : ℝ) ≃ₜ M) := by
  obtain ⟨h, hhc, hhf⟩ := exists_transition hch he hf hfi
  obtain ⟨k, hkc, hkf⟩ := exists_transition hch hf he hei
  have hfh : ∀ s, e s ∈ range f → f (h s) = e s := by
    rintro s ⟨t, ht⟩
    rw [hhf s t ht.symm, ht]
  have hek : ∀ t, f t ∈ range e → e (k t) = f t := by
    rintro t ⟨s, hs⟩
    rw [hkf t s hs.symm, hs]
  have hheq : ∀ {I : Set ℝ}, (∀ s ∈ I, e s ∈ range f) → InjOn h I := by
    intro I hI s hs s' hs' hss
    apply hei
    rw [← hfh s (hI s hs), ← hfh s' (hI s' hs'), hss]
  have hkeq : ∀ {J : Set ℝ}, (∀ t ∈ J, f t ∈ range e) → InjOn k J := by
    intro J hJ t ht t' ht' htt
    apply hfi
    rw [← hek t (hJ t ht), ← hek t' (hJ t' ht'), htt]
  have heo := isOpenMap_of_injective hch he hei
  have hfo := isOpenMap_of_injective hch hf hfi
  -- along `[s₀, β)` the second arc is entered above `t₀`
  have mono₁ : ∀ s ∈ Ico s₀ β, ∀ t, e s = f t → t₀ ≤ t := by
    intro s hs t hst
    by_contra hlt
    push Not at hlt
    have hne : s ≠ s₀ := by
      rintro rfl
      have := hfi (h0.symm.trans hst)
      linarith
    obtain ⟨s'', hs'', hs''e⟩ := H₁ (t₀ + 1) (by linarith)
    have hne'' : s'' ≠ s₀ := by
      rintro rfl
      have := hfi (h0.symm.trans hs''e)
      linarith
    refine no_cross (φ := h) (I := Ico s₀ β) ordConnected_Ico (hhc.mono fun s hs => hIco s hs)
      (hheq hIco) (x₀ := s₀) (x₁ := s) (x₂ := s'') ⟨le_rfl, hsβ⟩ hs hs''
      (Or.inl ⟨lt_of_le_of_ne hs.1 (Ne.symm hne), lt_of_le_of_ne hs''.1 (Ne.symm hne'')⟩) ?_ ?_
    · rw [hhf _ _ hst, hhf _ _ h0]
      exact hlt
    · rw [hhf _ _ h0, hhf _ _ hs''e]
      linarith
  -- the other end `γ` of the piece of the second arc through `t₀`
  obtain ⟨t', ht'⟩ := hB
  have ht't₀ : t' < t₀ := by
    by_contra hle
    push Not at hle
    obtain ⟨s, -, hs⟩ := H₁ t' hle
    exact ht' ⟨s, hs⟩
  set C : Set ℝ := {t | t ≤ t₀ ∧ f t ∉ range e} with hC
  have hCcl : IsClosed C :=
    (isClosed_le continuous_id continuous_const).inter (heo.isOpen_range.isClosed_compl.preimage hf)
  have hCne : C.Nonempty := ⟨t', ht't₀.le, ht'⟩
  have hCbdd : BddAbove C := ⟨t₀, fun t ht => ht.1⟩
  set γ := sSup C with hγ
  have hγC : γ ∈ C := hCcl.csSup_mem hCne hCbdd
  have hγt₀ : γ < t₀ := lt_of_le_of_ne hγC.1 (fun heq => hγC.2 ⟨s₀, by rw [heq]; exact h0⟩)
  have hIoc : ∀ t ∈ Ioc γ t₀, f t ∈ range e := by
    intro t ht
    by_contra hn
    exact absurd (le_csSup hCbdd ⟨ht.2, hn⟩) (not_le.2 ht.1)
  have hγcl : γ ∈ closure (Ioc γ t₀) := by
    rw [closure_Ioc hγt₀.ne]
    exact ⟨le_rfl, hγt₀.le⟩
  have H₂ : ∀ s, s ≤ s₀ → ∃ t ∈ Ioc γ t₀, f t = e s := by
    rcases end_lemma hch hf he hei ordConnected_Ioc hIoc hγcl hγC.2 ⟨hγt₀, le_rfl⟩ h0.symm with
      hl | hr
    · exfalso
      obtain ⟨t, -, ht⟩ := hl β hsβ.le
      exact hβ ⟨t, ht⟩
    · exact hr
  have mono₂ : ∀ t ∈ Ioc γ t₀, ∀ s, f t = e s → s ≤ s₀ := by
    intro t ht s hts
    by_contra hlt
    push Not at hlt
    have hne : t ≠ t₀ := by
      rintro rfl
      have := hei (hts.symm.trans h0.symm)
      linarith
    obtain ⟨t'', ht'', ht''e⟩ := H₂ (s₀ - 1) (by linarith)
    have hne'' : t'' ≠ t₀ := by
      rintro rfl
      have := hei (ht''e.symm.trans h0.symm)
      linarith
    refine no_cross (φ := k) (I := Ioc γ t₀) ordConnected_Ioc (hkc.mono fun t ht => hIoc t ht)
      (hkeq hIoc) (x₀ := t₀) (x₁ := t'') (x₂ := t) ⟨hγt₀, le_rfl⟩ ht'' ht
      (Or.inr ⟨lt_of_le_of_ne ht''.2 hne'', lt_of_le_of_ne ht.2 hne⟩) ?_ ?_
    · rw [hkf _ _ ht''e, hkf _ _ h0.symm]
      linarith
    · rw [hkf _ _ h0.symm, hkf _ _ hts]
      exact hlt
  by_cases hcirc : ∃ s₂, β < s₂ ∧ e s₂ ∈ range f
  · ------------------------------------------------------------------
    -- the two arcs close up into a circle
    right
    obtain ⟨s₂, hβs₂, hs₂A⟩ := hcirc
    have Lb : ∀ s t, β < s → e s = f t → ∀ t', t' ≤ t →
        ∃ s', β < s' ∧ s' ≤ s ∧ e s' = f t' := by
      intro s t hβs hst t'' ht''
      set D : Set ℝ := {x | β ≤ x ∧ x ≤ s ∧ e x ∉ range f} with hD
      have hDcl : IsClosed D :=
        (isClosed_le continuous_const continuous_id).inter
          ((isClosed_le continuous_id continuous_const).inter
            (hfo.isOpen_range.isClosed_compl.preimage he))
      have hDne : D.Nonempty := ⟨β, le_rfl, hβs.le, hβ⟩
      have hDbdd : BddAbove D := ⟨s, fun x hx => hx.2.1⟩
      set α := sSup D with hα
      have hαD : α ∈ D := hDcl.csSup_mem hDne hDbdd
      have hαs : α < s :=
        lt_of_le_of_ne hαD.2.1 (fun heq => hαD.2.2 (by rw [heq]; exact ⟨t, hst.symm⟩))
      have hIocA : ∀ x ∈ Ioc α s, e x ∈ range f := by
        intro x hx
        by_contra hn
        exact absurd (le_csSup hDbdd ⟨hαD.1.trans hx.1.le, hx.2, hn⟩) (not_le.2 hx.1)
      have hαcl : α ∈ closure (Ioc α s) := by
        rw [closure_Ioc hαs.ne]
        exact ⟨le_rfl, hαs.le⟩
      rcases end_lemma hch he hf hfi ordConnected_Ioc hIocA hαcl hαD.2.2 ⟨hαs, le_rfl⟩ hst with
        hl | hr
      · exfalso
        obtain ⟨x, hx, hxe⟩ := hl (max t t₀) (le_max_left _ _)
        obtain ⟨x', hx', hx'e⟩ := H₁ (max t t₀) (le_max_right _ _)
        have := hei (hxe.trans hx'e.symm)
        linarith [hx.1, hx'.2, hαD.1]
      · obtain ⟨x, hx, hxe⟩ := hr t'' ht''
        exact ⟨x, by linarith [hx.1, hαD.1], hx.2, hxe⟩
    obtain ⟨t₂, ht₂⟩ := hs₂A
    have hs₀s₂ : s₀ < s₂ := hsβ.trans hβs₂
    have ht₂γ : t₂ < γ := by
      rcases lt_trichotomy t₂ γ with h1 | h1 | h1
      · exact h1
      · exact absurd ⟨s₂, by rw [← h1, ht₂]⟩ hγC.2
      · by_cases h2 : t₂ ≤ t₀
        · have := mono₂ t₂ ⟨h1, h2⟩ s₂ ht₂
          linarith
        · push Not at h2
          obtain ⟨x, hx, hxe⟩ := H₁ t₂ h2.le
          have := hei (hxe.trans ht₂)
          linarith [hx.2]
    have ht₂t₀ : t₂ < t₀ := ht₂γ.trans hγt₀
    have cross : ∀ s t, s₀ ≤ s → s ≤ s₂ → t₂ < t → t < t₀ → e s ≠ f t := by
      intro s t hs1 hs2 ht1 ht2 hst
      rcases lt_trichotomy s β with h1 | h1 | h1
      · have := mono₁ s ⟨hs1, h1⟩ t hst
        linarith
      · exact hβ ⟨t, by rw [← h1]; exact hst.symm⟩
      · obtain ⟨x, hx1, hx2, hxe⟩ := Lb s t h1 hst t₂ ht1.le
        have hx : x = s₂ := hei (hxe.trans ht₂)
        have hs : s = s₂ := by linarith
        rw [hs] at hst
        have := hfi (hst.symm.trans ht₂.symm)
        linarith
    have hd : 0 < s₂ - s₀ := by linarith
    have hd' : 0 < t₀ - t₂ := by linarith
    set φ : ℝ → M := fun u => if u ≤ 1 / 2 then e (s₀ + 2 * u * (s₂ - s₀))
      else f (t₂ + (2 * u - 1) * (t₀ - t₂)) with hφ
    have hφc : Continuous φ := by
      refine Continuous.if_le (f := fun u => u) (g := fun _ => (1 / 2 : ℝ))
        (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
      intro u hu
      have hu' : u = 1 / 2 := hu
      rw [hu']
      have e1 : s₀ + 2 * (1 / 2 : ℝ) * (s₂ - s₀) = s₂ := by ring
      have e2 : t₂ + (2 * (1 / 2 : ℝ) - 1) * (t₀ - t₂) = t₂ := by ring
      rw [e1, e2, ht₂]
    have hφL : ∀ u, u ≤ 1 / 2 → φ u = e (s₀ + 2 * u * (s₂ - s₀)) := fun u hu => if_pos hu
    have hφR : ∀ u, ¬ u ≤ 1 / 2 → φ u = f (t₂ + (2 * u - 1) * (t₀ - t₂)) := fun u hu => if_neg hu
    have hφ0 : φ 0 = e s₀ := by
      rw [hφL 0 (by norm_num)]
      congr 1
      ring
    have hφ1 : φ 1 = f t₀ := by
      rw [hφR 1 (by norm_num)]
      congr 1
      ring
    have hφinj : InjOn φ (Ico 0 1) := by
      intro u hu v hv huv
      by_cases h1 : u ≤ 1 / 2 <;> by_cases h2 : v ≤ 1 / 2
      · rw [hφL u h1, hφL v h2] at huv
        have key : (u - v) * (s₂ - s₀) = 0 := by linear_combination (hei huv) / 2
        rcases mul_eq_zero.1 key with h | h <;> linarith
      · exfalso
        rw [hφL u h1, hφR v h2] at huv
        push Not at h2
        refine cross _ _ ?_ ?_ ?_ ?_ huv
        · nlinarith [hu.1]
        · nlinarith
        · nlinarith
        · nlinarith [hv.2]
      · exfalso
        rw [hφR u h1, hφL v h2] at huv
        push Not at h1
        refine cross _ _ ?_ ?_ ?_ ?_ huv.symm
        · nlinarith [hv.1]
        · nlinarith
        · nlinarith
        · nlinarith [hu.2]
      · rw [hφR u h1, hφR v h2] at huv
        have key : (u - v) * (t₀ - t₂) = 0 := by linear_combination (hfi huv) / 2
        rcases mul_eq_zero.1 key with h | h <;> linarith
    have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    set Ψ : AddCircle (1 : ℝ) → M := AddCircle.liftIco 1 0 φ with hΨdef
    have hΨc : Continuous Ψ :=
      AddCircle.liftIco_continuous (by rw [zero_add, hφ0, hφ1, h0]) hφc.continuousOn
    have hΨ : ∀ u ∈ Ico (0 : ℝ) 1, Ψ (u : AddCircle (1 : ℝ)) = φ u := fun u hu =>
      AddCircle.liftIco_coe_apply (by rwa [zero_add])
    have hrep : ∀ y : AddCircle (1 : ℝ), ∃ u ∈ Ico (0 : ℝ) 1, (u : AddCircle (1 : ℝ)) = y :=
      fun y => ⟨AddCircle.equivIco 1 0 y, by simpa using (AddCircle.equivIco 1 0 y).2,
        AddCircle.coe_equivIco⟩
    have hΨi : Injective Ψ := by
      intro x y hxy
      obtain ⟨u, hu, rfl⟩ := hrep x
      obtain ⟨v, hv, rfl⟩ := hrep y
      rw [hΨ u hu, hΨ v hv] at hxy
      rw [hφinj hu hv hxy]
    have hRe : ∀ s ∈ Icc s₀ s₂, ∃ u ∈ Icc (0 : ℝ) 1, φ u = e s := by
      intro s hs
      have hu : (s - s₀) / (2 * (s₂ - s₀)) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [hs.2]
      have hu0 : 0 ≤ (s - s₀) / (2 * (s₂ - s₀)) := div_nonneg (by linarith [hs.1]) (by positivity)
      refine ⟨_, ⟨hu0, by linarith⟩, ?_⟩
      rw [hφL _ hu]
      congr 1
      field_simp
      ring
    have hRf : ∀ t ∈ Ioc t₂ t₀, ∃ u ∈ Icc (0 : ℝ) 1, φ u = f t := by
      intro t ht
      have hv : 1 / 2 < 1 / 2 + (t - t₂) / (2 * (t₀ - t₂)) := by
        have : 0 < (t - t₂) / (2 * (t₀ - t₂)) := div_pos (by linarith [ht.1]) (by positivity)
        linarith
      have hv1 : (t - t₂) / (2 * (t₀ - t₂)) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [ht.2]
      refine ⟨1 / 2 + (t - t₂) / (2 * (t₀ - t₂)), ⟨by linarith, by linarith⟩, ?_⟩
      rw [hφR _ (not_le.2 hv)]
      congr 1
      field_simp
      ring
    have hcov : ∀ x : M, ∃ u ∈ Icc (0 : ℝ) 1, φ u = x := by
      have hOR : e '' Iio s₂ ∪ f '' Ioo (t₂ - 1) t₀ ⊆ φ '' Icc 0 1 := by
        rintro _ (⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩)
        · by_cases h1 : s₀ ≤ s
          · exact hRe s ⟨h1, le_of_lt hs⟩
          · push Not at h1
            obtain ⟨t, ht, hte⟩ := H₂ s h1.le
            rw [← hte]
            exact hRf t ⟨by linarith [ht.1], ht.2⟩
        · rcases lt_trichotomy t t₂ with h1 | h1 | h1
          · obtain ⟨x, hx1, hx2, hxe⟩ := Lb s₂ t₂ hβs₂ ht₂.symm t h1.le
            rw [← hxe]
            exact hRe x ⟨by linarith, hx2⟩
          · rw [h1, ht₂]
            exact hRe s₂ ⟨hs₀s₂.le, le_rfl⟩
          · exact hRf t ⟨h1, ht.2.le⟩
      have hRO : φ '' Icc 0 1 ⊆ e '' Iio s₂ ∪ f '' Ioo (t₂ - 1) t₀ := by
        rintro _ ⟨u, hu, rfl⟩
        by_cases h1 : u ≤ 1 / 2
        · rw [hφL u h1]
          by_cases h2 : s₀ + 2 * u * (s₂ - s₀) < s₂
          · exact Or.inl ⟨_, h2, rfl⟩
          · have hs : s₀ + 2 * u * (s₂ - s₀) = s₂ := by
              refine le_antisymm ?_ (not_lt.1 h2)
              nlinarith
            rw [hs, ← ht₂]
            exact Or.inr ⟨t₂, ⟨by linarith, ht₂t₀⟩, rfl⟩
        · push Not at h1
          rw [hφR u (not_le.2 h1)]
          by_cases h2 : t₂ + (2 * u - 1) * (t₀ - t₂) < t₀
          · exact Or.inr ⟨_, ⟨by nlinarith, h2⟩, rfl⟩
          · have ht : t₂ + (2 * u - 1) * (t₀ - t₂) = t₀ := by
              refine le_antisymm ?_ (not_lt.1 h2)
              nlinarith [hu.2]
            rw [ht, ← h0]
            exact Or.inl ⟨s₀, hs₀s₂, rfl⟩
      have hRopen : IsOpen (φ '' Icc 0 1) := by
        rw [Subset.antisymm hRO hOR]
        exact (heo _ isOpen_Iio).union (hfo _ isOpen_Ioo)
      have hRcl : IsClosed (φ '' Icc 0 1) := (isCompact_Icc.image hφc).isClosed
      have hRne : (φ '' Icc (0 : ℝ) 1).Nonempty := ⟨φ 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      have huniv := (isClopen_iff.1 ⟨hRcl, hRopen⟩).resolve_left hRne.ne_empty
      intro x
      have hx : x ∈ φ '' Icc 0 1 := by rw [huniv]; exact mem_univ x
      exact hx
    have hΨs : Surjective Ψ := by
      intro x
      obtain ⟨u, hu, rfl⟩ := hcov x
      rcases eq_or_lt_of_le hu.2 with h1 | h1
      · refine ⟨((0 : ℝ) : AddCircle (1 : ℝ)), ?_⟩
        rw [hΨ 0 ⟨le_rfl, one_pos⟩, h1, hφ0, hφ1, h0]
      · exact ⟨u, hΨ u ⟨hu.1, h1⟩⟩
    exact ⟨hΨc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ψ ⟨hΨi, hΨs⟩)⟩
  · ------------------------------------------------------------------
    -- the two arcs make one arc
    left
    push Not at hcirc
    have hA : ∀ s, s₀ < s → e s ∈ range f → s < β := by
      intro s hs hsA
      rcases lt_trichotomy s β with h1 | h1 | h1
      · exact h1
      · exact absurd (h1 ▸ hsA) hβ
      · exact absurd hsA (hcirc s h1)
    refine ⟨fun u => if u ≤ s₀ then f (u - s₀ + t₀) else e u, ?_, ?_, ?_⟩
    · refine Continuous.if_le (f := fun u => u) (g := fun _ => s₀) (by fun_prop) he
        continuous_id continuous_const ?_
      intro u hu
      have hu' : u = s₀ := hu
      rw [hu', sub_self, zero_add, h0]
    · intro u v huv
      by_cases hu : u ≤ s₀ <;> by_cases hv : v ≤ s₀
      · simp only [if_pos hu, if_pos hv] at huv
        have := hfi huv
        linarith
      · exfalso
        simp only [if_pos hu, if_neg hv] at huv
        push Not at hv
        have hvβ := hA v hv ⟨_, huv⟩
        have := mono₁ v ⟨hv.le, hvβ⟩ _ huv.symm
        have hu0 : u = s₀ := by linarith
        rw [hu0, sub_self, zero_add] at huv
        have := hei (h0.trans huv)
        linarith
      · exfalso
        simp only [if_neg hu, if_pos hv] at huv
        push Not at hu
        have huβ := hA u hu ⟨_, huv.symm⟩
        have := mono₁ u ⟨hu.le, huβ⟩ _ huv
        have hv0 : v = s₀ := by linarith
        rw [hv0, sub_self, zero_add] at huv
        have := hei (h0.trans huv.symm)
        linarith
      · simp only [if_neg hu, if_neg hv] at huv
        exact hei huv
    · ext x
      constructor
      · rintro ⟨u, rfl⟩
        by_cases hu : u ≤ s₀
        · simp only [if_pos hu]
          exact Or.inr ⟨_, rfl⟩
        · simp only [if_neg hu]
          exact Or.inl ⟨_, rfl⟩
      · rintro (⟨s, rfl⟩ | ⟨t, rfl⟩)
        · by_cases hs : s₀ < s
          · exact ⟨s, by simp only [if_neg (not_le.2 hs)]⟩
          · push Not at hs
            obtain ⟨t, ht, hte⟩ := H₂ s hs
            refine ⟨t - t₀ + s₀, ?_⟩
            have hle : t - t₀ + s₀ ≤ s₀ := by linarith [ht.2]
            simp only [if_pos hle]
            rw [← hte]
            congr 1
            ring
        · by_cases ht : t ≤ t₀
          · refine ⟨t - t₀ + s₀, ?_⟩
            have hle : t - t₀ + s₀ ≤ s₀ := by linarith
            simp only [if_pos hle]
            congr 1
            ring
          · push Not at ht
            obtain ⟨s, hs, hse⟩ := H₁ t ht.le
            have hne : s ≠ s₀ := by
              rintro rfl
              have := hfi (h0.symm.trans hse)
              linarith
            refine ⟨s, ?_⟩
            simp only [if_neg (not_le.2 (lt_of_le_of_ne hs.1 (Ne.symm hne)))]
            exact hse

/-- Normalise the orientation of the second arc. -/
theorem merge_half [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {e f : ℝ → M} (he : Continuous e) (hei : Injective e) (hf : Continuous f) (hfi : Injective f)
    {s₀ t₀ s₁ : ℝ} (h0 : e s₀ = f t₀) (hs₁ : s₀ < s₁) (hs₁A : e s₁ ∉ range f)
    (hB : ∃ t, f t ∉ range e) :
    (∃ g : ℝ → M, Continuous g ∧ Injective g ∧ range g = range e ∪ range f) ∨
      Nonempty (AddCircle (1 : ℝ) ≃ₜ M) := by
  have hfo := isOpenMap_of_injective hch hf hfi
  set C : Set ℝ := {s | s₀ ≤ s ∧ e s ∉ range f} with hC
  have hCcl : IsClosed C :=
    (isClosed_le continuous_const continuous_id).inter (hfo.isOpen_range.isClosed_compl.preimage he)
  have hCne : C.Nonempty := ⟨s₁, hs₁.le, hs₁A⟩
  have hCbdd : BddBelow C := ⟨s₀, fun s hs => hs.1⟩
  set β := sInf C with hβdef
  have hβC : β ∈ C := hCcl.csInf_mem hCne hCbdd
  have hsβ : s₀ < β := lt_of_le_of_ne hβC.1 (fun heq => hβC.2 (by rw [← heq]; exact ⟨t₀, h0.symm⟩))
  have hIco : ∀ s ∈ Ico s₀ β, e s ∈ range f := by
    intro s hs
    by_contra hn
    exact absurd (csInf_le hCbdd ⟨hs.1, hn⟩) (not_le.2 hs.2)
  have hβcl : β ∈ closure (Ico s₀ β) := by
    rw [closure_Ico hsβ.ne]
    exact ⟨hsβ.le, le_rfl⟩
  rcases end_lemma hch he hf hfi ordConnected_Ico hIco hβcl hβC.2 ⟨le_rfl, hsβ⟩ h0 with H₁ | H₁
  · exact merge_core hch he hei hf hfi h0 hsβ hIco hβC.2 H₁ hB
  · have hr := range_neg_comp f
    have key := merge_core hch (f := fun t => f (-t)) he hei (hf.comp continuous_neg)
      (hfi.comp neg_injective) (t₀ := -t₀) (by simp [h0]) hsβ (by rw [hr]; exact hIco) (by rw [hr]; exact hβC.2) ?_ ?_
    · rwa [hr] at key
    · intro t ht
      obtain ⟨s, hs, hse⟩ := H₁ (-t) (by linarith)
      exact ⟨s, hs, by simp [hse]⟩
    · obtain ⟨t, ht⟩ := hB
      exact ⟨-t, by simpa using ht⟩

/-- Two overlapping arcs make an arc, or the space is a circle. -/
theorem merge [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {e f : ℝ → M} (he : Continuous e) (hei : Injective e) (hf : Continuous f) (hfi : Injective f)
    (hmeet : ∃ s t, e s = f t) :
    (∃ g : ℝ → M, Continuous g ∧ Injective g ∧ range g = range e ∪ range f) ∨
      Nonempty (AddCircle (1 : ℝ) ≃ₜ M) := by
  obtain ⟨s₀, t₀, h0⟩ := hmeet
  by_cases hA : ∀ s, e s ∈ range f
  · left
    refine ⟨f, hf, hfi, ?_⟩
    rw [union_eq_right.2 (by rintro _ ⟨s, rfl⟩; exact hA s)]
  by_cases hB : ∀ t, f t ∈ range e
  · left
    refine ⟨e, he, hei, ?_⟩
    rw [union_eq_left.2 (by rintro _ ⟨t, rfl⟩; exact hB t)]
  push Not at hA hB
  obtain ⟨s₁, hs₁⟩ := hA
  rcases lt_trichotomy s₀ s₁ with h | h | h
  · exact merge_half hch he hei hf hfi h0 h hs₁ hB
  · exact absurd ⟨t₀, by rw [← h]; exact h0.symm⟩ hs₁
  · have hr := range_neg_comp e
    have key := merge_half hch (e := fun s => e (-s)) (he.comp continuous_neg)
      (hei.comp neg_injective) hf hfi (s₀ := -s₀) (t₀ := t₀) (s₁ := -s₁) (by simp [h0]) (by linarith)
      (by simpa using hs₁) (by rw [hr]; exact hB)
    rwa [hr] at key

theorem range_ne_univ [CompactSpace M] {e : ℝ → M} (he : Continuous e) (hei : Injective e) :
    range e ≠ univ := by
  intro h
  let E : ℝ ≃ M := Equiv.ofBijective e ⟨hei, range_eq_univ.1 h⟩
  let H : ℝ ≃ₜ M := E.toHomeomorphOfContinuousOpen he (isOpenMap_of_injective hch he hei)
  have hc := (isCompact_univ (X := M)).image H.symm.continuous
  rw [image_univ, H.symm.surjective.range_eq] at hc
  exact noncompact_univ ℝ hc

theorem circle_of_cover [T2Space M] [CompactSpace M] [ConnectedSpace M] [Nonempty M] :
    ∀ (n : ℕ) (S : Finset (ℝ → M)), S.card ≤ n → (∀ e ∈ S, Continuous e ∧ Injective e) →
      (∀ x : M, ∃ e ∈ S, x ∈ range e) → Nonempty (AddCircle (1 : ℝ) ≃ₜ M) := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hS _ hcov
    obtain ⟨x⟩ := ‹Nonempty M›
    obtain ⟨e, he, -⟩ := hcov x
    have := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
    simp [this] at he
  | succ n ih =>
    intro S hS hSarc hcov
    obtain ⟨x⟩ := ‹Nonempty M›
    obtain ⟨e, heS, -⟩ := hcov x
    obtain ⟨he, hei⟩ := hSarc e heS
    have hopen : IsOpen (range e) := (isOpenMap_of_injective hch he hei).isOpen_range
    have hnc : ¬ IsClosed (range e) := by
      intro hcl
      rcases isClopen_iff.1 ⟨hcl, hopen⟩ with h | h
      · exact (range_nonempty e).ne_empty h
      · exact range_ne_univ hch he hei h
    obtain ⟨p, hpcl, hpe⟩ : ∃ p ∈ closure (range e), p ∉ range e := by
      by_contra hcon
      push Not at hcon
      exact hnc (closure_subset_iff_isClosed.1 hcon)
    obtain ⟨f, hfS, hpf⟩ := hcov p
    obtain ⟨hf, hfi⟩ := hSarc f hfS
    have hfe : f ≠ e := by
      rintro rfl
      exact hpe hpf
    have hmeet : ∃ s t, e s = f t := by
      obtain ⟨_, ⟨t, rfl⟩, ⟨s, hs⟩⟩ :=
        mem_closure_iff.1 hpcl (range f) (isOpenMap_of_injective hch hf hfi).isOpen_range hpf
      exact ⟨s, t, hs⟩
    rcases merge hch he hei hf hfi hmeet with ⟨g, hg, hgi, hgr⟩ | hc
    · refine ih (insert g ((S.erase e).erase f)) ?_ ?_ ?_
      · have h1 := Finset.card_insert_le g ((S.erase e).erase f)
        have h2 := Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hfe, hfS⟩)
        have h3 := Finset.card_erase_of_mem heS
        have h4 : 0 < (S.erase e).card := Finset.card_pos.2 ⟨f, Finset.mem_erase.2 ⟨hfe, hfS⟩⟩
        omega
      · intro e' he'
        rcases Finset.mem_insert.1 he' with rfl | he'
        · exact ⟨hg, hgi⟩
        · exact hSarc e' (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he'))
      · intro y
        obtain ⟨e', he'S, hy⟩ := hcov y
        by_cases h1 : e' = e
        · rw [h1] at hy
          exact ⟨g, Finset.mem_insert_self _ _, by rw [hgr]; exact Or.inl hy⟩
        by_cases h2 : e' = f
        · rw [h2] at hy
          exact ⟨g, Finset.mem_insert_self _ _, by rw [hgr]; exact Or.inr hy⟩
        exact ⟨e', Finset.mem_insert_of_mem
          (Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, he'S⟩⟩), hy⟩
    · exact hc

end OMACircleOne

namespace OMACircleOne

/-- The circle `ℝ / ℤ` is homeomorphic to the unit circle of the Euclidean plane. -/
noncomputable def addCircleHomeoSphere :
    AddCircle (1 : ℝ) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  (AddCircle.homeomorphCircle one_ne_zero).trans
    (Homeomorph.subtype Complex.orthonormalBasisOneI.repr.toHomeomorph (fun z => by
      simp [Submonoid.unitSphere]))

theorem circle_of_charts {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [ConnectedSpace M] [Nonempty M] [CompactSpace M] :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  classical
  let L : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
  have hch : ∀ p : M, ∃ c : OpenPartialHomeomorph M ℝ, p ∈ c.source := fun p =>
    ⟨(chartAt (EuclideanSpace ℝ (Fin 1)) p).trans L.toOpenPartialHomeomorph,
      by simp [mem_chart_source]⟩
  choose e he hei hpe using exists_arc hch
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun p : M => range (e p))
    (fun p => (isOpenMap_of_injective hch (he p) (hei p)).isOpen_range)
    (fun x _ => mem_iUnion.2 ⟨x, hpe x⟩)
  obtain ⟨Φ⟩ := circle_of_cover hch (t.image e).card (t.image e) le_rfl
    (by
      intro f hf
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hf
      exact ⟨he p, hei p⟩)
    (by
      intro x
      obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
      exact ⟨e p, Finset.mem_image_of_mem e hp, hx⟩)
  exact ⟨Φ.symm.trans addCircleHomeoSphere⟩

end OMACircleOne

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1_H2_R1_H1_R1.H1 := by
  intro M _ _ _ _ _ _
  exact OMACircleOne.circle_of_charts
