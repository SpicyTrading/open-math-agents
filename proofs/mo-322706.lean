import OMAStatements.S_mo_322706
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.Logic.Relation
import Mathlib.CategoryTheory.Yoneda
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.CategoryTheory.Limits.IsLimit
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Adjunction.Limits

-- Credit: @SpicyTrading
-- mo-322706: a cartesian transformation between diagrams with absolute limit cones induces a cartesian
-- transformation of the cones. Only the absoluteness of the first cone is used.
-- Idea: for an object Z apply absoluteness to the functor X ↦ (X ⟶ Z) into (Type v)ᵒᵖ. This gives a section s of one
-- projection of the limit (pare_section) and zigzags between maps out of the diagram with equal composites from the
-- limit (pare_zigzag). Along a zigzag step a map lying over a given map into the second limit moves forward by
-- composition and backward through the pullback square of the step (transport_exists, transport_unique).

namespace OMA.Cart322706

open CategoryTheory Limits OMA.S_mo_322706

-- definitions
section

universe w v u

variable {C : Type u} [Category.{v} C] {K : Type w} [SmallCategory K]

/-- The elements of the diagram of sets `c ↦ (f c ⟶ Z)`: an object `c` of `K` with a map `f c ⟶ Z`. -/
abbrev El (f : K ⥤ C) (Z : C) : Type (max w v) := Σ c : K, (f.obj c ⟶ Z)

/-- One step of a zigzag: an arrow `h : c ⟶ c'` of `K` with `φ = f h ≫ φ'`. -/
def Rel (f : K ⥤ C) (Z : C) (e e' : El f Z) : Prop :=
  ∃ h : e.1 ⟶ e'.1, e.2 = f.map h ≫ e'.2

end

-- part 1: retraction and zigzags from absoluteness
section

universe w v u

variable {C : Type u} [Category.{v} C] {K : Type w} [SmallCategory K]

lemma P1_desc {f : K ⥤ C} (cf : Cone f) {Z : C}
    (hl : IsLimit (((yoneda.obj Z).rightOp).mapCone cf)) {S : Type v}
    (a : ∀ k, (f.obj k ⟶ Z) → S)
    (ha : ∀ (k k' : K) (h : k ⟶ k') (φ : f.obj k' ⟶ Z), a k (f.map h ≫ φ) = a k' φ) :
    ∃ μ : (cf.pt ⟶ Z) → S, ∀ k φ, μ (cf.π.app k ≫ φ) = a k φ := by
  let s : Cone (f ⋙ (yoneda.obj Z).rightOp) :=
    { pt := Opposite.op S
      π :=
        { app := fun k => (TypeCat.ofHom (a k)).op
          naturality := by
            intro k k' h
            apply Quiver.Hom.unop_inj
            apply ConcreteCategory.hom_ext
            intro φ
            simp only [Functor.const_obj_obj, Functor.comp_obj, Functor.const_obj_map,
              Category.id_comp, Functor.comp_map, unop_comp, Quiver.Hom.unop_op]
            exact (ha k k' h φ).symm } }
  refine ⟨fun ψ => (hl.lift s).unop ψ, fun k φ => ?_⟩
  have e := congrArg Quiver.Hom.unop (hl.fac s k)
  exact ConcreteCategory.congr_hom e φ

lemma P1_uniq {f : K ⥤ C} (cf : Cone f) {Z : C}
    (hl : IsLimit (((yoneda.obj Z).rightOp).mapCone cf)) {S : Type v}
    (μ₁ μ₂ : (cf.pt ⟶ Z) → S) (h : ∀ k φ, μ₁ (cf.π.app k ≫ φ) = μ₂ (cf.π.app k ≫ φ)) :
    μ₁ = μ₂ := by
  let s : Cone (f ⋙ (yoneda.obj Z).rightOp) :=
    { pt := Opposite.op S
      π :=
        { app := fun k => (TypeCat.ofHom (fun φ => μ₁ (cf.π.app k ≫ φ))).op
          naturality := by
            intro k k' h
            apply Quiver.Hom.unop_inj
            apply ConcreteCategory.hom_ext
            intro φ
            simp only [Functor.const_obj_obj, Functor.comp_obj, Functor.const_obj_map,
              Category.id_comp, Functor.comp_map, unop_comp, Quiver.Hom.unop_op]
            have := cf.w h
            show μ₁ (cf.π.app k' ≫ φ) = μ₁ (cf.π.app k ≫ f.map h ≫ φ)
            rw [← Category.assoc]
            rw [show cf.π.app k ≫ f.map h = cf.π.app k' from this] } }
  let m₁ : s.pt ⟶ (((yoneda.obj Z).rightOp).mapCone cf).pt := (TypeCat.ofHom μ₁).op
  let m₂ : s.pt ⟶ (((yoneda.obj Z).rightOp).mapCone cf).pt := (TypeCat.ofHom μ₂).op
  have e : m₁ = m₂ := by
    apply hl.hom_ext
    intro k
    apply Quiver.Hom.unop_inj
    apply ConcreteCategory.hom_ext
    intro φ
    exact h k φ
  have e' := congrArg Quiver.Hom.unop e
  funext ψ
  exact ConcreteCategory.congr_hom e' ψ

theorem pare_section {f : K ⥤ C} (cf : Cone f)
    (habs : IsAbsoluteLimit.{w, v, u, v, v + 1} cf) :
    ∃ (k₀ : K) (s : f.obj k₀ ⟶ cf.pt), cf.π.app k₀ ≫ s = 𝟙 cf.pt := by
  have hl := (habs (Type v)ᵒᵖ ((yoneda.obj cf.pt).rightOp)).some
  have key := P1_uniq cf hl (S := ULift.{v} Prop) (fun _ => ULift.up True)
    (fun ψ => ULift.up (∃ (k : K) (φ : f.obj k ⟶ cf.pt), cf.π.app k ≫ φ = ψ))
    (fun k φ => by
      congr 1
      exact (eq_true ⟨k, φ, rfl⟩).symm)
  have h2 := congrFun key (𝟙 cf.pt)
  have h3 : (∃ (k : K) (φ : f.obj k ⟶ cf.pt), cf.π.app k ≫ φ = 𝟙 cf.pt) := by
    have h6 : True = (∃ (k : K) (φ : f.obj k ⟶ cf.pt), cf.π.app k ≫ φ = 𝟙 cf.pt) :=
      congrArg ULift.down h2
    exact h6 ▸ trivial
  exact h3

theorem pare_zigzag {f : K ⥤ C} (cf : Cone f)
    (habs : IsAbsoluteLimit.{w, v, u, v, v + 1} cf) (Z : C) (e e' : El f Z)
    (h : cf.π.app e.1 ≫ e.2 = cf.π.app e'.1 ≫ e'.2) :
    Relation.EqvGen (Rel f Z) e e' := by
  have hl := (habs (Type v)ᵒᵖ ((yoneda.obj Z).rightOp)).some
  obtain ⟨μ, hμ⟩ := P1_desc cf hl (S := ULift.{v} Prop)
    (fun k φ => ULift.up (Relation.EqvGen (Rel f Z) ⟨k, φ⟩ e'))
    (fun k k' h φ => by
      congr 1
      apply propext
      have hr : Rel f Z ⟨k, f.map h ≫ φ⟩ ⟨k', φ⟩ := ⟨h, rfl⟩
      exact ⟨fun hh => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hr)) hh,
        fun hh => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hr) hh⟩)
  have h1 := hμ e.1 e.2
  have h2 := hμ e'.1 e'.2
  rw [h] at h1
  have h3 : (ULift.up (Relation.EqvGen (Rel f Z) ⟨e.1, e.2⟩ e') : ULift.{v} Prop)
      = ULift.up (Relation.EqvGen (Rel f Z) ⟨e'.1, e'.2⟩ e') := h1.symm.trans h2
  have h4 := congrArg ULift.down h3
  have h5 : Relation.EqvGen (Rel f Z) ⟨e'.1, e'.2⟩ e' := Relation.EqvGen.refl _
  exact (Eq.mpr (h4 : _ = _) h5 : _)

end

-- part 2: moving lifts and equalities along zigzags
section

universe w v u

variable {C : Type u} [Category.{v} C] {K : Type w} [SmallCategory K]

lemma P2_step {f g : K ⥤ C} (α : f ⟶ g) (hcart : IsCartesian α) (cg : Cone g)
    {T : C} (y : T ⟶ cg.pt) {Z : C} (e e' : El f Z) (hr : Rel f Z e e') :
    (∀ x : T ⟶ f.obj e.1, x ≫ α.app e.1 = y ≫ cg.π.app e.1 →
        ∃ x' : T ⟶ f.obj e'.1, x' ≫ α.app e'.1 = y ≫ cg.π.app e'.1 ∧ x ≫ e.2 = x' ≫ e'.2) ∧
    (∀ x' : T ⟶ f.obj e'.1, x' ≫ α.app e'.1 = y ≫ cg.π.app e'.1 →
        ∃ x : T ⟶ f.obj e.1, x ≫ α.app e.1 = y ≫ cg.π.app e.1 ∧ x ≫ e.2 = x' ≫ e'.2) := by
  obtain ⟨c, φ⟩ := e
  obtain ⟨c', φ'⟩ := e'
  obtain ⟨h, hφ⟩ := hr
  dsimp only at h hφ ⊢
  have hw : cg.π.app c ≫ g.map h = cg.π.app c' := by
    have := cg.w h
    exact this
  constructor
  · intro x hx
    refine ⟨x ≫ f.map h, ?_, ?_⟩
    · calc (x ≫ f.map h) ≫ α.app c' = x ≫ (f.map h ≫ α.app c') := Category.assoc _ _ _
        _ = x ≫ (α.app c ≫ g.map h) := congrArg (fun t => x ≫ t) (α.naturality h)
        _ = (x ≫ α.app c) ≫ g.map h := (Category.assoc _ _ _).symm
        _ = (y ≫ cg.π.app c) ≫ g.map h := congrArg (fun t => t ≫ g.map h) hx
        _ = y ≫ (cg.π.app c ≫ g.map h) := Category.assoc _ _ _
        _ = y ≫ cg.π.app c' := congrArg (fun t => y ≫ t) hw
    · calc x ≫ φ = x ≫ (f.map h ≫ φ') := congrArg (fun t => x ≫ t) hφ
        _ = (x ≫ f.map h) ≫ φ' := (Category.assoc _ _ _).symm
  · intro x' hx'
    have w : x' ≫ α.app c' = (y ≫ cg.π.app c) ≫ g.map h := by
      calc x' ≫ α.app c' = y ≫ cg.π.app c' := hx'
        _ = y ≫ (cg.π.app c ≫ g.map h) := congrArg (fun t => y ≫ t) hw.symm
        _ = (y ≫ cg.π.app c) ≫ g.map h := (Category.assoc _ _ _).symm
    refine ⟨(hcart h).lift x' (y ≫ cg.π.app c) w, (hcart h).lift_snd _ _ _, ?_⟩
    calc (hcart h).lift x' (y ≫ cg.π.app c) w ≫ φ
        = (hcart h).lift x' (y ≫ cg.π.app c) w ≫ (f.map h ≫ φ') :=
          congrArg (fun t => _ ≫ t) hφ
      _ = ((hcart h).lift x' (y ≫ cg.π.app c) w ≫ f.map h) ≫ φ' := (Category.assoc _ _ _).symm
      _ = x' ≫ φ' := congrArg (fun t => t ≫ φ') ((hcart h).lift_fst _ _ _)

theorem transport_exists {f g : K ⥤ C} (α : f ⟶ g) (hcart : IsCartesian α) (cg : Cone g)
    {T : C} (y : T ⟶ cg.pt) {Z : C} (e e' : El f Z)
    (hrel : Relation.EqvGen (Rel f Z) e e') :
    (∀ x : T ⟶ f.obj e.1, x ≫ α.app e.1 = y ≫ cg.π.app e.1 →
        ∃ x' : T ⟶ f.obj e'.1, x' ≫ α.app e'.1 = y ≫ cg.π.app e'.1 ∧ x ≫ e.2 = x' ≫ e'.2) ∧
    (∀ x' : T ⟶ f.obj e'.1, x' ≫ α.app e'.1 = y ≫ cg.π.app e'.1 →
        ∃ x : T ⟶ f.obj e.1, x ≫ α.app e.1 = y ≫ cg.π.app e.1 ∧ x ≫ e.2 = x' ≫ e'.2) := by
  induction hrel with
  | rel a b hab => exact P2_step α hcart cg y a b hab
  | refl a => exact ⟨fun x hx => ⟨x, hx, rfl⟩, fun x hx => ⟨x, hx, rfl⟩⟩
  | symm a b _ ih =>
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨x', h1, h2⟩ := ih.2 x hx
      exact ⟨x', h1, h2.symm⟩
    · obtain ⟨x', h1, h2⟩ := ih.1 x hx
      exact ⟨x', h1, h2.symm⟩
  | trans a b c _ _ ih1 ih2 =>
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨m, h1, h2⟩ := ih1.1 x hx
      obtain ⟨x', h3, h4⟩ := ih2.1 m h1
      exact ⟨x', h3, h2.trans h4⟩
    · obtain ⟨m, h1, h2⟩ := ih2.2 x hx
      obtain ⟨x', h3, h4⟩ := ih1.2 m h1
      exact ⟨x', h3, h4.trans h2⟩

lemma P2_uniq_step {f g : K ⥤ C} (α : f ⟶ g) (hcart : IsCartesian α)
    (cf : Cone f) (cg : Cone g) (lam : cf.pt ⟶ cg.pt)
    (hlam : ∀ c, lam ≫ cg.π.app c = cf.π.app c ≫ α.app c)
    {T : C} (z₁ z₂ : T ⟶ cf.pt) (hz : z₁ ≫ lam = z₂ ≫ lam)
    {Z : C} (e e' : El f Z) (hr : Rel f Z e e') :
    (z₁ ≫ cf.π.app e.1 = z₂ ≫ cf.π.app e.1) ↔ (z₁ ≫ cf.π.app e'.1 = z₂ ≫ cf.π.app e'.1) := by
  obtain ⟨c, φ⟩ := e
  obtain ⟨c', φ'⟩ := e'
  obtain ⟨h, _⟩ := hr
  dsimp only at h ⊢
  have hw : cf.π.app c ≫ f.map h = cf.π.app c' := cf.w h
  have key : ∀ z : T ⟶ cf.pt, (z ≫ cf.π.app c) ≫ f.map h = z ≫ cf.π.app c' := fun z =>
    calc (z ≫ cf.π.app c) ≫ f.map h = z ≫ (cf.π.app c ≫ f.map h) := Category.assoc _ _ _
      _ = z ≫ cf.π.app c' := congrArg (fun t => z ≫ t) hw
  constructor
  · intro H
    calc z₁ ≫ cf.π.app c' = (z₁ ≫ cf.π.app c) ≫ f.map h := (key z₁).symm
      _ = (z₂ ≫ cf.π.app c) ≫ f.map h := congrArg (fun t => t ≫ f.map h) H
      _ = z₂ ≫ cf.π.app c' := key z₂
  · intro H
    have sec : ∀ z : T ⟶ cf.pt, (z ≫ cf.π.app c) ≫ α.app c = (z ≫ lam) ≫ cg.π.app c := fun z =>
      calc (z ≫ cf.π.app c) ≫ α.app c = z ≫ (cf.π.app c ≫ α.app c) := Category.assoc _ _ _
        _ = z ≫ (lam ≫ cg.π.app c) := congrArg (fun t => z ≫ t) (hlam c).symm
        _ = (z ≫ lam) ≫ cg.π.app c := (Category.assoc _ _ _).symm
    refine (hcart h).hom_ext ?_ ?_
    · exact (key z₁).trans (H.trans (key z₂).symm)
    · calc (z₁ ≫ cf.π.app c) ≫ α.app c = (z₁ ≫ lam) ≫ cg.π.app c := sec z₁
        _ = (z₂ ≫ lam) ≫ cg.π.app c := congrArg (fun t => t ≫ cg.π.app c) hz
        _ = (z₂ ≫ cf.π.app c) ≫ α.app c := (sec z₂).symm

theorem transport_unique {f g : K ⥤ C} (α : f ⟶ g) (hcart : IsCartesian α)
    (cf : Cone f) (cg : Cone g) (lam : cf.pt ⟶ cg.pt)
    (hlam : ∀ c, lam ≫ cg.π.app c = cf.π.app c ≫ α.app c)
    {T : C} (z₁ z₂ : T ⟶ cf.pt) (hz : z₁ ≫ lam = z₂ ≫ lam)
    {Z : C} (e e' : El f Z) (hrel : Relation.EqvGen (Rel f Z) e e') :
    (z₁ ≫ cf.π.app e.1 = z₂ ≫ cf.π.app e.1) ↔ (z₁ ≫ cf.π.app e'.1 = z₂ ≫ cf.π.app e'.1) := by
  induction hrel with
  | rel a b hab => exact P2_uniq_step α hcart cf cg lam hlam z₁ z₂ hz a b hab
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

end

-- part 3: the theorem at the levels of the opposite of the category of types
section

universe w v u

/-- The statement of mo-322706 with the target categories of the test functors at the levels
of `(Type v)ᵒᵖ`: objects in `Type (v + 1)`, morphisms in `Type v`. -/
theorem main_large :
    ∀ (C : Type u) [Category.{v} C] [HasLimitsOfSize.{w, w} C]
      (K : Type w) [SmallCategory K] (f g : K ⥤ C) (α : f ⟶ g)
      (cf : Cone f) (cg : Cone g) (_hf : IsLimit cf) (hg : IsLimit cg),
      IsAbsoluteLimit.{w, v, u, v, v + 1} cf → IsAbsoluteLimit.{w, v, u, v, v + 1} cg →
      IsCartesian α →
      ∀ a : K, IsPullback (cf.π.app a) (hg.lift ((Cones.postcompose α).obj cf))
        (α.app a) (cg.π.app a) := by
  intro C _ _ K _ f g α cf cg _hf hg habs _ hcart a
  obtain ⟨k₀, s, hs⟩ := pare_section cf habs
  have hlam : ∀ c, hg.lift ((Cones.postcompose α).obj cf) ≫ cg.π.app c
      = cf.π.app c ≫ α.app c := fun c => hg.fac ((Cones.postcompose α).obj cf) c
  have hzz : ∀ k, Relation.EqvGen (Rel f (f.obj k))
      (⟨k₀, s ≫ cf.π.app k⟩ : El f (f.obj k)) ⟨k, 𝟙 _⟩ := fun k =>
    pare_zigzag cf habs (f.obj k) ⟨k₀, s ≫ cf.π.app k⟩ ⟨k, 𝟙 _⟩ (by
      show cf.π.app k₀ ≫ s ≫ cf.π.app k = cf.π.app k ≫ 𝟙 _
      calc cf.π.app k₀ ≫ s ≫ cf.π.app k = (cf.π.app k₀ ≫ s) ≫ cf.π.app k :=
            (Category.assoc _ _ _).symm
        _ = 𝟙 cf.pt ≫ cf.π.app k := by rw [hs]
        _ = cf.π.app k := Category.id_comp _
        _ = cf.π.app k ≫ 𝟙 _ := (Category.comp_id _).symm)
  have hE : ∀ (T : C) (x : T ⟶ f.obj a) (y : T ⟶ cg.pt), x ≫ α.app a = y ≫ cg.π.app a →
      ∃ z : T ⟶ cf.pt, z ≫ cf.π.app a = x ∧
        z ≫ hg.lift ((Cones.postcompose α).obj cf) = y := by
    intro T x y hxy
    obtain ⟨x₀, hx₀, hx₀x⟩ := (transport_exists α hcart cg y _ _ (hzz a)).2 x hxy
    have hx₀x' : x₀ ≫ s ≫ cf.π.app a = x := hx₀x.trans (Category.comp_id x)
    refine ⟨x₀ ≫ s, ?_, ?_⟩
    · exact (Category.assoc _ _ _).trans hx₀x'
    · apply hg.hom_ext
      intro k
      obtain ⟨x', hx', hxx'⟩ := (transport_exists α hcart cg y _ _ (hzz k)).1 x₀ hx₀
      have h1 : x₀ ≫ s ≫ cf.π.app k = x' := hxx'.trans (Category.comp_id x')
      calc ((x₀ ≫ s) ≫ hg.lift ((Cones.postcompose α).obj cf)) ≫ cg.π.app k
          = (x₀ ≫ s) ≫ (hg.lift ((Cones.postcompose α).obj cf) ≫ cg.π.app k) :=
            Category.assoc _ _ _
        _ = (x₀ ≫ s) ≫ (cf.π.app k ≫ α.app k) :=
            congrArg (fun t => (x₀ ≫ s) ≫ t) (hlam k)
        _ = (x₀ ≫ s ≫ cf.π.app k) ≫ α.app k := by simp only [Category.assoc]
        _ = x' ≫ α.app k := by rw [h1]
        _ = y ≫ cg.π.app k := hx'
  have hU : ∀ (T : C) (z₁ z₂ : T ⟶ cf.pt), z₁ ≫ cf.π.app a = z₂ ≫ cf.π.app a →
      z₁ ≫ hg.lift ((Cones.postcompose α).obj cf) = z₂ ≫ hg.lift ((Cones.postcompose α).obj cf) →
      z₁ = z₂ := by
    intro T z₁ z₂ h1 h2
    have h0 : z₁ ≫ cf.π.app k₀ = z₂ ≫ cf.π.app k₀ :=
      (transport_unique α hcart cf cg _ hlam z₁ z₂ h2 _ _ (hzz a)).2 h1
    have key : ∀ z : T ⟶ cf.pt, z = (z ≫ cf.π.app k₀) ≫ s := fun z =>
      calc z = z ≫ 𝟙 cf.pt := (Category.comp_id z).symm
        _ = z ≫ (cf.π.app k₀ ≫ s) := by rw [hs]
        _ = (z ≫ cf.π.app k₀) ≫ s := (Category.assoc _ _ _).symm
    rw [key z₁, key z₂, h0]
  refine ⟨⟨(hlam a).symm⟩, ⟨PullbackCone.IsLimit.mk _
    (fun t => Classical.choose (hE t.pt t.fst t.snd t.condition))
    (fun t => (Classical.choose_spec (hE t.pt t.fst t.snd t.condition)).1)
    (fun t => (Classical.choose_spec (hE t.pt t.fst t.snd t.condition)).2)
    (fun t m h1 h2 => hU _ _ _
      (h1.trans (Classical.choose_spec (hE t.pt t.fst t.snd t.condition)).1.symm)
      (h2.trans (Classical.choose_spec (hE t.pt t.fst t.snd t.condition)).2.symm))⟩⟩

end

-- part 4: larger target categories
section

universe w v u v' u'

/-- Absoluteness tested on larger target categories implies absoluteness tested on the
categories of the size of `(Type v)ᵒᵖ`: a target category is equivalent to a larger copy of
itself. -/
theorem abs_down {C : Type u} [Category.{v} C] {K : Type w} [SmallCategory K] {f : K ⥤ C}
    (c : Cone f) (h : IsAbsoluteLimit.{w, v, u, max v v', max (v + 1) u'} c) :
    IsAbsoluteLimit.{w, v, u, v, v + 1} c := by
  intro D _ F
  letI : Category.{v} (ULift.{u'} D) := uliftCategory D
  let e : D ≌ ULiftHom.{v'} (ULift.{u'} D) := ULift.equivalence.trans ULiftHom.equiv
  obtain ⟨hl⟩ := h (ULiftHom.{v'} (ULift.{u'} D)) (F ⋙ e.functor)
  exact ⟨isLimitOfReflects e.functor (hl.ofIsoLimit (Functor.mapConeMapCone c).symm)⟩

/-- The statement of mo-322706 with the two universe levels of the target categories bounded
below by those of `(Type v)ᵒᵖ`; still polymorphic in `v'` and `u'`. -/
theorem main_fixed :
    ∀ (C : Type u) [Category.{v} C] [HasLimitsOfSize.{w, w} C]
      (K : Type w) [SmallCategory K] (f g : K ⥤ C) (α : f ⟶ g)
      (cf : Cone f) (cg : Cone g) (_hf : IsLimit cf) (hg : IsLimit cg),
      IsAbsoluteLimit.{w, v, u, max v v', max (v + 1) u'} cf →
      IsAbsoluteLimit.{w, v, u, max v v', max (v + 1) u'} cg →
      IsCartesian α →
      ∀ a : K, IsPullback (cf.π.app a) (hg.lift ((Cones.postcompose α).obj cf))
        (α.app a) (cg.π.app a) := by
  intro C _ _ K _ f g α cf cg hf hg h1 h2 hcart a
  exact main_large C K f g α cf cg hf hg (abs_down cf h1) (abs_down cg h2) hcart a

end

end OMA.Cart322706

theorem OMA.solution : type_of% @OMA.S_mo_322706.main :=
  OMA.Cart322706.main_fixed
