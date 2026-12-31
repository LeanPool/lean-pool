/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1112
public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma115

/-!
# Claim 11.12, bounded version: the stages of the construction

aec.tex 4536: "For a bounded list of cardinality τ, include its entries successively by this finite
construction, with the preceding subextension as base, and take unions at limit stages. There are
finitely many labels. At most τ finite increments therefore add at most κ = max(τ, ℵ₀) < µ
coordinates in total. All objects continue to have size µ, and their unions have total size µ."

A stage of the construction is a subextension `X → U → Y` of `G_L` (`GLSubext`); a later stage
extends an earlier one (`GLSubext.Le`) by a piece-preserving arrow over `Y` carrying the earlier
complementary pieces into the later ones ("with the preceding subextension as base"). The
successor step is `BoundedSuccStep` (the finite construction applied to `U → Y`), the limit step
`BoundedLimitStep` ("take unions at limit stages"). Interpretation, not a repair of the English
proof.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The identity arrow of a geometric system. -/
def GeometricArrow.idArrow {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    (X : GeometricSystem K n L) : GeometricArrow K X X where
  onVertex t := Language.Embedding.refl K.τ (X.vertex t).carrier
  onVertex_strong t := by simpa using K.strong_refl (X.vertex t) (X.inK t)
  comm := by
    intro s t h
    ext x
    rfl
  extends_piece := by
    intro s hs z hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact hx
  indep_image := by
    intro t S
    have : (Language.Embedding.refl K.τ (X.vertex t).carrier : _ → _) '' S = S := by
      ext z; simp [Language.Embedding.refl_apply]
    rw [this]

/-- Composition of piece-preserving geometric arrows (`GeometricArrow.exists_comp`). -/
noncomputable def GeometricArrow.compArrow {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y Z : GeometricSystem K n L} (f : GeometricArrow K X Y)
    (g : GeometricArrow K Y Z) : GeometricArrow K X Z :=
  Classical.choose (GeometricArrow.exists_comp K X Y Z f g)

theorem GeometricArrow.compArrow_onVertex {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y Z : GeometricSystem K n L} (f : GeometricArrow K X Y)
    (g : GeometricArrow K Y Z) (t : Finset (Fin n)) :
    (f.compArrow g).onVertex t = (g.onVertex t).comp (f.onVertex t) :=
  Classical.choose_spec (GeometricArrow.exists_comp K X Y Z f g) t

theorem GeometricArrow.onVertex_castCarrier {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} (g : GeometricArrow K X Y)
    {s t : Finset (Fin n)} (e : s = t) (w : (X.vertex s).carrier) :
    g.onVertex t (castCarrier e w) = castCarrier e (g.onVertex s w) := by
  subst e; rfl

theorem castCarrier_trans {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    {Y : GeometricSystem K n L} {r s t : Finset (Fin n)} (e1 : r = s) (e2 : s = t)
    (w : (Y.vertex r).carrier) :
    castCarrier e2 (castCarrier e1 w) = castCarrier (e1.trans e2) w := by
  subst e1; subst e2; rfl

/-- A piece is bounded by the total complementary size. -/
theorem mk_le_complementTotal {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {Y : GeometricSystem K n L}
    (extra : ∀ s, s ∈ L → Set (Y.vertex s).carrier) (s : Finset (Fin n)) (hs : s ∈ L) :
    #(extra s hs) ≤ complementTotal extra := by
  unfold complementTotal
  rw [Cardinal.lift_id]
  exact Cardinal.mk_le_of_injective (f := fun x : extra s hs => (⟨⟨s, hs⟩,
    x⟩ : Σ s : {s // s ∈ L}, ↥(extra s.val s.property)))
    (fun x y hxy => by simpa using hxy)

/-- Finitely many labels: pieces bounded by an infinite `κ` give total size at most `κ` (aec.tex
4536 "There are finitely many labels"). -/
theorem complementTotal_le_of_forall {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {Y : GeometricSystem K n L}
    (extra : ∀ s, s ∈ L → Set (Y.vertex s).carrier) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (h : ∀ s hs, #(extra s hs) ≤ κ) : complementTotal extra ≤ κ := by
  unfold complementTotal
  rw [Cardinal.lift_id, Cardinal.mk_sigma]
  refine (Cardinal.sum_le_sum _ (fun _ => κ) (fun s : {s // s ∈ L} => h s.val s.property)).trans ?_
  rw [Cardinal.sum_const, Cardinal.lift_uzero]
  have hfin : Cardinal.lift.{u} #{s : Finset (Fin n) // s ∈ L} ≤ κ :=
    (Cardinal.lift_lt_aleph0.2 (Cardinal.mk_lt_aleph0 _)).le.trans hκ
  calc Cardinal.lift.{u} #{s : Finset (Fin n) // s ∈ L} * κ ≤ κ * κ := mul_le_mul_left hfin κ
    _ = κ := Cardinal.mul_eq_self hκ

variable {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {S : SystemShape.{u}}
  {W : WorkingScheme K S} {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))}

/-- A stage of the bounded construction: a subextension `X → U → Y` of `G_L` of the arrow
`sf`/`f`, with its complementary pieces `extra` of `X → U` (aec.tex 4536 "with the preceding
subextension as base"). -/
structure GLSubext (Gd : GLSchemeData W D n L) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y : W.Object μ hμ} (sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (f : PointedSystemMap (Gd.P X) (Gd.P Y)) where
  /-- The intermediate scheme object containing the selected geometric data. -/
  U : W.Object μ hμ
  /-- The system arrow from the source object to the intermediate object. -/
  sg : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ U)
  hsg : W.permitted (X := X) (Y := U) sg
  /-- The system arrow from the intermediate object into the target. -/
  sh : SystemArrow K S (W.asSystem hμ U) (W.asSystem hμ Y)
  hsh : W.permitted (X := U) (Y := Y) sh
  /-- The geometric arrow associated with the first system arrow. -/
  g : GeometricArrow K (Gd.G X) (Gd.G U)
  /-- The pointed system map associated with the second arrow. -/
  h : PointedSystemMap (Gd.P U) (Gd.P Y)
  /-- The sets of extra points carried at the selected faces of the intermediate object. -/
  extra : ∀ s, s ∈ L → Set ((Gd.G U).vertex s).carrier
  sub : GLSubextension K S W Gd sf sg sh f g h extra

namespace GLSubext

variable {Gd : GLSchemeData W D n L} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
  {X Y : W.Object μ hμ} {sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)}
  {f : PointedSystemMap (Gd.P X) (Gd.P Y)}

/-- A later stage: an arrow `U → U'` over `Y` carrying the complementary pieces into the later
complementary pieces. -/
def Le (a b : GLSubext Gd sf f) : Prop :=
  ∃ k : GeometricArrow K (Gd.G a.U) (Gd.G b.U),
    (∀ t, (b.h.onVertex t).comp (k.onVertex t) = a.h.onVertex t) ∧
      ∀ s hs, k.onVertex s '' a.extra s hs ⊆ b.extra s hs

theorem Le.refl (a : GLSubext Gd sf f) : a.Le a :=
  ⟨GeometricArrow.idArrow _, fun t => by ext x; rfl, fun s hs z hz => by
    obtain ⟨x, hx, rfl⟩ := hz; exact hx⟩

theorem Le.trans {a b c : GLSubext Gd sf f} (hab : a.Le b) (hbc : b.Le c) : a.Le c := by
  obtain ⟨k1, hk1, he1⟩ := hab
  obtain ⟨k2, hk2, he2⟩ := hbc
  refine ⟨k1.compArrow k2, fun t => ?_, fun s hs => ?_⟩
  · rw [GeometricArrow.compArrow_onVertex, ← Language.Embedding.comp_assoc, hk2, hk1]
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := hz
    rw [GeometricArrow.compArrow_onVertex]
    exact he2 s hs ⟨k1.onVertex s x, he1 s hs ⟨x, hx, rfl⟩, rfl⟩

/-- The first stage `X → X → Y` with no complementary pieces. -/
noncomputable def base (sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hsf : W.permitted (X := X) (Y := Y) sf) (f : PointedSystemMap (Gd.P X) (Gd.P Y))
    (hfa : SchemeFacesAgreeP f sf (Gd.F X) (Gd.F Y)) : GLSubext Gd sf f where
  U := X
  sg := SystemArrow.refl _
  hsg := W.structural_iso X X _ (W.isStructIso_refl X)
  sh := sf
  hsh := hsf
  g := GeometricArrow.idArrow _
  h := f
  extra := fun _ _ => ∅
  sub := by
    refine ⟨SystemArrow.ext (fun v => by ext x; rfl), fun v => ⟨rfl, fun x => rfl⟩, hfa,
      fun t => by ext c; rfl, fun t => by ext x; rfl, fun s hs => ⟨Set.disjoint_empty _, ?_⟩⟩
    ext z
    simp [GeometricArrow.idArrow, Language.Embedding.refl_apply]

theorem base_extra (sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hsf : W.permitted (X := X) (Y := Y) sf) (f : PointedSystemMap (Gd.P X) (Gd.P Y))
    (hfa : SchemeFacesAgreeP f sf (Gd.F X) (Gd.F Y)) (s : Finset (Fin n)) (hs : s ∈ L) :
    (base sf hsf f hfa).extra s hs = ∅ := rfl

end GLSubext


variable (K S W) (Gd : GLSchemeData W D n L)

/-- **Successor step** (aec.tex 4536 "include its entries successively by this finite
construction, with the preceding subextension as base"): the finite assertion applied to the
arrow `U → Y` of the current stage `a` covers one more entry `y` of `Y`; composing gives a later
stage whose new complementary pieces are finite. -/
abbrev BoundedSuccStep (T : Set Cardinal.{u}) (hT : Tail W.eligible T) : Prop :=
  ∀ μ (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (_hsf : W.permitted (X := X) (Y := Y) sf) (f : PointedSystemMap (Gd.P X) (Gd.P Y)),
    SchemeFacesAgreeP f sf (Gd.F X) (Gd.F Y) →
    ∀ (a : GLSubext Gd sf f) (t : Finset (Fin n)) (y : ((Gd.G Y).vertex t).carrier),
      ∃ (b : GLSubext Gd sf f) (k : GeometricArrow K (Gd.G a.U) (Gd.G b.U)),
        (∀ t, (b.h.onVertex t).comp (k.onVertex t) = a.h.onVertex t) ∧
        (∀ s hs, k.onVertex s '' a.extra s hs ⊆ b.extra s hs) ∧
        (∀ s hs, (b.extra s hs \ k.onVertex s '' a.extra s hs).Finite) ∧
        ∃ x, b.h.onVertex t x = y

/-- **Limit step** (aec.tex 4536 "and take unions at limit stages"; Lemma 11.5, 4362 "Same-level
chains of total size the level have unions in G_L, with the common-upperbound clause"; proof
4368 "extend witnessing pieces successively using Lemma 11.4, and take their unions at limit
stages"): a well-ordered chain of at most `µ` stages has an upper stage whose complementary
pieces are the union of the images of the earlier ones. -/
abbrev BoundedLimitStep (T : Set Cardinal.{u}) (hT : Tail W.eligible T) : Prop :=
  ∀ μ (hμ : μ ∈ T) (X Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (_hsf : W.permitted (X := X) (Y := Y) sf) (f : PointedSystemMap (Gd.P X) (Gd.P Y)),
    SchemeFacesAgreeP f sf (Gd.F X) (Gd.F Y) →
    ∀ (J : Type u) [LinearOrder J] [WellFoundedLT J] [Nonempty J], #J ≤ μ →
    ∀ c : J → GLSubext Gd sf f, (∀ i j, i ≤ j → (c i).Le (c j)) →
      ∃ b : GLSubext Gd sf f, (∀ j, (c j).Le b) ∧
        ∀ s hs y, y ∈ b.extra s hs → ∃ j, ∃ k : GeometricArrow K (Gd.G (c j).U) (Gd.G b.U),
          (∀ t, (b.h.onVertex t).comp (k.onVertex t) = (c j).h.onVertex t) ∧
            ∃ x ∈ (c j).extra s hs, k.onVertex s x = y


variable {K S W Gd}


end
end AEC
