/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part7Exhaustion
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part7OrbitBound
public import LeanPool.AbstractElementaryCategoricity.Section5.EligibleSubclass

/-!
- result: Proposition 11.7 (Stage B10, first part): the geometric pre-scheme as an input of the
  first route of Proposition 5.8
- source: source/openai-tex/build/sections/11-geometric-systems.tex:449-456
- excerpt: "We now apply the first route of Proposition 5.8. Its structural hypothesis is Lemma
  11.5; its presentation and mixed downward-closure hypotheses are Proposition 11.6 and the
  preceding paragraph. Categoricity is the input assumption, and the required arity-by-arity
  reversal and uniform orbit bounds were proved above. Thus the proposition applies to the
  actual system arrows, including their relative-basis condition."

**Organisation.**
- `GLPreScheme.orbit_bound`: the uniform orbit bound (`infra_11_7_orbit_bound`, stated for the
  automorphism orbits of one system) for families of lists in the objects of a level of the
  pre-scheme: categoricity moves all the lists into one object.
- `GLPreScheme.routeScheme`: the pre-scheme above a threshold `b` as a `RouteScheme`. The
  clauses that hold above thresholds or need the standing hypotheses (categoricity, mixed
  downward closure, reversal, the orbit bound, the finite character of arrows) are arguments;
  they are supplied in `infra_11_7_assemble_package`.
- `EligibleSubclass.strictlyClosedUnder`: Convention 5.3 (`AEC/Section5/text.md:60`), "For a
  fixed definable bound function, choose successive members of T beyond all its values on the
  ordinals below the previous member, and take their countable supremum. This gives arbitrarily
  large members of T strictly closed under that bound. The intersection with the bound-closure
  class is still closed under strictly increasing countable suprema."
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- **Convention 5.3, closure under a bound.** The members of an eligible subclass that are
strictly closed under a cardinal function form an eligible subclass. -/
theorem EligibleSubclass.strictlyClosedUnder {S T : Set Cardinal.{u}}
    (h : EligibleSubclass S T) (g : Cardinal.{u} → Cardinal.{u}) :
    EligibleSubclass S {μ ∈ T | ∀ σ < μ, g σ < μ} := by
  classical
  obtain ⟨hsub, hunb, hsup⟩ := h
  have hle : ∀ (f : ℕ → Cardinal.{u}) n, f n ≤ sSup (Set.range f) := fun f n =>
    le_csSup bddAbove_of_small (Set.mem_range_self n)
  let U : Cardinal.{u} → Cardinal.{u} := fun c => ⨆ τ : Set.Iic c, g τ.val
  have hU : ∀ c σ, σ ≤ c → g σ ≤ U c := fun c σ hσ =>
    le_ciSup (f := fun τ : Set.Iic c => g τ.val) bddAbove_of_small ⟨σ, hσ⟩
  refine ⟨fun μ hμ => hsub hμ.1, fun κ => ?_, ⟨fun f hf hs => ?_⟩⟩
  · let c : ℕ → Cardinal.{u} := fun n => Nat.rec (Classical.choose (hunb κ))
      (fun _ c => Classical.choose (hunb (Order.succ (c ⊔ U c)))) n
    have hcT : ∀ n, c n ∈ T := by
      intro n
      cases n with
      | zero => exact (Classical.choose_spec (hunb κ)).2
      | succ n => exact (Classical.choose_spec (hunb (Order.succ (c n ⊔ U (c n))))).2
    have hstep : ∀ n, c n ⊔ U (c n) < c (n + 1) := fun n =>
      (Order.lt_succ _).trans_le
        (Classical.choose_spec (hunb (Order.succ (c n ⊔ U (c n))))).1
    have hmono : StrictMono c :=
      strictMono_nat_of_lt_succ fun n => le_sup_left.trans_lt (hstep n)
    refine ⟨sSup (Set.range c), (Classical.choose_spec (hunb κ)).1.trans (hle c 0),
      hsup.sup c hcT hmono, fun σ hσ => ?_⟩
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (lt_csSup_iff bddAbove_of_small (Set.range_nonempty c)).1 hσ
    exact ((hU (c n) σ hn.le).trans_lt (le_sup_right.trans_lt (hstep n))).trans_le
      (hle c (n + 1))
  · refine ⟨hsup.sup f (fun n => (hf n).1) hs, fun σ hσ => ?_⟩
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (lt_csSup_iff bddAbove_of_small (Set.range_nonempty f)).1 hσ
    exact ((hf n).2 σ hn).trans_le (hle f n)

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K}
  {n : ℕ} {L : Set (Finset (Fin n))}

/-- **The uniform orbit bound for the pre-scheme** (`AEC/Section11/text.md:116`: "Hence the
system orbits at that arity have a uniform set bound."). At each arity and at all sufficiently
large levels, a family of lists in objects of the level, no one of which is carried to another
by a permitted arrow, has at most `B` members, with `B` independent of the level. -/
theorem GLPreScheme.orbit_bound (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (T : Set Cardinal.{u}) (hcat : ∀ μ ∈ T, GLCategoricalAt D n L μ)
    (P : GLPreScheme D n L) (hPT : P.eligible ⊆ T) (α : Type u) :
    ∃ b B : Cardinal.{u}, ∀ {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible), b ≤ μ →
      ∀ {ι : Type u} (Z : ι → P.Object μ hμ)
        (zs : ∀ i, α → Occurrence K (glShape n) (P.asSystem hμ (Z i))),
        (∀ i j, i ≠ j →
          ¬ ∃ f : SystemArrow K (glShape n) (P.asSystem hμ (Z i)) (P.asSystem hμ (Z j)),
            P.permitted (Z i) (Z j) f ∧
            ∀ a, zs j a = ⟨(zs i a).1, f.onVertex (zs i a).1 (zs i a).2⟩) →
        #ι ≤ B := by
  obtain ⟨b, B, hB⟩ := infra_11_7_orbit_bound K D hD hD0 hls0 hL α
  refine ⟨b ⊔ D.lam0, B, fun {μ} hμ hbμ {ι} Z zs hsep => ?_⟩
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [Cardinal.mk_eq_zero ι]
    exact zero_le
  have cat := hcat μ (hPT hμ)
  have hlarge : ∀ i, (P.face hμ (Z i)).LargeVertices D := fun i =>
    (P.uniform hμ (Z i)).largeVertices (le_sup_right.trans hbμ)
  choose φ hφ using fun i => cat _ _ (P.point hμ (Z i)) (P.point hμ (Z i₀))
    (P.uniform hμ (Z i)) (P.uniform hμ (Z i₀))
  choose ψ hψφ hφψ using fun i => (φ i).exists_inverse hD hls0 (hlarge i) (hφ i)
  refine hB μ (le_sup_left.trans hbμ) cat (P.face hμ (Z i₀)) (P.point hμ (Z i₀))
    (P.uniform hμ (Z i₀))
    (fun i a => ⟨(zs i a).1.down, (φ i).onVertex (zs i a).1.down (zs i a).2⟩) ?_
  rintro i j hij ⟨a, a', -, -, hmatch⟩
  apply hsep i j hij
  let f : SystemArrow K (glShape n) (P.asSystem hμ (Z i)) (P.asSystem hμ (Z j)) :=
    SystemArrow.comp (SystemArrow.comp (φ i).toSystemArrow a.toSystemArrow)
      (ψ j).toSystemArrow
  have hf : P.permitted (Z i) (Z j) f :=
    P.comp _ _ (P.comp (X := Z i) (Y := Z i₀) (Z := Z i₀) _ _ ⟨φ i, rfl⟩ ⟨a, rfl⟩) ⟨ψ j, rfl⟩
  refine ⟨f, hf, fun k => ?_⟩
  have key : ∀ (o₁ : Occurrence K (glShape n) (P.asSystem hμ (Z i)))
      (o₂ : Occurrence K (glShape n) (P.asSystem hμ (Z j))),
      (⟨o₁.1.down, a.onVertex o₁.1.down ((φ i).onVertex o₁.1.down o₁.2)⟩ :
        Σ t, ((P.face hμ (Z i₀)).vertex t).carrier) =
        ⟨o₂.1.down, (φ j).onVertex o₂.1.down o₂.2⟩ →
      o₂ = ⟨o₁.1, f.onVertex o₁.1 o₁.2⟩ := by
    rintro ⟨⟨t⟩, x⟩ ⟨⟨t'⟩, y⟩ h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp h
    have h' : a.onVertex t ((φ i).onVertex t x) = (φ j).onVertex t y := eq_of_heq h
    refine congrArg (Sigma.mk (⟨t⟩ : (glShape n).Vertex)) ?_
    exact ((congrArg ((ψ j).onVertex t) h').trans (hψφ j t y)).symm
  exact key (zs i k) (zs j k) (hmatch k)

/-- **The geometric pre-scheme as an input of the first route** (`AEC/Section11/text.md:124`),
at its levels above a threshold `b`. The structural clauses are those of the pre-scheme (Lemma
11.5). Categoricity, mixed downward closure (above `b`), reversal, the orbit bound and the
finite character of the arrow condition (above `b`) are the remaining arguments. -/
noncomputable def GLPreScheme.routeScheme (P : GLPreScheme D n L) (b : Cardinal.{u})
    (hcat : ∀ μ ∈ P.eligible, GLCategoricalAt D n L μ)
    (hdown : ∀ {μ ν : Cardinal.{u}} (hμ : μ ∈ P.eligible) (hν : ν ∈ P.eligible)
      (X : P.Object μ hμ) (ι : Type u)
      (occ : ι → Occurrence K (glShape n) (P.asSystem hμ X)),
      b ≤ ν → ν ≤ μ → #ι ≤ ν →
      ∃ Y : P.Object ν hν, ∃ f : SystemArrow K (glShape n) (P.asSystem hν Y) (P.asSystem hμ X),
        P.permitted Y X f ∧ ∀ i, ∃ y : Occurrence K (glShape n) (P.asSystem hν Y),
          occ i = ⟨y.1, f.onVertex y.1 y.2⟩)
    (hrev : ∀ σ : Cardinal.{u}, ∃ b' : Cardinal.{u}, ∀ {μ : Cardinal.{u}}
      (hμ : μ ∈ P.eligible), b' ≤ μ → ∀ (X Y : P.Object μ hμ)
        (f : SystemArrow K (glShape n) (P.asSystem hμ X) (P.asSystem hμ Y)),
        P.permitted X Y f →
        ∀ (ι : Type u) (xs : ι → Occurrence K (glShape n) (P.asSystem hμ X)), #ι ≤ σ →
          ∃ g : SystemArrow K (glShape n) (P.asSystem hμ Y) (P.asSystem hμ X),
            P.permitted Y X g ∧
            ∀ i, g.onVertex (xs i).1 (f.onVertex (xs i).1 (xs i).2) = (xs i).2)
    (horb : ∀ α : Type u, ∃ b' B : Cardinal.{u}, ∀ {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible),
      b' ≤ μ → ∀ {ι : Type u} (Z : ι → P.Object μ hμ)
        (zs : ∀ i, α → Occurrence K (glShape n) (P.asSystem hμ (Z i))),
        (∀ i j, i ≠ j →
          ¬ ∃ f : SystemArrow K (glShape n) (P.asSystem hμ (Z i)) (P.asSystem hμ (Z j)),
            P.permitted (Z i) (Z j) f ∧
            ∀ a, zs j a = ⟨(zs i a).1, f.onVertex (zs i a).1 (zs i a).2⟩) →
        #ι ≤ B)
    (hloc : ∀ {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible), b ≤ μ → ∀ (X Y : P.Object μ hμ)
      (F : SystemArrow K (glShape n) (P.asSystem hμ X) (P.asSystem hμ Y)),
      (∀ s : Finset (Occurrence K (glShape n) (P.asSystem hμ X)),
        ∃ (κ : Cardinal.{u}) (hκ : κ ∈ P.eligible) (_ : b ≤ κ) (X' Y' : P.Object κ hκ)
          (i : SystemArrow K (glShape n) (P.asSystem hκ X') (P.asSystem hμ X))
          (j : SystemArrow K (glShape n) (P.asSystem hκ Y') (P.asSystem hμ Y))
          (h : SystemArrow K (glShape n) (P.asSystem hκ X') (P.asSystem hκ Y')),
          P.permitted X' X i ∧ P.permitted Y' Y j ∧ P.permitted X' Y' h ∧
          ∀ o ∈ s, ∃ o' : Occurrence K (glShape n) (P.asSystem hκ X'),
            i.occImage o' = o ∧ j.occImage (h.occImage o') = F.occImage o) →
      P.permitted X Y F) :
    RouteScheme K (glShape n) where
  eligible := eligibleTail P.eligible b
  eligible_unbounded := fun κ => by
    obtain ⟨μ, h, hμ⟩ := P.eligible_unbounded (κ ⊔ b)
    exact ⟨μ, le_sup_left.trans h, hμ, le_sup_right.trans h⟩
  eligible_infinite := fun μ hμ => P.eligible_infinite μ hμ.1
  vertex_nonempty := ⟨⟨∅⟩⟩
  Object := fun μ hμ => P.Object μ hμ.1
  nonempty := fun μ hμ => P.nonempty μ hμ.1
  asSystem := fun {μ} hμ X => P.asSystem hμ.1 X
  vertex_card := fun {μ} hμ X v => P.vertex_card hμ.1 X v.down
  permitted := fun {μ ν} {hμ} {hν} X Y f => P.permitted X Y f
  permitted_refl := fun {μ} {hμ} X => P.permitted_refl X
  comp := fun {μ ν ρ} {hμ} {hν} {hρ} {X} {Y} {Z} f g hf hg => P.comp f g hf hg
  coherent := fun {μ ν ρ} {hμ} {hν} {hρ} {X} {Y} {Z} xy xz yz hxz hyz h =>
    P.coherent xy xz yz hxz hyz h
  cat := fun {μ} {hμ} X Y => by
    obtain ⟨f, -⟩ := hcat μ hμ.1 _ _ (P.point hμ.1 X) (P.point hμ.1 Y) (P.uniform hμ.1 X)
      (P.uniform hμ.1 Y)
    exact ⟨f.toSystemArrow, f, rfl⟩
  down := fun {μ ν} hμ hν X ι occ hνμ hι => hdown hμ.1 hν.1 X ι occ hν.2 hνμ hι
  rev := fun σ => by
    obtain ⟨b', h⟩ := hrev σ
    exact ⟨b', fun {μ} hμ hb X Y f hf ι xs hι => h hμ.1 hb X Y f hf ι xs hι⟩
  orb := fun α => by
    obtain ⟨b', B, h⟩ := horb α
    exact ⟨b', B, fun {μ} hμ hb {ι} Z zs hsep => h hμ.1 hb Z zs hsep⟩
  loc := fun {μ} {hμ} X Y F hF => hloc hμ.1 hμ.2 X Y F (fun s => by
    obtain ⟨κ, hκ, X', Y', i, j, h, hi, hj, hh, himp⟩ := hF s
    exact ⟨κ, hκ.1, hκ.2, X', Y', i, j, h, hi, hj, hh, himp⟩)

end
end AEC
