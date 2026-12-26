/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.ApproximationSequence
public import LeanPool.AbstractElementaryCategoricity.Section6.PaddedPlacement
public import LeanPool.AbstractElementaryCategoricity.Section6.OffHitBlock
public import LeanPool.AbstractElementaryCategoricity.Section6.ParameterOrbits
public import LeanPool.AbstractElementaryCategoricity.Section5.PackageClauses
public import LeanPool.AbstractElementaryCategoricity.Section5.Results

/-!
# Uniform approximation sequences (Lemma 6.9)

1:1 Lean gloss of the English support-copy proof (eventual.pdf §6.2; see also Lemma 5.5.md
equivalence clause).

English steps:

1. By the rich-order and padding constructions of Lemmas 5.5 and 5.4, present `A` on a padded
   chart (`exists_denseRichOrder`, `exists_richPaddedOrder`, `lemma_5_4`).
2. Lemma 6.5 places `p` on the well-ordered skeleton (`infra_69_place_type`). The copy
   chain needs the same placement on the padded chart. That is Lemma 6.4's padded
   clause (`infra_69_place_on_fills`): down-set profiles and the `σ⁺` recursion
   `β ↦ 2^β + σ + b`, under the hypothesis that the supremum lies strictly below `μ`
   (`infra69PadRecursionClosed`). A `{D.t, g}`-closure point need not satisfy it.
3. Keep shared old-chart supports; partition other supports by cuts; anchors have size at most
   `σ + ℵ₀` (`ChartSupport`, the pure-order infras below).
4. In each anchor slot, choose `κ` pairwise disjoint convex regions and put a copy of the
   pattern; richness realizes the needed order patterns (English: Lemma 5.5 equivalence).
5. If supports avoid every region, the copy and the original differ by simultaneous disjoint
   block transpositions. Lemma 4.6 (`infra_69_lem61_off_hits`) keeps the natural diagram.
   On `SingleModelData`, `infra_69_off_hit_diagramEq` reads that copy back onto the skeleton
   (`ChartOffHit.readCopy`) and turns the natural diagram into `D(vᵢ, Z) = p↾Z`
   (`OffHitCopyDiagramEq`).
6. Assemble an `ApproximationSequence` (bounded concatenation, `few_exceptions`, subtuples).

Step 4 uses `english_orderPattern_realized_over_old` (cut filling ⇒ pattern realization;
embedding construction in `order_pattern_realized_over_old` may still be pinned). The
constant-family
helpers `TupleOver.InBase` / `ApproximationSequence.ofConstFamily` are
**NOT a Lemma 6.9 proof** (they do not discharge English support-copy). See the section
header below.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}

/-! ## Lemma 5.5 exports (English step 1) -/


open Classical in
/-- Rich padded order at a strong limit (Lemma 5.5, second clause). -/
theorem exists_richPaddedOrder (η : Cardinal.{u}) (hη : aleph0 ≤ η)
    {μ : Cardinal.{u}} (hμ : μ.IsStrongLimit) (hημ : η < μ) :
    ∃ (I : Type u) (_ : LinearOrder I) (_ : IsPadded I),
      #I = μ ∧
      (∀ a b : I, a < b → ∃ c, a < c ∧ c < b) ∧
      ∀ (L R : Set I), #L ≤ η → #R ≤ η → (∀ a ∈ L, ∀ b ∈ R, a < b) →
        ∃ x : I, (∀ a ∈ L, a < x) ∧ (∀ b ∈ R, x < b) :=
  (lemma_5_5 η hη).2 μ hμ hημ

/-! ## English step 4 — pattern richness (Lemma 5.5 equivalence) -/


/-! ## NOT a Lemma 6.9 proof

`TupleOver.InBase` and `ApproximationSequence.ofConstFamily` are constant-family helpers
retained for tests. They are **not** the proof of Lemma 6.9 (which is
`SingleModelData.exists_approximationSequence`). -/


/-! ## Infra board stubs (English Lem 6.9 proof sentences; board `infra_69_*`)

Each theorem quotes one eventual.pdf sentence. Signatures are filled on the corresponding
prove pass; stubs may be `True` until the API bridge for that sentence is wired. -/

open Classical in
/-- **Infra `infra_69_present_padded`:** By Lemmas 5.5 and 5.4, present `A` on a padded dense
order sufficiently saturated for every support size used below.

`η` bounds the support sizes used below (`ℵ₀ ≤ η < μ`), and `μ` is a strong limit so Lemma 5.5
supplies a padded dense order of cardinality `μ`. Every cut of size at most `η` is filled.
Lemma 5.4 realizes that presentation as a scheme object; here `A` itself is that object, since
`HasPresentations` identifies the presentation with every object at `μ`. -/
theorem infra_69_present_padded
    (F : TermTemplate K S) [hpres : HasPresentations W F]
    (_hpack : HasChainUnions W)
    {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (hμSL : μ.IsStrongLimit)
    {η : Cardinal.{u}} (hη : aleph0 ≤ η) (hημ : η < μ)
    (A : W.Object μ hμ) :
    ∃ (I : Type u) (_ : LinearOrder I) (_ : Nonempty I) (_ : IsPadded I),
      #I = μ ∧
      (∀ a b : I, a < b → ∃ c, a < c ∧ c < b) ∧
      (∀ ρ : Cardinal.{u}, ρ ≤ η → OrderFillsCuts ρ I) ∧
      ∃ X : W.Object μ hμ,
        (∀ v, Nonempty (((F.present I).obj v).carrier ≃[K.τ]
          ((W.asSystem hμ X).obj v).carrier)) ∧
        ∀ v, Nonempty (((F.present I).obj v).carrier ≃[K.τ]
          ((W.asSystem hμ A).obj v).carrier) := by
  obtain ⟨I, lo, pad, hIcard, hdense, hcut⟩ := exists_richPaddedOrder η hη hμSL hημ
  have hne : Nonempty I :=
    mk_ne_zero_iff.1 (by
      rw [hIcard]
      exact ne_of_gt (lt_trans aleph0_pos (lt_of_le_of_lt hη hημ)))
  have hfill : ∀ ρ : Cardinal.{u}, ρ ≤ η → OrderFillsCuts ρ I := by
    intro ρ hρ L R hL hR hLR
    exact hcut L R (le_trans hL hρ) (le_trans hR hρ) hLR
  exact ⟨I, lo, hne, pad, hIcard, hdense, hfill,
    ⟨A, fun v => hpres.present_equiv hμ A I hIcard v,
      fun v => hpres.present_equiv hμ A I hIcard v⟩⟩


/-! ## Profile-count cardinals

The padded clause of Lemma 6.4 counts profiles by down-sets, at most `2^{|X| + σ + b}` many,
and iterates `β₀` above the test size, `β_{i+1} = 2^{β_i} + σ + b`, through `i ≤ σ⁺`.
`exists_local_placement` applies to the stage union only when that union is strictly below
the level (`D.t ρ ≤ ‖E(I)‖`). A strong limit kills each single power. The stage-`ω`
supremum is the relative tower `profileTower β₀`. Eligible `μ` is a closure point of
`{D.t, g}`: `exists_closurePoint_ge` builds it as `⨆ n, closureTower t g κ`, one power
set and one `closureBound` per step. If that bound is absorbed by the power set, every
relative tower that starts in `[θ₀, μ)` is cofinal in `μ` (`iSup_profileTower_eq_of_ge`).
Cofinality `ℵ₀` then forces the supremum to equal `μ`; it does not do so for a tower that
stays bounded. The zero bounds are absorbed, the resulting closure point is `ℶ_ω`, and
every infinite `β₀ < ℶ_ω` has relative supremum `ℶ_ω`
(`exists_closurePoint_profileSup_eq`). A start below `θ₀` is a different tower.
`D.t σ ≥ σ⁺` does not escape one power set (`succ_le_two_pow`). -/


open Classical in
/-- **Infra `infra_69_place_on_fills`:** Lemma 6.4, padded clause, at one test size.

English (Lemma 6.4, last sentence): for a padded order that need not be well-ordered, locally
possible coherent prescriptions on every bounded subset, closed under the profile-count growth
of the compact-placement proof, are realized simultaneously at any one specified bounded test
size.

This is the placement `infra_69_support_copy_sequence` consumes. `I` is the padded chart of
`infra_69_present_padded` (dense, `IsPadded`, and, in the caller, `OrderFillsCuts (σ + κ)`).
The conclusion is one `Placement` over that same `I` lifting every joint of size at most
`max σ τ`. `WellFoundedLT I` is not assumed, and `I` is not pretended to be well-ordered.

Two bridges from `infra_69_place_type` do not supply this witness.

* Transport along the skeleton inclusion. `place_type` returns a placement over the
  well-ordered skeleton `s ⊆ I`. `exists_linearOrder_amalgam` pushes that placement along
  `OrderEmbedding.subtype (· ∈ s)` to an extension of `I`, so the old chart can be `I`.
  `Placement.Lifts` does not travel with it: the skeleton lift knows parameters of `E(s)`
  only, while `infra_69_off_hit_diagramEq` quantifies parameters of `E(I)`. An arbitrary
  element of `E(I)` need not lie in the image of `E.map` of the subtype, and freeness that
  would move it is Theorem 6.10, which depends on this chain.
* A split input to the copy. `ChartOffHit.copy` lands in the old chart and
  `embCopy = copy.trans old` lands in the placement order. `readCopy` pulls the moved term
  back along that same old chart, and `infra_69_off_hit_diagramEq` requires
  `H : ChartOffHit I Q.J` with `Q : Placement … I`. Copies in `I \ s` are not on the
  skeleton chart, and a skeleton chart does not fill cuts, so the region step has nowhere
  to put them.

`exists_placement_lifting` and `compact_placement` do not apply: their cut codes take least
elements of subsets of `I`, so they assume `WellFoundedLT I`. Replacing those codes by
down-sets changes the profile bound from `χ` with `χ ^ σ = χ` to `2^{|X| + σ + b}`. One
step of that bound lies below every eligible `μ` (`eligible_pow_lt`,
`profileStep_lt_of_strongLimit`). The iteration through `i ≤ σ⁺` takes a supremum at
stage `ω`, the relative tower `profileTower β₀`. Eligible `μ` is a closure point of
`{D.t, g}`, built by `closureTower`. When `closureBound` is absorbed by one power set,
every relative tower from `β₀` with `θ₀ ≤ β₀ < μ` has supremum `μ`
(`iSup_profileTower_eq_of_ge`): cofinality `ℵ₀` equates that cofinal sequence with `μ`,
and does not do so for a bounded sequence. The zero bounds are absorbed; their closure
point is `ℶ_ω`, and every infinite `β₀` below it fails the strict inequality
(`exists_closurePoint_profileSup_eq`, `not_profileSup_lt_const_closurePoint`). The proved
lower bound `σ⁺ ≤ D.t σ` still lies under `2^σ` (`succ_le_two_pow`), so it does not force
`closureBound` past one power set. The proof is `infra_69_pad_obstruction` under
`infra69PadRecursionClosed`: the `σ⁺`
supremum of `β ↦ 2^β + σ + b` lies strictly below `μ`. That hypothesis is not true of every
`{D.t, g}`-closure point (`iSup_profileTower_eq_of_ge`). `infra_69_pad_exists_closed` shows
strong limits of cofinality `ℵ₀` satisfying it are unbounded.

`TupleOver.InBase` and `ApproximationSequence.ofConstFamily` are not a substitute. -/
theorem infra_69_place_on_fills
    (P : SingleModelData K)
    {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible)
    (base : P.scheme.Object μ hμ)
    (p : TupleOver K oneVertexShape P.scheme hμ base)
    (hνμ : p.ν = μ)
    {σ τ : Cardinal.{u}} (hσ : ℵ₀ ≤ σ) (hσμ : σ < μ) (hidx : #p.idx ≤ σ)
    (_hτ : ℵ₀ ≤ τ) (_hτμ : τ < μ)
    {I : Type u} [LinearOrder I] [Nonempty I] (hI : #I = μ)
    (e : (P.E.obj I).carrier ≃[K.τ] base.model.carrier)
    (incl : Language.Embedding K.τ (P.E.obj I).carrier p.host.model.carrier)
    (d : p.idx → p.host.model.carrier)
    (hstrong : K.Strong incl)
    (_hincl : ∀ a, incl a = (p.incl.onVertex PUnit.unit) (e a))
    (_hd : ∀ a, d a = p.host.val (p.val a))
    (hclosed : infra69PadRecursionClosed σ (max (ls K) ℵ₀)
      (max (max σ τ) (max (ls K) ℵ₀)) μ) :
    ∃ Q : Placement P.E.lab P.E.arity I p.idx,
      ∀ {β : Type u} (ρ : Cardinal.{u}), ℵ₀ ≤ ρ → ρ ≤ max σ τ →
        ∀ (q : β → (P.E.obj I).carrier) (hj : #(p.idx ⊕ β) ≤ ρ),
          Q.Lifts P.E P.D p.host.mem incl d ρ hj q := by
  have : CategoricalUnbounded K := P.D.categoricalUnbounded
  let b : Cardinal.{u} := max (ls K) ℵ₀
  let β₀ : Cardinal.{u} := max (max σ τ) b
  have hb : ℵ₀ ≤ b := le_max_right _ _
  have hσβ : σ ≤ β₀ := (le_max_left σ τ).trans (le_max_left _ _)
  have hbβ : b ≤ β₀ := le_max_right _ _
  have hlab : #P.E.lab ≤ b := by
    have hℓ : #P.E.lab ≤ ls K := by simpa [P.E.ell_eq] using P.E.lab_small
    exact hℓ.trans (le_max_left _ _)
  let γ : Cardinal.{u} := infra69PadRecursion σ b β₀ (Order.succ σ).ord
  have hγ : γ < μ := hclosed
  have hμinf : ℵ₀ ≤ μ := P.aleph0_le hμ
  have hγμ : σ + γ < μ := add_lt_of_lt hμinf hσμ hγ
  have hρinf : ℵ₀ ≤ σ + γ := hσ.trans le_self_add
  have ht : P.D.t (σ + γ) ≤ μ := (P.t_lt hμ hρinf hγμ).le
  have hcardB : Model.card p.host.model = μ := by simpa [hνμ] using p.host.card
  have hcardI : Model.card (P.E.obj I) = μ := P.card_obj_eq hμ I hI
  have hcB : P.D.t (σ + γ) ≤ Model.card p.host.model := ht.trans hcardB.ge
  have hcI : P.D.t (σ + γ) ≤ Model.card (P.E.obj I) := ht.trans hcardI.ge
  have hmemI : K.Mem (P.E.obj I) := orderPresentation_obj_mem P.E I
  have hex : ∀ (β : Type u) (_ : #β ≤ γ) (qv : β → (P.E.obj I).carrier),
      ∃ φ : Language.Embedding K.τ p.host.model.carrier (P.E.obj I).carrier,
        K.Strong φ ∧ ∀ x, φ (incl (qv x)) = qv x :=
    fun β hβ qv => exists_paramFixing (hB := p.host.mem) hstrong (P.categorical hμ)
      hcardB hcardI hρinf ht (hβ.trans (by rw [add_comm]; exact le_self_add)) qv
  choose φ hφ hφp using hex
  have hpres : ∀ {β : Type u} (hβ : #β ≤ γ) (qv : β → (P.E.obj I).carrier)
      (hj : #(p.idx ⊕ β) ≤ σ + γ),
      P.D.same hj p.host.mem hmemI hcB hcI (Sum.elim d (fun x => incl (qv x)))
        (Sum.elim (fun a => φ β hβ qv (d a)) qv) := by
    intro β hβ qv hj
    refine P.D.of_strong hj p.host.mem hmemI hcB hcI _ _ (φ β hβ qv) hρinf (hφ β hβ qv) ?_
    rintro (a | x)
    · rfl
    · exact hφp β hβ qv x
  obtain ⟨Q, hQ⟩ := infra_69_pad_obstruction (E := P.E) (D := P.D) σ b β₀ hσ hb hσβ hbβ
    hidx hlab hcI
    (fun {β} hβ qv => Sum.elim (fun a => φ β hβ qv (d a)) qv)
    (fun {β} hβ qv hβ' => P.D.refl hβ' hmemI hcI qv)
    (fun {β β'} hβ hβ' qv ι hj => by
      have h1 : P.D.same hj p.host.mem hmemI hcB hcI
          (Sum.elim d (fun x => incl (qv (ι x))))
          (fun i => Sum.elim (fun a => φ β hβ qv (d a)) qv (Sum.map id ι i)) := by
        refine P.D.of_strong hj p.host.mem hmemI hcB hcI _ _ (φ β hβ qv) hρinf (hφ β hβ qv) ?_
        rintro (a | x)
        · rfl
        · exact hφp β hβ qv (ι x)
      exact P.D.trans hj hmemI p.host.mem hmemI hcI hcB hcI _ _ _
        (P.D.symm hj p.host.mem hmemI hcB hcI _ _ h1) (hpres hβ' (fun x => qv (ι x)) hj))
  refine ⟨Q, fun {β} ρ hρinf' hρτ qv hj => ?_⟩
  have hβ : #β ≤ β₀ := by
    refine le_trans ?_ (hρτ.trans (le_max_left _ b))
    refine le_trans ?_ hj
    rw [mk_sum, lift_id, lift_id, add_comm]
    exact le_self_add
  have hj0 : #(p.idx ⊕ β) ≤ σ + β₀ := by
    rw [mk_sum, lift_id, lift_id]
    exact add_le_add hidx hβ
  have hJc0 : P.D.t (σ + γ) ≤ Model.card (P.E.obj Q.J) :=
    hcI.trans (mk_le_of_injective (P.E.map Q.f).injective)
  have h1 := SameNaturalDiagram.same hρinf (hQ hβ qv hj0) hJc0 hcI
    (orderPresentation_obj_mem P.E Q.J) hmemI
  simp only [realize_supportTermOf] at h1
  have hbig : Q.Lifts P.E P.D p.host.mem incl d (σ + γ)
      (hj0.trans (add_le_add_right (infra_69_pad_recursion_ge_start σ b β₀ _) σ)) qv := by
    intro hBc' hJc'
    exact P.D.trans (hj0.trans (add_le_add_right
        (infra_69_pad_recursion_ge_start σ b β₀ _) σ)) p.host.mem hmemI
      (orderPresentation_obj_mem P.E Q.J) hBc' hcI hJc' _ _ _
      (hpres (hβ.trans (infra_69_pad_recursion_ge_start σ b β₀ _)) qv _)
      (P.D.symm _ (orderPresentation_obj_mem P.E Q.J) hmemI hJc' hcI _ _ h1)
  have hle : ρ ≤ σ + γ := by
    calc ρ ≤ max σ τ := hρτ
      _ ≤ β₀ := le_max_left _ _
      _ ≤ σ + β₀ := by rw [add_comm]; exact le_self_add
      _ ≤ σ + γ := add_le_add_right (infra_69_pad_recursion_ge_start σ b β₀ _) σ
  have hls : ls K ≤ σ + γ := by
    calc ls K ≤ b := le_max_left _ _
      _ ≤ β₀ := hbβ
      _ ≤ γ := infra_69_pad_recursion_ge_start σ b β₀ _
      _ ≤ σ + γ := by rw [add_comm]; exact le_self_add
  exact hbig.relevel hρinf hρinf' le_rfl hle hls hcB hJc0 hj id

/-! ## Support copies on a linear order (English Lem 6.9, the anchor paragraphs)

`ChartSupport` is the old chart `I ↪o J` together with the supporting positions of a placed
tuple. The infras below are the order combinatorics of those positions. They do not use a
`Placement`. `infra_69_place_type` places `p` over the skeleton of a padded chart, correctly
for queries of size at most `τ`; these combinatorics do not read that placement. -/

open Function Set

open Classical in
/-- A convex subset of a linear order: it contains every point between its members. -/
def IsConvexRegion {α : Type u} [LinearOrder α] (s : Set α) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c, a ≤ c → c ≤ b → c ∈ s

open Classical in
/-- Points lying between two members of `s`. -/
def convexHull {α : Type u} [LinearOrder α] (s : Set α) : Set α :=
  {c | ∃ a ∈ s, ∃ b ∈ s, a ≤ c ∧ c ≤ b}

open Classical in
theorem subset_convexHull {α : Type u} [LinearOrder α] (s : Set α) : s ⊆ convexHull s :=
  fun x hx => ⟨x, hx, x, hx, le_rfl, le_rfl⟩

open Classical in
theorem convexHull_convex {α : Type u} [LinearOrder α] (s : Set α) :
    IsConvexRegion (convexHull s) := by
  intro a ha b hb c hac hcb
  rcases ha with ⟨a1, ha1, -, -, ha1a, -⟩
  rcases hb with ⟨-, -, b2, hb2, -, hbb2⟩
  exact ⟨a1, ha1, b2, hb2, le_trans ha1a hac, le_trans hcb hbb2⟩

open Classical in
theorem convexHull_subset_of_convex {α : Type u} [LinearOrder α] {region s : Set α}
    (hconv : IsConvexRegion region) (hs : s ⊆ region) : convexHull s ⊆ region := by
  intro c hc
  rcases hc with ⟨a, ha, b, hb, hac, hcb⟩
  exact hconv a (hs ha) b (hs hb) c hac hcb

open Classical in
theorem convexHull_disjoint_of_lt {α : Type u} [LinearOrder α] {s t : Set α}
    (h : ∀ a ∈ s, ∀ b ∈ t, a < b) : Disjoint (convexHull s) (convexHull t) := by
  rw [Set.disjoint_left]
  intro z hzS hzT
  rcases hzS with ⟨-, -, b1, hb1, -, hzb1⟩
  rcases hzT with ⟨a2, ha2, -, -, ha2z, -⟩
  exact lt_irrefl z (lt_of_le_of_lt hzb1 (lt_of_lt_of_le (h b1 hb1 a2 ha2) ha2z))

open Classical in
/-- Supporting positions of one placed tuple over an old chart. -/
structure ChartSupport (I J : Type u) [LinearOrder I] [LinearOrder J] where
  /-- The old chart inside the placement order. -/
  old : I ↪o J
  /-- Positions used by the placed tuple. -/
  support : Set J

namespace ChartSupport

variable {I J : Type u} [LinearOrder I] [LinearOrder J]
  (C : ChartSupport I J)

open Classical in
/-- Supporting positions that already lie on the old chart. -/
def shared : Set J := C.support ∩ Set.range (⇑C.old)

open Classical in
/-- Supporting positions off the old chart. -/
def unshared : Set J := C.support \ Set.range (⇑C.old)

open Classical in
theorem unshared_subset_support : C.unshared ⊆ C.support := fun _ h => h.1

open Classical in
/-- The same strict cut over every old position. -/
def SameCut (x y : J) : Prop :=
  ∀ i : I, C.old i < x ↔ C.old i < y

open Classical in
theorem sameCut_refl (x : J) : C.SameCut x x := fun _ => Iff.rfl

open Classical in
theorem sameCut_symm {x y : J} (h : C.SameCut x y) : C.SameCut y x :=
  fun i => (h i).symm

open Classical in
theorem sameCut_trans {x y z : J} (hxy : C.SameCut x y) (hyz : C.SameCut y z) :
    C.SameCut x z :=
  fun i => (hxy i).trans (hyz i)

open Classical in
theorem exists_separator {x y : J} (h : ¬ C.SameCut x y) :
    ∃ i : I, (C.old i < x) ≠ (C.old i < y) := by
  by_contra h'
  push Not at h'
  exact h fun i => Iff.of_eq (h' i)

open Classical in
/-- Pairs of unshared positions that lie in different strict cuts. -/
def sepIndex : Type u :=
  {p : J × J // p.1 ∈ C.unshared ∧ p.2 ∈ C.unshared ∧ ¬ C.SameCut p.1 p.2}

open Classical in
/-- One old position separating a pair of distinct cuts. -/
noncomputable def sepAt (p : C.sepIndex) : I :=
  Classical.choose (C.exists_separator p.property.2.2)

open Classical in
theorem sepAt_spec (p : C.sepIndex) :
    (C.old (C.sepAt p) < p.val.1) ≠ (C.old (C.sepAt p) < p.val.2) :=
  Classical.choose_spec (C.exists_separator p.property.2.2)

open Classical in
/-- Images of the chosen separators. -/
noncomputable def sepImage : Set J :=
  Set.range fun p : C.sepIndex => C.old (C.sepAt p)

open Classical in
/-- Shared supports together with one separator for each pair of distinct cuts. -/
noncomputable def anchors : Set J := C.shared ∪ C.sepImage

open Classical in
theorem exists_old_index {a : J} (ha : a ∈ C.anchors) : ∃ i : I, C.old i = a := by
  rcases ha with hsh | hsep
  · exact hsh.2
  · rcases hsep with ⟨_p, rfl⟩
    exact ⟨C.sepAt _, rfl⟩


open Classical in
/-- Old indices of anchors strictly to the left of `x`. -/
def anchorLeft (x : J) : Set I :=
  {i | C.old i ∈ C.anchors ∧ C.old i < x}

open Classical in
/-- Old indices of anchors strictly to the right of `x`. -/
def anchorRight (x : J) : Set I :=
  {i | C.old i ∈ C.anchors ∧ x < C.old i}

open Classical in
/-- Old positions that compare with every anchor the way `x` does. -/
def slotCarrier (x : J) : Set I :=
  {i | ∀ a ∈ C.anchors, a < C.old i ↔ a < x}

open Classical in
/-- A point of `I` lying in the anchor slot of `x`. -/
structure InAnchorSlot (x : J) (z : I) : Prop where
  aboveLeft : ∀ a ∈ C.anchorLeft x, a < z
  belowRight : ∀ b ∈ C.anchorRight x, z < b

open Classical in
theorem anchorSide_card_le (x : J) :
    #(C.anchorLeft x) ≤ #C.anchors ∧ #(C.anchorRight x) ≤ #C.anchors := by
  refine ⟨mk_le_of_injective (f := fun a : C.anchorLeft x =>
      (⟨C.old a.val, a.property.1⟩ : C.anchors)) ?_,
    mk_le_of_injective (f := fun a : C.anchorRight x =>
      (⟨C.old a.val, a.property.1⟩ : C.anchors)) ?_⟩
  · intro a b h
    exact Subtype.ext (C.old.injective (congrArg Subtype.val h))
  · intro a b h
    exact Subtype.ext (C.old.injective (congrArg Subtype.val h))

open Classical in
theorem slot_of_inAnchor {x : J} (hx : x ∈ C.unshared) {z : I}
    (hz : C.InAnchorSlot x z) : z ∈ C.slotCarrier x := by
  intro a ha
  obtain ⟨i, hi⟩ := C.exists_old_index ha
  have hne : a ≠ x := by
    intro heq
    exact hx.2 ⟨i, hi.trans heq⟩
  rcases lt_trichotomy a x with hax | heq | hxa
  · have hiL : i ∈ C.anchorLeft x := ⟨by simpa [hi] using ha, by simpa [hi] using hax⟩
    have hbelow : a < C.old z := by
      simpa [hi] using (C.old.lt_iff_lt).mpr (hz.aboveLeft i hiL)
    exact iff_of_true hbelow hax
  · exact absurd heq hne
  · have hiR : i ∈ C.anchorRight x := ⟨by simpa [hi] using ha, by simpa [hi] using hxa⟩
    have hnot : ¬ a < C.old z := by
      have hzlt : C.old z < a := by
        simpa [hi] using (C.old.lt_iff_lt).mpr (hz.belowRight i hiR)
      exact not_lt_of_gt hzlt
    exact iff_of_false hnot (not_lt_of_gt hxa)

open Classical in
/-- The cut setoid of a set of positions, over the whole old order. -/
def cutSetoid (S : Set J) : Setoid S where
  r x y := C.SameCut x.val y.val
  iseqv := ⟨fun x => C.sameCut_refl x.val, fun h => C.sameCut_symm h,
    fun h₁ h₂ => C.sameCut_trans h₁ h₂⟩

open Classical in
/-- Clusters of unshared supports: one class for each strict cut. -/
abbrev Cluster : Type u := Quotient (C.cutSetoid C.unshared)

open Classical in
/-- The class of an unshared supporting position. -/
def clusterMk (x : C.unshared) : C.Cluster :=
  Quotient.mk (C.cutSetoid C.unshared) x

variable {κIndex : Type u} [LinearOrder κIndex]

open Classical in
/-- Data of one point chosen in an anchor slot, strictly above the points already chosen. -/
structure RegionPointSpec (x : J) (i : κIndex) (prev : ∀ j : κIndex, j < i → I) (z : I) :
    Prop where
  slot : C.InAnchorSlot x z
  abovePrev : ∀ j, (hj : j < i) → prev j hj < z

open Classical in
theorem exists_regionPoint_step {η : Cardinal.{u}} (hη : ℵ₀ ≤ η)
    (hanchors : #C.anchors ≤ η) (hidx : #κIndex ≤ η)
    (hfill : OrderFillsCuts η I) (x : J) (i : κIndex)
    (prev : ∀ j : κIndex, j < i → I)
    (hprev : ∀ j (hj : j < i), C.InAnchorSlot x (prev j hj)) :
    ∃ z : I, C.RegionPointSpec x i prev z := by
  let prevFun : {j : κIndex // j < i} → I := fun j => prev j.val j.property
  let L : Set I := C.anchorLeft x ∪ Set.range prevFun
  let R : Set I := C.anchorRight x
  have hL : #L ≤ η := by
    have hLeft : #(C.anchorLeft x) ≤ η := (C.anchorSide_card_le x).1.trans hanchors
    have hPrev : #(Set.range prevFun) ≤ η :=
      mk_range_le.trans ((mk_subtype_le (fun j : κIndex => j < i)).trans hidx)
    have hsum : #(C.anchorLeft x) + #(Set.range prevFun) ≤ η := by
      have hle := add_le_add hLeft hPrev
      simpa [add_eq_max hη, max_self] using hle
    exact (mk_union_le _ _).trans hsum
  have hR : #R ≤ η := (C.anchorSide_card_le x).2.trans hanchors
  have hLR : ∀ a ∈ L, ∀ b ∈ R, a < b := by
    intro a ha b hb
    rcases ha with ha | ha
    · exact (C.old.lt_iff_lt).mp (lt_trans ha.2 hb.2)
    · rcases ha with ⟨j, rfl⟩
      exact (hprev j.val j.property).belowRight b hb
  obtain ⟨z, hzL, hzR⟩ := hfill L R hL hR hLR
  refine ⟨z, ?_, ?_⟩
  · refine ⟨fun a ha => hzL a (Or.inl ha), fun b hb => hzR b hb⟩
  · intro j hj
    exact hzL (prev j hj) (Or.inr ⟨⟨j, hj⟩, rfl⟩)

open Classical in
/-- The `i`th point of a `κ`-sequence in the anchor slot of `x`, chosen by cut filling. -/
noncomputable abbrev regionPoint {η : Cardinal.{u}} (hfill : OrderFillsCuts η I) (x : J)
    [WellFoundedLT κIndex] : κIndex → I :=
  WellFoundedLT.fix fun i prev =>
    if h : ∃ z : I, C.RegionPointSpec x i prev z then
      Classical.choose h
    else
      Classical.choice (orderFillsCuts_nonempty hfill)

open Classical in
theorem regionPoint_spec {η : Cardinal.{u}} (hη : ℵ₀ ≤ η)
    (hanchors : #C.anchors ≤ η) (hidx : #κIndex ≤ η)
    (hfill : OrderFillsCuts η I) (x : J)
    [WellFoundedLT κIndex] (i : κIndex) :
    C.RegionPointSpec x i (fun j _ => C.regionPoint hfill x j) (C.regionPoint hfill x i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hex : ∃ z : I, C.RegionPointSpec x i (fun j _ => C.regionPoint hfill x j) z :=
      C.exists_regionPoint_step hη hanchors hidx hfill x i
        (fun j hj => C.regionPoint hfill x j) (fun j hj => (ih j hj).slot)
    unfold regionPoint
    rw [WellFoundedLT.fix_eq]
    have hpick :
        (if h : ∃ z : I, C.RegionPointSpec x i (fun j _ => C.regionPoint hfill x j) z then
            Classical.choose h
          else Classical.choice (orderFillsCuts_nonempty hfill)) =
        Classical.choose hex :=
      dite_eq_left hex
    rw [hpick]
    exact Classical.choose_spec hex

open Classical in
/-- Unshared positions in the strict cut of `x`. -/
def clusterAt (x : J) : Set J :=
  {y | y ∈ C.unshared ∧ C.SameCut x y}

open Classical in
/-- Old indices of anchor positions. An abbreviation, so the subtype linear order is found. -/
noncomputable abbrev anchorIdx : Type u := {i : I // C.old i ∈ C.anchors}

open Classical in
/-- Anchors together with one unshared cluster, in the order induced from `J`. -/
noncomputable def patternCarrier (x : J) : Set J := C.anchors ∪ C.clusterAt x

open Classical in
/-- The anchor indices, as an order embedding into the pattern carrier. -/
def anchorIncl (x : J) : C.anchorIdx ↪o ↥(C.patternCarrier x) :=
  OrderEmbedding.ofStrictMono (fun i => ⟨C.old i.val, Or.inl i.property⟩) fun _a _b hab =>
    Subtype.coe_lt_coe.mp
      ((C.old.lt_iff_lt).mpr (Subtype.coe_lt_coe.mpr hab))

open Classical in
/-- Cardinality of the anchor set. The infra wrapper is `infra_69_anchor_bound`. -/
theorem anchor_card_le {σ : Cardinal.{u}} (hσ : ℵ₀ ≤ σ) (hsup : #C.support ≤ σ) :
    #C.anchors ≤ σ + ℵ₀ := by
  have hshared : #C.shared ≤ σ :=
    (mk_le_mk_of_subset (fun _ hx => mem_of_mem_inter_left hx)).trans hsup
  have hidx : #C.sepIndex ≤ σ := by
    let f : C.sepIndex → C.support × C.support := fun p =>
      (⟨p.val.1, p.property.1.1⟩, ⟨p.val.2, p.property.2.1.1⟩)
    have hinj : Function.Injective f := by
      intro p q h
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg (fun z : C.support × C.support => (z.1 : J)) h
      · exact congrArg (fun z : C.support × C.support => (z.2 : J)) h
    have hprod : #(C.support × C.support) = #C.support * #C.support := by
      simp [mk_prod]
    have hmul : #C.support * #C.support ≤ σ := by
      simpa [mul_eq_self hσ] using mul_le_mul' hsup hsup
    exact (mk_le_of_injective hinj).trans (by rw [hprod]; exact hmul)
  have himg : #C.sepImage ≤ σ := mk_range_le.trans hidx
  have hunion : #(C.shared ∪ C.sepImage : Set J) ≤ #C.shared + #C.sepImage :=
    mk_union_le _ _
  have hsum : #C.shared + #C.sepImage ≤ σ := by
    simpa [add_eq_max hσ, max_self] using add_le_add hshared himg
  have hanchors : #C.anchors ≤ σ := by
    simpa [ChartSupport.anchors] using hunion.trans hsum
  exact hanchors.trans (self_le_add_right σ ℵ₀)

open Classical in
theorem anchorIdx_card_le {σ κ : Cardinal.{u}} (hσ : ℵ₀ ≤ σ) (hκ : ℵ₀ ≤ κ)
    (hsup : #C.support ≤ σ) : #C.anchorIdx ≤ σ + κ := by
  have hinj : Function.Injective (fun i : C.anchorIdx => (⟨C.old i.val, i.property⟩ : C.anchors)) :=
    fun a b h => Subtype.ext (C.old.injective (congrArg Subtype.val h))
  have hpre : #C.anchorIdx ≤ #C.anchors := mk_le_of_injective hinj
  have hAnch : #C.anchors ≤ σ + ℵ₀ := C.anchor_card_le hσ hsup
  exact hpre.trans (hAnch.trans (add_le_add le_rfl hκ))

open Classical in
theorem clusterAt_subset_support (x : J) : C.clusterAt x ⊆ C.support :=
  fun _ h => C.unshared_subset_support h.1

open Classical in
theorem clusterAt_card_le {σ κ : Cardinal.{u}} (_hσ : ℵ₀ ≤ σ) (_hκ : ℵ₀ ≤ κ)
    (hsup : #C.support ≤ σ) (x : J) : #(C.clusterAt x) ≤ σ + κ :=
  (mk_le_mk_of_subset (C.clusterAt_subset_support x)).trans
    (hsup.trans (self_le_add_right σ κ))

open Classical in
theorem mem_range_anchorIncl {x : J} {z : ↥(C.patternCarrier x)} :
    z ∈ Set.range (⇑(C.anchorIncl x)) ↔ z.val ∈ C.anchors := by
  constructor
  · rintro ⟨i, rfl⟩
    exact i.property
  · intro hz
    obtain ⟨i, hi⟩ := C.exists_old_index hz
    have hiMem : C.old i ∈ C.anchors := by simpa [hi] using hz
    refine ⟨⟨i, hiMem⟩, ?_⟩
    exact Subtype.ext hi

open Classical in
theorem patternAdded_subset_cluster {x : J} {z : ↥(C.patternCarrier x)}
    (hz : z ∉ Set.range (⇑(C.anchorIncl x))) : z.val ∈ C.clusterAt x := by
  have hnot : z.val ∉ C.anchors := fun ha => hz ((C.mem_range_anchorIncl).mpr ha)
  rcases z.property with h | h
  · exact absurd h hnot
  · exact h

open Classical in
theorem patternAdded_card_le {σ κ : Cardinal.{u}} (hσ : ℵ₀ ≤ σ) (hκ : ℵ₀ ≤ κ)
    (hsup : #C.support ≤ σ) (x : J) :
    #(Set.diff Set.univ (Set.range (⇑(C.anchorIncl x)))) ≤ σ + κ := by
  let emb := C.anchorIncl x
  let f : ↥(Set.diff Set.univ (Set.range (⇑emb))) → C.clusterAt x := fun z =>
    ⟨z.val.val, C.patternAdded_subset_cluster z.property.2⟩
  have hinj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun w : C.clusterAt x => (w : J)) h
  exact (mk_le_of_injective hinj).trans (C.clusterAt_card_le hσ hκ hsup x)

open Classical in
/-- The order pattern of one cluster over the anchors. Old and added parts have size at most
`σ + κ`. -/
def clusterPattern {σ κ : Cardinal.{u}} (hσ : ℵ₀ ≤ σ) (hκ : ℵ₀ ≤ κ)
    (hsup : #C.support ≤ σ) (x : J) :
    OrderPattern (σ + κ) C.anchorIdx ↥(C.patternCarrier x) where
  emb := C.anchorIncl x
  card_old := C.anchorIdx_card_le hσ hκ hsup
  cardAdded := C.patternAdded_card_le hσ hκ hsup x

open Classical in
theorem slotCarrier_convex (x : J) : IsConvexRegion (C.slotCarrier x) := by
  intro a ha b hb c hac hcb u hu
  by_cases hux : u < x
  · have hua : u < C.old a := (ha u hu).2 hux
    exact iff_of_true (lt_of_lt_of_le hua (C.old.monotone hac)) hux
  · have hnotb : ¬ u < C.old b := fun h => hux ((hb u hu).1 h)
    have hnotc : ¬ u < C.old c := fun h => hnotb (lt_of_lt_of_le h (C.old.monotone hcb))
    exact iff_of_false hnotc hux

end ChartSupport


open Classical in
/-- **Infra `infra_69_anchor_bound`:** This gives a bounded anchor set of size at most
`σ + ℵ₀`. -/
theorem infra_69_anchor_bound {I J : Type u} [LinearOrder I] [LinearOrder J]
    (C : ChartSupport I J) {σ : Cardinal.{u}} (hσ : ℵ₀ ≤ σ) (hsup : #C.support ≤ σ) :
    #C.anchors ≤ σ + ℵ₀ :=
  C.anchor_card_le hσ hsup


open Classical in
/-- **Infra `infra_69_disjoint_regions`:** In each such anchor slot, choose `κ` pairwise
disjoint convex regions in the old order.

Each region is a singleton cut-filler of the slot. `η` is large enough for the anchors and
for `κ`, and `I` fills `η`-cuts. -/
theorem infra_69_disjoint_regions {I J : Type u} [LinearOrder I] [LinearOrder J]
    (C : ChartSupport I J) {η κ : Cardinal.{u}} (hη : ℵ₀ ≤ η) (hκle : κ ≤ η)
    (hanchors : #C.anchors ≤ η) (hfill : OrderFillsCuts η I)
    {x : J} (hx : x ∈ C.unshared) (κIndex : Type u) (hκ : #κIndex ≤ κ) :
    ∃ region : κIndex → Set I,
      (∀ i, region i ⊆ C.slotCarrier x) ∧
      (∀ i, IsConvexRegion (region i)) ∧
      (∀ i, (region i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (region i) (region j)) := by
  obtain ⟨lo, wf⟩ := exists_wellFoundedLT κIndex
  let : LinearOrder κIndex := lo
  have : WellFoundedLT κIndex := wf
  have hidx : #κIndex ≤ η := hκ.trans hκle
  let point : κIndex → I := C.regionPoint hfill x
  refine ⟨fun i => {point i}, ?_, ?_, ?_, ?_⟩
  · intro i z hz
    simp only [Set.mem_singleton_iff] at hz
    subst hz
    exact C.slot_of_inAnchor hx (C.regionPoint_spec hη hanchors hidx hfill x i).slot
  · intro i a ha b hb c hac hcb
    simp only [Set.mem_singleton_iff] at ha hb
    subst ha
    subst hb
    have hc : c = point i := le_antisymm hcb hac
    subst hc
    exact Set.mem_singleton _
  · intro i
    exact ⟨point i, rfl⟩
  · intro i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact Set.disjoint_singleton.mpr (ne_of_lt
        ((C.regionPoint_spec hη hanchors hidx hfill x j).abovePrev i hlt))
    · exact absurd heq hij
    · exact Set.disjoint_singleton.mpr (ne_of_gt
        ((C.regionPoint_spec hη hanchors hidx hfill x i).abovePrev j hgt))

open Classical in
/-- **Infra `infra_69_richness_arity`:** The prescribed richness supplies these patterns; its
required arity is bounded in terms of `σ + κ`.

The pattern is one unshared cluster over the anchors. Both parts have cardinality at most
`σ + κ`. `OrderPatternRealized` is the richness hypothesis; on an order that fills cuts it is
`infra_55_pattern_realize`. -/
theorem infra_69_richness_arity {I J : Type u} [LinearOrder I] [LinearOrder J]
    (C : ChartSupport I J) {σ κ : Cardinal.{u}} (hσ : ℵ₀ ≤ σ) (hκ : ℵ₀ ≤ κ)
    (hsup : #C.support ≤ σ) (x : J) (_hx : x ∈ C.unshared) :
    #C.anchorIdx ≤ σ + κ ∧ #(C.clusterAt x) ≤ σ + κ ∧
    ∀ {Q : Type u} [LinearOrder Q], OrderPatternRealized (σ + κ) Q →
      ∀ f : C.anchorIdx ↪o Q,
        ∃ g : ↥(C.patternCarrier x) ↪o Q, ∀ a, g (C.anchorIncl x a) = f a := by
  refine ⟨C.anchorIdx_card_le hσ hκ hsup, C.clusterAt_card_le hσ hκ hsup x, ?_⟩
  intro Q _ hreal f
  exact hreal (C.clusterPattern hσ hκ hsup x) f

/-! ### Copies of one cluster (`infra_69_copy_cluster`)

The carrier is the lexicographic sum of the left anchors, one seed and one copy of the cluster
for each index, and the right anchors. `OrderPatternRealized` extends the embedding of the
anchors and the seeds. -/

namespace SupportCopy

open Classical in
/-- The original and newly copied positions classified by their parts of the enlarged order. -/
inductive Pos (κIndex Cluster Left Right : Type u) where
  | left (a : Left)
  | seed (i : κIndex)
  | copy (i : κIndex) (y : Cluster)
  | right (a : Right)

open Classical in
/-- The positions already present before adjoining copies. -/
inductive Old (κIndex Left Right : Type u) where
  | left (a : Left)
  | seed (i : κIndex)
  | right (a : Right)

section

variable {κIndex Cluster Left Right : Type u}
  [LinearOrder κIndex] [LinearOrder Cluster] [LinearOrder Left] [LinearOrder Right]

open Classical in
/-- The lexicographic code used to order positions of the enlarged support. -/
abbrev Code (κIndex Cluster Left Right : Type u) : Type u :=
  (Left ⊕ₗ (κIndex ×ₗ (PUnit.{u + 1} ⊕ₗ Cluster))) ⊕ₗ Right

open Classical in
/-- The lexicographic code of positions in the old support. -/
abbrev OldCode (κIndex Left Right : Type u) := (Left ⊕ₗ κIndex) ⊕ₗ Right

open Classical in
/-- Include an old position among the positions of the enlarged support. -/
def includeOld : Old κIndex Left Right → Pos κIndex Cluster Left Right
  | .left a => .left a
  | .seed i => .seed i
  | .right a => .right a

open Classical in
/-- Represent each enlarged position by its code in the lexicographic order. -/
def encode : Pos κIndex Cluster Left Right → Code κIndex Cluster Left Right
  | .left a => toLex (Sum.inl (toLex (Sum.inl a)))
  | .seed i =>
      toLex (Sum.inl (toLex (Sum.inr (toLex (i, toLex (Sum.inl (PUnit.unit : PUnit.{u + 1})))))))
  | .copy i y =>
      toLex (Sum.inl (toLex (Sum.inr (toLex (i, toLex (Sum.inr y))))))
  | .right a => toLex (Sum.inr a)

open Classical in
/-- Recover a position from its lexicographic code. -/
def decode (c : Code κIndex Cluster Left Right) : Pos κIndex Cluster Left Right :=
  match ofLex c with
  | Sum.inl inner =>
      match ofLex inner with
      | Sum.inl a => .left a
      | Sum.inr mid =>
          match ofLex (ofLex mid).2 with
          | Sum.inl _ => .seed (ofLex mid).1
          | Sum.inr y => .copy (ofLex mid).1 y
  | Sum.inr b => .right b

open Classical in
omit [LinearOrder κIndex] [LinearOrder Cluster] [LinearOrder Left] [LinearOrder Right] in
theorem decode_encode (p : Pos κIndex Cluster Left Right) : decode (encode p) = p := by
  cases p <;> simp [decode, encode, ofLex_toLex]

open Classical in
omit [LinearOrder κIndex] [LinearOrder Cluster] [LinearOrder Left] [LinearOrder Right] in
theorem encode_injective :
    Function.Injective (encode : Pos κIndex Cluster Left Right → Code κIndex Cluster Left Right) :=
  fun a b h => by simpa [decode_encode] using congrArg decode h

open Classical in
/-- Anchors and seeds, with no cluster coordinate. The order on `Old` does not depend on `Cluster`.
-/
def encodeOld : Old κIndex Left Right → OldCode κIndex Left Right
  | .left a => toLex (Sum.inl (toLex (Sum.inl a)))
  | .seed i => toLex (Sum.inl (toLex (Sum.inr i)))
  | .right a => toLex (Sum.inr a)

open Classical in
/-- Recover the old position represented by an old code. -/
def decodeOld (c : OldCode κIndex Left Right) : Old κIndex Left Right :=
  match ofLex c with
  | Sum.inl inner =>
      match ofLex inner with
      | Sum.inl a => .left a
      | Sum.inr i => .seed i
  | Sum.inr b => .right b

open Classical in
omit [LinearOrder κIndex] [LinearOrder Left] [LinearOrder Right] in
theorem decodeOld_encode (o : Old κIndex Left Right) : decodeOld (encodeOld o) = o := by
  cases o <;> simp [decodeOld, encodeOld, ofLex_toLex]

open Classical in
omit [LinearOrder κIndex] [LinearOrder Left] [LinearOrder Right] in
theorem encodeOld_injective :
    Function.Injective (encodeOld : Old κIndex Left Right → OldCode κIndex Left Right) :=
  fun a b h => by simpa [decodeOld_encode] using congrArg decodeOld h

open Classical in
noncomputable instance : LinearOrder (Pos κIndex Cluster Left Right) :=
  LinearOrder.lift' (β := Code κIndex Cluster Left Right) encode encode_injective

open Classical in
noncomputable instance : LinearOrder (Old κIndex Left Right) :=
  LinearOrder.lift' encodeOld encodeOld_injective

open Classical in
theorem encode_left_lt_left {a b : Left} :
    encode (Pos.left a : Pos κIndex Cluster Left Right) <
      encode (Pos.left b : Pos κIndex Cluster Left Right) ↔ a < b := by
  simp only [encode]
  rw [Sum.Lex.inl_lt_inl_iff, Sum.Lex.inl_lt_inl_iff]

open Classical in
theorem encode_right_lt_right {a b : Right} :
    encode (Pos.right a : Pos κIndex Cluster Left Right) <
      encode (Pos.right b : Pos κIndex Cluster Left Right) ↔ a < b := by
  simp only [encode]
  rw [Sum.Lex.inr_lt_inr_iff]

open Classical in
theorem encode_seed_lt_seed {i j : κIndex} :
    encode (Pos.seed i : Pos κIndex Cluster Left Right) <
      encode (Pos.seed j : Pos κIndex Cluster Left Right) ↔ i < j := by
  simp only [encode]
  rw [Sum.Lex.inl_lt_inl_iff, Sum.Lex.inr_lt_inr_iff, Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (hij | ⟨-, hunit⟩)
    · exact hij
    · exact absurd (Sum.Lex.inl_lt_inl_iff.mp hunit) (lt_irrefl _)
  · intro hij
    exact Or.inl hij


open Classical in
theorem encode_left_lt_copy (a : Left) (i : κIndex) (y : Cluster) :
    encode (Pos.left a : Pos κIndex Cluster Left Right) <
      encode (Pos.copy i y : Pos κIndex Cluster Left Right) := by
  simp only [encode]
  rw [Sum.Lex.inl_lt_inl_iff]
  exact Sum.Lex.inl_lt_inr _ _

open Classical in
theorem encode_copy_lt_right (i : κIndex) (y : Cluster) (b : Right) :
    encode (Pos.copy i y : Pos κIndex Cluster Left Right) <
      encode (Pos.right b : Pos κIndex Cluster Left Right) := by
  simp only [encode]
  exact Sum.Lex.inl_lt_inr _ _

open Classical in
theorem encode_copy_lt_copy {i j : κIndex} {y y' : Cluster} :
    encode (Pos.copy i y : Pos κIndex Cluster Left Right) <
      encode (Pos.copy j y' : Pos κIndex Cluster Left Right) ↔
        i < j ∨ (i = j ∧ y < y') := by
  simp only [encode]
  rw [Sum.Lex.inl_lt_inl_iff, Sum.Lex.inr_lt_inr_iff, Prod.Lex.toLex_lt_toLex,
    Sum.Lex.inr_lt_inr_iff]

open Classical in
theorem encode_left_lt_seed (a : Left) (i : κIndex) :
    encode (Pos.left a : Pos κIndex Cluster Left Right) <
      encode (Pos.seed i : Pos κIndex Cluster Left Right) := by
  simp only [encode]
  exact (Sum.Lex.inl_lt_inl_iff).2 (Sum.Lex.inl_lt_inr _ _)

open Classical in
theorem encode_left_lt_right (a : Left) (b : Right) :
    encode (Pos.left a : Pos κIndex Cluster Left Right) <
      encode (Pos.right b : Pos κIndex Cluster Left Right) := by
  simp only [encode]
  exact Sum.Lex.inl_lt_inr _ _

open Classical in
theorem encode_seed_lt_right (i : κIndex) (b : Right) :
    encode (Pos.seed i : Pos κIndex Cluster Left Right) <
      encode (Pos.right b : Pos κIndex Cluster Left Right) := by
  simp only [encode]
  exact Sum.Lex.inl_lt_inr _ _

open Classical in
theorem encodeOld_left_lt_left {a b : Left} :
    encodeOld (Old.left a : Old κIndex Left Right) <
      encodeOld (Old.left b : Old κIndex Left Right) ↔ a < b := by
  simp only [encodeOld]
  rw [Sum.Lex.inl_lt_inl_iff, Sum.Lex.inl_lt_inl_iff]

open Classical in
theorem encodeOld_right_lt_right {a b : Right} :
    encodeOld (Old.right a : Old κIndex Left Right) <
      encodeOld (Old.right b : Old κIndex Left Right) ↔ a < b := by
  simp only [encodeOld]
  rw [Sum.Lex.inr_lt_inr_iff]

open Classical in
theorem encodeOld_seed_lt_seed {i j : κIndex} :
    encodeOld (Old.seed i : Old κIndex Left Right) <
      encodeOld (Old.seed j : Old κIndex Left Right) ↔ i < j := by
  simp only [encodeOld]
  rw [Sum.Lex.inl_lt_inl_iff, Sum.Lex.inr_lt_inr_iff]

open Classical in
theorem encodeOld_not_seed_lt_left (i : κIndex) (a : Left) :
    ¬ encodeOld (Old.seed i : Old κIndex Left Right) <
        encodeOld (Old.left a : Old κIndex Left Right) := by
  intro h
  simp only [encodeOld] at h
  rw [Sum.Lex.inl_lt_inl_iff] at h
  exact Sum.Lex.not_inr_lt_inl h

open Classical in
theorem encodeOld_not_right_lt_left (a : Right) (b : Left) :
    ¬ encodeOld (Old.right a : Old κIndex Left Right) <
        encodeOld (Old.left b : Old κIndex Left Right) := by
  intro h
  simp only [encodeOld] at h
  exact Sum.Lex.not_inr_lt_inl h

open Classical in
theorem encodeOld_not_right_lt_seed (a : Right) (i : κIndex) :
    ¬ encodeOld (Old.right a : Old κIndex Left Right) <
        encodeOld (Old.seed i : Old κIndex Left Right) := by
  intro h
  simp only [encodeOld] at h
  exact Sum.Lex.not_inr_lt_inl h

open Classical in
theorem include_strict :
    StrictMono (includeOld : Old κIndex Left Right → Pos κIndex Cluster Left Right) := by
  intro a b hab
  cases a <;> cases b
  · exact encode_left_lt_left.2 (encodeOld_left_lt_left.1 hab)
  · exact encode_left_lt_seed _ _
  · exact encode_left_lt_right _ _
  · exact absurd hab (encodeOld_not_seed_lt_left _ _)
  · exact encode_seed_lt_seed.2 (encodeOld_seed_lt_seed.1 hab)
  · exact encode_seed_lt_right _ _
  · exact absurd hab (encodeOld_not_right_lt_left _ _)
  · exact absurd hab (encodeOld_not_right_lt_seed _ _)
  · exact encode_right_lt_right.2 (encodeOld_right_lt_right.1 hab)

open Classical in
/-- Include the old support into the enlarged support as an order embedding. -/
noncomputable def includeEmb : Old κIndex Left Right ↪o Pos κIndex Cluster Left Right :=
  OrderEmbedding.ofStrictMono includeOld include_strict

open Classical in
theorem oldPoint_strictMono {ι : Type u} [LinearOrder ι] (point : Old κIndex Left Right → ι)
    (hLL : ∀ a b : Left, a < b → point (.left a) < point (.left b))
    (hLS : ∀ a i, point (.left a) < point (.seed i))
    (hLR : ∀ a b, point (.left a) < point (.right b))
    (hSS : ∀ i j, i < j → point (.seed i) < point (.seed j))
    (hSR : ∀ i b, point (.seed i) < point (.right b))
    (hRR : ∀ a b : Right, a < b → point (.right a) < point (.right b)) :
    StrictMono point := by
  intro a b hab
  cases a <;> cases b
  · exact hLL _ _ ((encodeOld_left_lt_left).1 hab)
  · exact hLS _ _
  · exact hLR _ _
  · exact absurd hab (encodeOld_not_seed_lt_left _ _)
  · exact hSS _ _ ((encodeOld_seed_lt_seed).1 hab)
  · exact hSR _ _
  · exact absurd hab (encodeOld_not_right_lt_left _ _)
  · exact absurd hab (encodeOld_not_right_lt_seed _ _)
  · exact hRR _ _ ((encodeOld_right_lt_right).1 hab)

open Classical in
/-- Extract the indices of a newly adjoined position from its enlarged support code. -/
def addedPair (z : {p : Pos κIndex Cluster Left Right // p ∉ Set.range includeOld}) :
    κIndex × Cluster :=
  match z with
  | ⟨.copy i y, _⟩ => (i, y)
  | ⟨.left a, h⟩ => False.elim (h ⟨.left a, rfl⟩)
  | ⟨.seed i, h⟩ => False.elim (h ⟨.seed i, rfl⟩)
  | ⟨.right a, h⟩ => False.elim (h ⟨.right a, rfl⟩)

open Classical in
omit [LinearOrder κIndex] [LinearOrder Cluster] [LinearOrder Left] [LinearOrder Right] in
theorem addedPair_eq (z : {p : Pos κIndex Cluster Left Right // p ∉ Set.range includeOld}) :
    z.val = Pos.copy (addedPair z).1 (addedPair z).2 := by
  cases z with
  | mk p hp =>
    cases p with
    | copy _ _ => rfl
    | left a => exact False.elim (hp ⟨.left a, rfl⟩)
    | seed i => exact False.elim (hp ⟨.seed i, rfl⟩)
    | right a => exact False.elim (hp ⟨.right a, rfl⟩)

open Classical in
theorem patternAdded_card_le :
    #(Set.diff Set.univ (Set.range (⇑(includeEmb :
      Old κIndex Left Right ↪o Pos κIndex Cluster Left Right)))) ≤
      #κIndex * #Cluster := by
  let f : ↥(Set.diff Set.univ (Set.range (⇑(includeEmb :
      Old κIndex Left Right ↪o Pos κIndex Cluster Left Right)))) → κIndex × Cluster :=
    fun z => addedPair ⟨z.val, z.property.2⟩
  have hinj : Function.Injective f := by
    intro z₁ z₂ h
    apply Subtype.ext
    have h₁ := addedPair_eq ⟨z₁.val, z₁.property.2⟩
    have h₂ := addedPair_eq ⟨z₂.val, z₂.property.2⟩
    rw [h₁, h₂]
    exact congrArg (fun q : κIndex × Cluster => Pos.copy q.1 q.2) h
  have hprod : #(κIndex × Cluster) = #κIndex * #Cluster := by simp [mk_prod]
  exact (mk_le_of_injective hinj).trans (le_of_eq hprod)

open Classical in
omit [LinearOrder κIndex] [LinearOrder Left] [LinearOrder Right] in
theorem cardOld_le : #(Old κIndex Left Right) ≤ #Left + (#κIndex + #Right) := by
  let f : Old κIndex Left Right → Left ⊕ (κIndex ⊕ Right)
    | .left a => Sum.inl a
    | .seed i => Sum.inr (Sum.inl i)
    | .right a => Sum.inr (Sum.inr a)
  let g : Left ⊕ (κIndex ⊕ Right) → Old κIndex Left Right
    | .inl a => .left a
    | .inr (.inl i) => .seed i
    | .inr (.inr a) => .right a
  have inverse : Function.LeftInverse g f := by
    intro x
    cases x <;> rfl
  refine (mk_le_of_injective inverse.injective).trans ?_
  simp [mk_sum]

end

end SupportCopy


open Classical in
/-- **Infra `infra_69_copy_cluster`:** In the `i`th region, put a copy of the corresponding
cluster with its internal order.

`infra_69_disjoint_regions` supplies `κ` disjoint convex separators in the anchor slot.
`infra_69_richness_arity` bounds the cluster pattern by `σ + κ`. `OrderPatternRealized`,
which cut filling gives, embeds every index's copy of that cluster into the slot, on the
cut above the increasing `regionPoint` seeds. The landing region of each copy is the convex
hull of its image. -/
theorem infra_69_copy_cluster {I J : Type u} [LinearOrder I] [LinearOrder J]
    (C : ChartSupport I J) {σ κ : Cardinal.{u}} (hσ : ℵ₀ ≤ σ) (hκ : ℵ₀ ≤ κ)
    (hsup : #C.support ≤ σ) (hfill : OrderFillsCuts (σ + κ) I)
    {x : J} (hx : x ∈ C.unshared) (κIndex : Type u) (hκI : #κIndex ≤ κ) :
    ∃ (separator region : κIndex → Set I)
      (copy : κIndex → (↥(C.clusterAt x) ↪o I)),
      (∀ i, separator i ⊆ C.slotCarrier x) ∧
      (∀ i, IsConvexRegion (separator i)) ∧
      (∀ i, (separator i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (separator i) (separator j)) ∧
      (∀ i y, (copy i y : I) ∈ region i) ∧
      (∀ i, region i ⊆ C.slotCarrier x) ∧
      (∀ i, IsConvexRegion (region i)) ∧
      (∀ i j, i ≠ j → Disjoint (region i) (region j)) ∧
      (∀ i y (a : C.anchorIdx),
        (a.val < copy i y ↔ C.old a.val < x) ∧ (copy i y < a.val ↔ x < C.old a.val)) := by
  classical
  obtain ⟨hAnch, hCl, _⟩ := infra_69_richness_arity C hσ hκ hsup x hx
  have hη : ℵ₀ ≤ σ + κ := hσ.trans (self_le_add_right σ κ)
  have hκle : κ ≤ σ + κ := by
    calc
      κ ≤ κ + σ := self_le_add_right κ σ
      _ = σ + κ := add_comm _ _
  have hanchors : #C.anchors ≤ σ + κ :=
    (infra_69_anchor_bound C hσ hsup).trans (add_le_add le_rfl hκ)
  have hidx : #κIndex ≤ σ + κ := hκI.trans hκle
  obtain ⟨lo, wf⟩ := exists_wellFoundedLT κIndex
  let : LinearOrder κIndex := lo
  have : WellFoundedLT κIndex := wf
  obtain ⟨separator, hsepSlot, hsepConv, hsepNe, hsepDisj⟩ :=
    infra_69_disjoint_regions C hη hκle hanchors hfill hx κIndex hκI
  let p : κIndex → I := C.regionPoint hfill x
  have hp_spec := fun i => C.regionPoint_spec hη hanchors hidx hfill x i
  let Left := {a : C.anchorIdx // C.old a.val < x}
  let Right := {a : C.anchorIdx // x < C.old a.val}
  let Cluster := ↥(C.clusterAt x)
  let oldPoint : SupportCopy.Old κIndex Left Right → I
    | .left a => a.val.val
    | .seed i => p i
    | .right b => b.val.val
  have hleft_p : ∀ a : Left, ∀ i, a.val.val < p i := by
    intro a i
    exact (hp_spec i).slot.aboveLeft a.val.val ⟨a.val.property, a.property⟩
  have hp_right : ∀ i, ∀ b : Right, p i < b.val.val := by
    intro i b
    exact (hp_spec i).slot.belowRight b.val.val ⟨b.val.property, b.property⟩
  have hleft_right : ∀ a : Left, ∀ b : Right, a.val.val < b.val.val := by
    intro a b
    exact (C.old.lt_iff_lt).1 (lt_trans a.property b.property)
  have hp_mono : StrictMono p := fun i j hij => (hp_spec j).abovePrev i hij
  have hold : StrictMono oldPoint :=
    SupportCopy.oldPoint_strictMono oldPoint
      (fun a b h => Subtype.coe_lt_coe.mp (Subtype.coe_lt_coe.mp h))
      (fun a i => hleft_p a i)
      (fun a b => hleft_right a b)
      (fun i j hij => hp_mono hij)
      (fun i b => hp_right i b)
      (fun a b h => Subtype.coe_lt_coe.mp (Subtype.coe_lt_coe.mp h))
  let fEmb : SupportCopy.Old κIndex Left Right ↪o I :=
    OrderEmbedding.ofStrictMono oldPoint hold
  have hinjL : Function.Injective (fun a : Left => (a.val : C.anchorIdx)) :=
    fun a b h => Subtype.ext h
  have hinjR : Function.Injective (fun a : Right => (a.val : C.anchorIdx)) :=
    fun a b h => Subtype.ext h
  have hLcard : #Left ≤ σ + κ := (mk_le_of_injective hinjL).trans hAnch
  have hRcard : #Right ≤ σ + κ := (mk_le_of_injective hinjR).trans hAnch
  have hOld : #(SupportCopy.Old κIndex Left Right) ≤ σ + κ := by
    refine (SupportCopy.cardOld_le (κIndex := κIndex) (Left := Left) (Right := Right)).trans ?_
    have hSR : #κIndex + #Right ≤ σ + κ := by
      calc
        #κIndex + #Right ≤ (σ + κ) + (σ + κ) := add_le_add hidx hRcard
        _ = σ + κ := by rw [add_eq_max hη, max_self]
    calc
      #Left + (#κIndex + #Right) ≤ (σ + κ) + (σ + κ) := add_le_add hLcard hSR
      _ = σ + κ := by rw [add_eq_max hη, max_self]
  have hAdded :
      #(Set.diff Set.univ (Set.range (⇑(SupportCopy.includeEmb :
        SupportCopy.Old κIndex Left Right ↪o
          SupportCopy.Pos κIndex Cluster Left Right)))) ≤ σ + κ := by
    refine (SupportCopy.patternAdded_card_le (κIndex := κIndex) (Cluster := Cluster)
      (Left := Left) (Right := Right)).trans ?_
    have hmul : #κIndex * #Cluster ≤ κ * (σ + κ) := mul_le_mul' hκI hCl
    have hmax : κ * (σ + κ) ≤ max κ (σ + κ) := mul_le_max_of_aleph0_le_left hκ
    exact hmul.trans (hmax.trans (by rw [max_eq_right hκle]))
  let pat : OrderPattern (σ + κ) (SupportCopy.Old κIndex Left Right)
      (SupportCopy.Pos κIndex Cluster Left Right) :=
    { emb := SupportCopy.includeEmb
      card_old := hOld
      cardAdded := hAdded }
  have hreal : OrderPatternRealized (σ + κ) I :=
    orderPatternRealized_of_fillsCuts hη hfill
  obtain ⟨g, hg⟩ := hreal pat fEmb
  have hgo : ∀ o, g (SupportCopy.includeEmb o) = oldPoint o := by
    intro o
    simpa [pat, fEmb, OrderEmbedding.coe_ofStrictMono] using hg o
  let copyFun : κIndex → Cluster → I := fun i y => g (SupportCopy.Pos.copy i y)
  have hcopyMono : ∀ i, StrictMono (copyFun i) := by
    intro i y y' hy
    have hlt : (SupportCopy.Pos.copy i y : SupportCopy.Pos κIndex Cluster Left Right) <
        SupportCopy.Pos.copy i y' :=
      SupportCopy.encode_copy_lt_copy.mpr (Or.inr ⟨rfl, hy⟩)
    exact (g.lt_iff_lt).2 hlt
  let copy : κIndex → (Cluster ↪o I) := fun i =>
    OrderEmbedding.ofStrictMono (copyFun i) (hcopyMono i)
  have hbetween : ∀ i j, i < j → ∀ y z, copyFun i y < copyFun j z := by
    intro i j hij y z
    have hlt : (SupportCopy.Pos.copy i y : SupportCopy.Pos κIndex Cluster Left Right) <
        SupportCopy.Pos.copy j z :=
      SupportCopy.encode_copy_lt_copy.mpr (Or.inl hij)
    exact (g.lt_iff_lt).2 hlt
  have hanchor : ∀ i y (a : C.anchorIdx), a.val < copyFun i y ↔ C.old a.val < x := by
    intro i y a
    rcases lt_trichotomy (C.old a.val) x with hL | heq | hR
    · let al : Left := ⟨a, hL⟩
      have henc :
          (SupportCopy.includeEmb (SupportCopy.Old.left al) :
            SupportCopy.Pos κIndex Cluster Left Right) <
            SupportCopy.Pos.copy i y :=
        SupportCopy.encode_left_lt_copy al i y
      have hpt : oldPoint (SupportCopy.Old.left al) < copyFun i y := by
        have hlt : g (SupportCopy.includeEmb (SupportCopy.Old.left al)) < copyFun i y :=
          (g.lt_iff_lt).2 henc
        simpa [hgo (SupportCopy.Old.left al)] using hlt
      have hcoe : oldPoint (SupportCopy.Old.left al) = a.val := rfl
      exact iff_of_true (by simpa [hcoe] using hpt) hL
    · exact absurd heq (fun h => hx.2 ⟨a.val, h⟩)
    · let ar : Right := ⟨a, hR⟩
      have henc : (SupportCopy.Pos.copy i y : SupportCopy.Pos κIndex Cluster Left Right) <
          SupportCopy.includeEmb (SupportCopy.Old.right ar) :=
        SupportCopy.encode_copy_lt_right i y ar
      have hpt : copyFun i y < oldPoint (SupportCopy.Old.right ar) := by
        have hlt : copyFun i y < g (SupportCopy.includeEmb (SupportCopy.Old.right ar)) :=
          (g.lt_iff_lt).2 henc
        simpa [hgo (SupportCopy.Old.right ar)] using hlt
      have hcoe : oldPoint (SupportCopy.Old.right ar) = a.val := rfl
      exact iff_of_false (by
        have : copyFun i y < a.val := by simpa [hcoe] using hpt
        exact not_lt_of_gt this) (not_lt_of_gt hR)
  have hanchorR : ∀ i y (a : C.anchorIdx), copyFun i y < a.val ↔ x < C.old a.val := by
    intro i y a
    rcases lt_trichotomy (C.old a.val) x with hL | heq | hR
    · have hlt : a.val < copyFun i y := (hanchor i y a).mpr hL
      exact iff_of_false (not_lt_of_gt hlt) (not_lt_of_gt hL)
    · exact absurd heq (fun h => hx.2 ⟨a.val, h⟩)
    · let ar : Right := ⟨a, hR⟩
      have henc : (SupportCopy.Pos.copy i y : SupportCopy.Pos κIndex Cluster Left Right) <
          SupportCopy.includeEmb (SupportCopy.Old.right ar) :=
        SupportCopy.encode_copy_lt_right i y ar
      have hpt : copyFun i y < oldPoint (SupportCopy.Old.right ar) := by
        have hlt : copyFun i y < g (SupportCopy.includeEmb (SupportCopy.Old.right ar)) :=
          (g.lt_iff_lt).2 henc
        simpa [hgo (SupportCopy.Old.right ar)] using hlt
      have hcoe : oldPoint (SupportCopy.Old.right ar) = a.val := rfl
      exact iff_of_true (by simpa [hcoe] using hpt) hR
  have hcopySlot : ∀ i y, copyFun i y ∈ C.slotCarrier x := by
    intro i y u hu
    obtain ⟨j, hj⟩ := C.exists_old_index hu
    have hjA : C.old j ∈ C.anchors := by simpa [hj] using hu
    have hcomp : C.old j < C.old (copyFun i y) ↔ j < copyFun i y := C.old.lt_iff_lt
    have hchain := hcomp.trans (hanchor i y ⟨j, hjA⟩)
    simpa [hj] using hchain
  let region : κIndex → Set I := fun i => convexHull (Set.range (copyFun i))
  have hregionSlot : ∀ i, region i ⊆ C.slotCarrier x := by
    intro i
    exact convexHull_subset_of_convex (C.slotCarrier_convex x)
      (fun z hz => by
        rcases hz with ⟨y, rfl⟩
        exact hcopySlot i y)
  have hdisjR : ∀ i j, i ≠ j → Disjoint (region i) (region j) := by
    intro i j hne
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact convexHull_disjoint_of_lt fun a ha b hb => by
        rcases ha with ⟨y, rfl⟩
        rcases hb with ⟨z, rfl⟩
        exact hbetween i j hlt y z
    · exact absurd heq hne
    · exact (convexHull_disjoint_of_lt fun a ha b hb => by
        rcases ha with ⟨y, rfl⟩
        rcases hb with ⟨z, rfl⟩
        exact hbetween j i hgt y z).symm
  refine ⟨separator, region, copy, hsepSlot, hsepConv, hsepNe, hsepDisj, ?_, hregionSlot,
      fun i => convexHull_convex _, hdisjR, ?_⟩
  · intro i y
    exact subset_convexHull _ ⟨y, rfl⟩
  · intro i y a
    exact ⟨by simpa [copy, OrderEmbedding.coe_ofStrictMono] using hanchor i y a,
      by simpa [copy, OrderEmbedding.coe_ofStrictMono] using hanchorR i y a⟩


namespace ChartSupport

variable {I J : Type u} [LinearOrder I] [LinearOrder J] (C : ChartSupport I J)

open Classical in
/-- One point of a cut-cluster. -/
noncomputable def clusterRepPoint (q : C.Cluster) : C.unshared :=
  Classical.choose (Quotient.exists_rep q)

open Classical in
theorem clusterRepPoint_spec (q : C.Cluster) : C.clusterMk (C.clusterRepPoint q) = q :=
  Classical.choose_spec (Quotient.exists_rep q)

open Classical in
/-- Its position in the placement order. -/
noncomputable def clusterRep (q : C.Cluster) : J := (C.clusterRepPoint q).val

open Classical in
theorem clusterRep_injective : Function.Injective C.clusterRep := by
  intro q₁ q₂ h
  have hs : C.clusterRepPoint q₁ = C.clusterRepPoint q₂ := Subtype.ext h
  rw [← C.clusterRepPoint_spec q₁, ← C.clusterRepPoint_spec q₂, hs]

open Classical in
noncomputable instance : LinearOrder C.Cluster :=
  LinearOrder.lift' C.clusterRep C.clusterRep_injective

open Classical in
theorem cluster_lt_iff {q₁ q₂ : C.Cluster} : q₁ < q₂ ↔ C.clusterRep q₁ < C.clusterRep q₂ :=
  Iff.rfl

open Classical in
/-- An anchor lies strictly between two unshared points of different cuts, with the left
point first. -/
theorem exists_anchor_between {y z : C.unshared} (hlt : y.val < z.val)
    (hcut : ¬ C.SameCut y.val z.val) :
    ∃ a : C.anchorIdx, y.val < C.old a.val ∧ C.old a.val < z.val := by
  let p : C.sepIndex := ⟨(y.val, z.val), y.property, z.property, hcut⟩
  have hspec := C.sepAt_spec p
  have ha : C.old (C.sepAt p) ∈ C.anchors := Or.inr ⟨p, rfl⟩
  let a : C.anchorIdx := ⟨C.sepAt p, ha⟩
  have hyne : y.val ≠ C.old a.val := fun h => y.property.2 ⟨a.val, h.symm⟩
  by_cases hy : C.old a.val < y.val
  · have hnot : ¬ C.old a.val < z.val := by
      intro hz
      exact hspec (propext (iff_of_true hy hz))
    exact absurd (hy.trans (hlt.trans_le (le_of_not_gt hnot))) (lt_irrefl _)
  · have hy' : y.val < C.old a.val := lt_of_le_of_ne (le_of_not_gt hy) hyne
    have hz : C.old a.val < z.val := by
      by_contra hnot
      exact hspec (propext (iff_of_false hy hnot))
    exact ⟨a, hy', hz⟩

open Classical in
/-- Distinct cuts are separated by an anchor, so the left cut lies entirely left of the right. -/
theorem cluster_points_lt {y z : C.unshared} (hlt : y.val < z.val)
    (hcut : C.clusterMk y ≠ C.clusterMk z) (y' z' : C.unshared)
    (hy : C.clusterMk y' = C.clusterMk y) (hz : C.clusterMk z' = C.clusterMk z) :
    y'.val < z'.val := by
  have hne : ¬ C.SameCut y.val z.val := fun hsame => hcut (Quotient.sound hsame)
  obtain ⟨a, hyl, hzr⟩ := C.exists_anchor_between hlt hne
  have hyS : C.SameCut y'.val y.val := Quotient.exact hy
  have hzS : C.SameCut z'.val z.val := Quotient.exact hz
  have hnoty : ¬ C.old a.val < y.val := not_lt_of_gt hyl
  have hnoty' : ¬ C.old a.val < y'.val := fun h => hnoty ((hyS a.val).mp h)
  have hy' : y'.val < C.old a.val := by
    exact lt_of_le_of_ne (le_of_not_gt hnoty') (fun h => y'.property.2 ⟨a.val, h.symm⟩)
  exact hy'.trans ((hzS a.val).mpr hzr)

open Classical in
theorem clusterMk_mono : Monotone C.clusterMk := by
  intro y z hle
  rcases lt_or_eq_of_le hle with hlt | heq
  · by_cases hs : C.clusterMk y = C.clusterMk z
    · exact le_of_eq hs
    · have hrep : C.clusterRep (C.clusterMk y) < C.clusterRep (C.clusterMk z) :=
        C.cluster_points_lt hlt hs
          (C.clusterRepPoint (C.clusterMk y)) (C.clusterRepPoint (C.clusterMk z))
          (C.clusterRepPoint_spec (C.clusterMk y)) (C.clusterRepPoint_spec (C.clusterMk z))
      exact (C.cluster_lt_iff.mpr hrep).le
  · exact le_of_eq (congrArg C.clusterMk heq)

open Classical in
theorem unshared_lt_of_cluster_lt {y z : C.unshared} (h : C.clusterMk y < C.clusterMk z) :
    y.val < z.val := by
  have hrep : C.clusterRep (C.clusterMk y) < C.clusterRep (C.clusterMk z) :=
    C.cluster_lt_iff.mp h
  exact C.cluster_points_lt
    (y := C.clusterRepPoint (C.clusterMk y)) (z := C.clusterRepPoint (C.clusterMk z)) hrep
    (fun heq => ne_of_lt h
      ((C.clusterRepPoint_spec _).symm.trans (heq.trans (C.clusterRepPoint_spec _))))
    y z (C.clusterRepPoint_spec _).symm (C.clusterRepPoint_spec _).symm

end ChartSupport

open Classical in
/-- One index of the off-hit copy: the unshared supports, their copies in disjoint convex
regions, and the parameter positions (the query, together with the anchors). -/
structure ChartOffHit (I J : Type u) [LinearOrder I] [LinearOrder J] where
  /-- The chart support whose unshared part is copied. -/
  C : ChartSupport I J
  /-- The placement of the copied unshared support into the index order. -/
  copy : C.unshared ↪o I
  /-- Both sides of the anchor comparison, as exported by `infra_69_copy_cluster`. -/
  hslot : ∀ (y : C.unshared) (a : C.anchorIdx),
    (a.val < copy y ↔ C.old a.val < y.val) ∧ (copy y < a.val ↔ y.val < C.old a.val)
  /-- The part of the index order reserved for each cluster of the chart. -/
  region : C.Cluster → Set I
  copy_mem : ∀ y, (copy y : I) ∈ region (C.clusterMk y)
  convex : ∀ q, IsConvexRegion (region q)
  disjoint_region : ∀ q q', q ≠ q' → Disjoint (region q) (region q')
  /-- The positions occupied by the fixed query. -/
  query : Set I
  query_off : ∀ q, Disjoint query (region q)
  nonempty_unshared : Nonempty C.unshared

namespace ChartOffHit

variable {I J : Type u} [LinearOrder I] [LinearOrder J] (H : ChartOffHit I J)

open Classical in
instance : Nonempty H.C.unshared := H.nonempty_unshared

open Classical in
/-- Query indices and anchor indices. These are the parameter positions of the interchange. -/
abbrev Parm : Type u := {i : I // i ∈ H.query ∨ H.C.old i ∈ H.C.anchors}

open Classical in
/-- Place the original unshared support in the ambient chart order. -/
def embCl : H.C.unshared ↪o J :=
  OrderEmbedding.subtype (· ∈ H.C.unshared)

open Classical in
/-- Place the query parameters in the ambient chart order. -/
def embParm : H.Parm ↪o J :=
  (OrderEmbedding.subtype (fun i => i ∈ H.query ∨ H.C.old i ∈ H.C.anchors)).trans H.C.old

open Classical in
/-- Place the copied support in the ambient chart order. -/
def embCopy : H.C.unshared ↪o J := H.copy.trans H.C.old

open Classical in
@[simp] theorem embCl_apply (c : H.C.unshared) : H.embCl c = c.val := rfl

open Classical in
@[simp] theorem embParm_apply (p : H.Parm) : H.embParm p = H.C.old p.val := rfl

open Classical in
@[simp] theorem embCopy_apply (c : H.C.unshared) : H.embCopy c = H.C.old (H.copy c) := rfl

open Classical in
theorem disjCl (c : H.C.unshared) (p : H.Parm) : H.embCl c ≠ H.embParm p := by
  intro h
  rw [embCl_apply, embParm_apply] at h
  exact c.property.2 ⟨p.val, h.symm⟩

open Classical in
theorem disjCopy (c : H.C.unshared) (p : H.Parm) : H.embCopy c ≠ H.embParm p := by
  intro h
  have hidx : H.copy c = p.val := H.C.old.injective (by
    rw [← embCopy_apply, ← embParm_apply]; exact h)
  rcases p.property with hq | ha
  · exact (Set.disjoint_left.mp (H.query_off (H.C.clusterMk c)) hq) (hidx ▸ H.copy_mem c)
  · let a : H.C.anchorIdx := ⟨p.val, ha⟩
    have hslot := H.hslot c a
    have hnotL : ¬ a.val < H.copy c := by
      rw [← hidx]
      exact lt_irrefl _
    have hnotR : ¬ H.copy c < a.val := by
      rw [hidx]
      exact lt_irrefl _
    have hnot1 : ¬ H.C.old a.val < c.val := fun hlt => hnotL (hslot.1.mpr hlt)
    have hnot2 : ¬ c.val < H.C.old a.val := fun hlt => hnotR (hslot.2.mpr hlt)
    have heq : c.val = H.C.old a.val := by
      rcases lt_trichotomy c.val (H.C.old a.val) with hlt | heq | hgt
      · exact absurd hlt hnot2
      · exact heq
      · exact absurd hgt hnot1
    exact c.property.2 ⟨a.val, heq.symm⟩

open Classical in
theorem blockOrig {c₁ c₂ : H.C.unshared} (hs : H.C.clusterMk c₁ = H.C.clusterMk c₂)
    (p : H.Parm) :
    H.embParm p < H.embCl c₁ ↔ H.embParm p < H.embCl c₂ := by
  have hcut : H.C.SameCut c₁.val c₂.val := Quotient.exact hs
  simpa [embParm_apply, embCl_apply] using hcut p.val

open Classical in
theorem point_lt_anchor_iff (c : H.C.unshared) (p : H.Parm) (_ha : H.C.old p.val ∈ H.C.anchors) :
    c.val < H.C.old p.val ↔ ¬ H.C.old p.val < c.val := by
  constructor
  · exact fun h => not_lt_of_gt h
  · intro hnot
    rcases lt_trichotomy c.val (H.C.old p.val) with hlt | heq | hgt
    · exact hlt
    · exact (c.property.2 ⟨p.val, heq.symm⟩).elim
    · exact absurd hgt hnot

open Classical in
theorem blockCopy {c₁ c₂ : H.C.unshared} (hs : H.C.clusterMk c₁ = H.C.clusterMk c₂)
    (p : H.Parm) :
    H.embParm p < H.embCopy c₁ ↔ H.embParm p < H.embCopy c₂ := by
  simp only [embParm_apply, embCopy_apply, H.C.old.lt_iff_lt]
  rcases p.property with hq | ha
  · have hmem₁ : H.copy c₁ ∈ H.region (H.C.clusterMk c₁) := H.copy_mem c₁
    have hmem₂ : H.copy c₂ ∈ H.region (H.C.clusterMk c₁) := by
      simpa [hs] using H.copy_mem c₂
    constructor
    · intro hlt
      by_contra hnot
      rcases lt_or_eq_of_le (le_of_not_gt hnot) with h2 | heq
      · exact (Set.disjoint_left.mp (H.query_off (H.C.clusterMk c₁)) hq)
          (H.convex _ (H.copy c₂) hmem₂ (H.copy c₁) hmem₁ p.val (le_of_lt h2) (le_of_lt hlt))
      · exact (Set.disjoint_left.mp (H.query_off (H.C.clusterMk c₁)) hq) (heq.symm ▸ hmem₂)
    · intro hlt
      by_contra hnot
      rcases lt_or_eq_of_le (le_of_not_gt hnot) with h1 | heq
      · exact (Set.disjoint_left.mp (H.query_off (H.C.clusterMk c₁)) hq)
          (H.convex _ (H.copy c₁) hmem₁ (H.copy c₂) hmem₂ p.val (le_of_lt h1) (le_of_lt hlt))
      · exact (Set.disjoint_left.mp (H.query_off (H.C.clusterMk c₁)) hq) (heq.symm ▸ hmem₁)
  · let a : H.C.anchorIdx := ⟨p.val, ha⟩
    have hcut : H.C.SameCut c₁.val c₂.val := Quotient.exact hs
    have hside : c₁.val < H.C.old p.val ↔ c₂.val < H.C.old p.val := by
      rw [H.point_lt_anchor_iff c₁ p ha, H.point_lt_anchor_iff c₂ p ha, hcut p.val]
    have hflip (c : H.C.unshared) : H.C.old p.val < c.val ↔ ¬ c.val < H.C.old p.val := by
      constructor
      · exact fun h => not_lt_of_gt h
      · intro hnot
        rcases lt_trichotomy (H.C.old p.val) c.val with hlt | heq | hgt
        · exact hlt
        · exact (c.property.2 ⟨p.val, heq⟩).elim
        · exact absurd hgt hnot
    have horig : H.C.old p.val < c₁.val ↔ H.C.old p.val < c₂.val :=
      (hflip c₁).trans (hside.not.trans (hflip c₂).symm)
    exact (H.hslot c₁ a).1.trans (horig.trans (H.hslot c₂ a).1.symm)

open Classical in
/-- A parameter that crosses one cluster lies on the same side of every other cluster in the
original order and in the copy. -/
theorem stable (c₁ c₂ : H.C.unshared) (p : H.Parm)
    (hcross : (H.embParm p < H.embCl c₁) ≠ (H.embParm p < H.embCopy c₁))
    (hne : H.C.clusterMk c₁ ≠ H.C.clusterMk c₂) :
    H.embParm p < H.embCl c₂ ↔ H.embParm p < H.embCopy c₂ := by
  have hcross' : (H.C.old p.val < c₁.val) ≠ (p.val < H.copy c₁) := by
    simpa [embParm_apply, embCl_apply, embCopy_apply, H.C.old.lt_iff_lt] using hcross
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpts : c₁.val < c₂.val := H.C.unshared_lt_of_cluster_lt hlt
    obtain ⟨a, hleft, hright⟩ := H.C.exists_anchor_between hpts
      (fun hsame => ne_of_lt hlt (Quotient.sound hsame))
    have hcopyL : H.copy c₁ < a.val := (H.hslot c₁ a).2.mpr hleft
    have hcopyR : a.val < H.copy c₂ := (H.hslot c₂ a).1.mpr hright
    have hp : p.val < a.val := by
      by_contra hge
      have hle : a.val ≤ p.val := le_of_not_gt hge
      have hnotCopy : ¬ p.val < H.copy c₁ := not_lt_of_gt (hcopyL.trans_le hle)
      have hnotOrig : ¬ H.C.old p.val < c₁.val :=
        not_lt_of_gt (hleft.trans_le ((H.C.old.le_iff_le).mpr hle))
      exact hcross' (propext (iff_of_false hnotOrig hnotCopy))
    have horig : H.C.old p.val < c₂.val := ((H.C.old.lt_iff_lt).mpr hp).trans hright
    have hcopy : p.val < H.copy c₂ := hp.trans hcopyR
    simp only [embParm_apply, embCl_apply, embCopy_apply, H.C.old.lt_iff_lt]
    exact iff_of_true horig hcopy
  · have hpts : c₂.val < c₁.val := H.C.unshared_lt_of_cluster_lt hgt
    obtain ⟨a, hleft, hright⟩ := H.C.exists_anchor_between hpts
      (fun hsame => ne_of_lt hgt (Quotient.sound hsame))
    have hcopyL : H.copy c₂ < a.val := (H.hslot c₂ a).2.mpr hleft
    have hcopyR : a.val < H.copy c₁ := (H.hslot c₁ a).1.mpr hright
    have hp : a.val < p.val := by
      by_contra hge
      have hle : p.val ≤ a.val := le_of_not_gt hge
      have hcopyYes : p.val < H.copy c₁ := lt_of_le_of_lt hle hcopyR
      have horigYes : H.C.old p.val < c₁.val :=
        lt_of_le_of_lt ((H.C.old.le_iff_le).mpr hle) hright
      exact hcross' (propext (iff_of_true horigYes hcopyYes))
    have hnotOrig : ¬ H.C.old p.val < c₂.val :=
      not_lt_of_gt (lt_trans hleft ((H.C.old.lt_iff_lt).mpr hp))
    have hnotCopy : ¬ p.val < H.copy c₂ := not_lt_of_gt (lt_trans hcopyL hp)
    simp only [embParm_apply, embCl_apply, embCopy_apply, H.C.old.lt_iff_lt]
    exact iff_of_false hnotOrig hnotCopy

open Classical in
/-- The chart copy as one block interchange: each cut-cluster is a block, and the parameters
it passes are the other block of that region. -/
noncomputable def interchange : CopyInterchange H.C.unshared H.Parm J H.C.Cluster where
  embCl := H.embCl
  embCopy := H.embCopy
  embParm := H.embParm
  slot := H.C.clusterMk
  slot_mono := H.C.clusterMk_mono
  slot_reflect := fun h => H.C.unshared_lt_of_cluster_lt h
  disjCl := H.disjCl
  disjCopy := H.disjCopy
  blockOrig := H.blockOrig
  blockCopy := H.blockCopy
  stable := H.stable

end ChartOffHit

open Classical in
/-- **Infra `infra_69_lem61_off_hits`:** Their anchor slots are disjoint, so Lemma 6.1 gives
`D(vᵢ, Z) = p↾Z`.

The transposition sentence of that lemma is Lemma 4.6. An off-hit copy moves each cluster
across a whole block of parameter positions, the blocks of distinct slots are disjoint, and
the natural diagram is unchanged. The scheme identification `OffHitCopyDiagramEq` is
`infra_69_off_hit_diagramEq`: `lemma_6_1` only counts orbits. -/
theorem infra_69_lem61_off_hits
    [CategoricalUnbounded K]
    (E : OrderPresentation K) (D : StableDiagram K)
    {I J : Type u} [LinearOrder I] [LinearOrder J]
    (H : ChartOffHit I J)
    {α β : Type u} (σ : Cardinal.{u}) (hjoint : #(α ⊕ β) ≤ σ) (hσ : ℵ₀ ≤ σ)
    (t : α → SupportTerm E.lab E.arity (CopyInterchange.Src H.interchange))
    (s : β → SupportTerm E.lab E.arity (CopyInterchange.Src H.interchange))
    (ht : ∀ a k, (t a).pos k ∉ H.interchange.regions.second)
    (hs : ∀ b k, (s b).pos k ∉ H.interchange.regions.first) :
    SameNaturalDiagram K E D σ hjoint (Sum.elim t s)
      (Sum.elim (fun a => H.interchange.interchange.move (t a) (Or.inl (ht a)))
        (fun b => H.interchange.interchange.move (s b) (Or.inr (hs b)))) :=
  H.interchange.sameNaturalDiagram K E D σ hjoint hσ t s ht hs

open Classical in
/-- English (eventual.pdf §6.2): "Their anchor slots are disjoint, so Lemma 6.1 gives
`D(vᵢ, Z) = p↾Z`."

`lemma_6_1` counts orbits of `σ`-tuples and does not identify the two diagrams.
`infra_69_lem61_off_hits` is the transposition half (Lemma 4.6). On `SingleModelData`,
`ChartOffHit.readCopy` is the occurrence reading of the moved support, and
`infra_69_off_hit_diagramEq` transports `SameNaturalDiagram` to `DiagramEq`. -/
def OffHitCopyDiagramEq
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {base : W.Object μ hμ}
    (p : TupleOver K S W hμ base)
    {κIndex ι : Type u}
    (family : κIndex → p.idx → Occurrence K S (W.asSystem hμ base))
    (Z : ι → Occurrence K S (W.asSystem hμ base)) (i : κIndex) : Prop :=
  W.DiagramEq (X := p.host) (Y := base)
    (typeJoint (p := p) Z) (seqJoint (family i) Z)

open Classical in
/-- Every position of a term pushed along `dstEmb` lies on the old chart.
Clusters move by `copy`; parameters stay at their old indices. -/
theorem ChartOffHit.dstAlong_support_subset_old
    {I J : Type u} [LinearOrder I] [LinearOrder J]
    {lab : Type u} {arity : lab → ℕ}
    (H : ChartOffHit I J)
    (u : SupportTerm lab arity (CopyInterchange.Dst H.interchange)) :
    termSupport (SupportTerm.along H.interchange.dstEmb u) ⊆ Set.range (⇑H.C.old) := by
  intro x hx
  obtain ⟨k, rfl⟩ := hx
  change H.interchange.dstEmb (u.pos k) ∈ Set.range (⇑H.C.old)
  rw [CopyInterchange.dstEmb_apply]
  rcases (u.pos k) with ⟨v⟩
  cases v with
  | inl c =>
    exact ⟨H.copy c, (ChartOffHit.embCopy_apply H c).symm⟩
  | inr p =>
    exact ⟨p.val, (ChartOffHit.embParm_apply H p).symm⟩

open Classical in
/-- The moved support, read as a term over the old chart. -/
noncomputable def ChartOffHit.readCopy
    {I J : Type u} [LinearOrder I] [LinearOrder J]
    {lab : Type u} {arity : lab → ℕ}
    (H : ChartOffHit I J)
    (u : SupportTerm lab arity (CopyInterchange.Dst H.interchange)) :
    SupportTerm lab arity I :=
  (SupportTerm.along H.interchange.dstEmb u).pullback H.C.old
    (H.dstAlong_support_subset_old u)

open Classical in
theorem ChartOffHit.along_old_readCopy
    {I J : Type u} [LinearOrder I] [LinearOrder J]
    {lab : Type u} {arity : lab → ℕ}
    (H : ChartOffHit I J)
    (u : SupportTerm lab arity (CopyInterchange.Dst H.interchange)) :
    SupportTerm.along H.C.old (H.readCopy u) =
      SupportTerm.along H.interchange.dstEmb u :=
  SupportTerm.along_pullback H.C.old _
    (H.dstAlong_support_subset_old u)

open Classical in
/-- **Infra `infra_69_off_hit_diagramEq`:** On `SingleModelData`, an off-hit chart copy
satisfies `D(vᵢ, Z) = p↾Z`.

`Placement.Lifts` identifies `typeJoint Z` with the placed joint. `infra_69_lem61_off_hits`
keeps the natural diagram of that joint after the block interchange, and
`SameNaturalDiagram.same` is `D.same` of the realizations in `E(Q.J)`. `readCopy` pulls the
moved terms back along the old chart; the skeleton chart `e` is their occurrence reading in
the base. `diagramEq_iff_sameD` is `DiagramEq`. -/
theorem infra_69_off_hit_diagramEq
    (P : SingleModelData K)
    {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible)
    (base : P.scheme.Object μ hμ)
    (p : TupleOver K oneVertexShape P.scheme hμ base)
    (hνμ : p.ν = μ)
    {κIndex ι : Type u} (i : κIndex)
    (family : κIndex → p.idx → Occurrence K oneVertexShape (P.scheme.asSystem hμ base))
    (Z : ι → Occurrence K oneVertexShape (P.scheme.asSystem hμ base))
    {I : Type u} [LinearOrder I] [Nonempty I] (hI : #I = μ)
    (e : (P.E.obj I).carrier ≃[K.τ] base.model.carrier)
    (Q : Placement P.E.lab P.E.arity I p.idx)
    (H : ChartOffHit I Q.J)
    {ρ : Cardinal.{u}} (hρ : ℵ₀ ≤ ρ) (hρμ : ρ < μ)
    (hjoint : #(p.idx ⊕ ι) ≤ ρ)
    (q : ι → (P.E.obj I).carrier)
    (t : p.idx → SupportTerm P.E.lab P.E.arity (CopyInterchange.Src H.interchange))
    (s : ι → SupportTerm P.E.lab P.E.arity (CopyInterchange.Src H.interchange))
    (ht : ∀ a k, (t a).pos k ∉ H.interchange.regions.second)
    (hs : ∀ b k, (s b).pos k ∉ H.interchange.regions.first)
    (hplaced : ∀ c,
      SupportTerm.along H.interchange.srcEmb ((Sum.elim t s) c) =
        Q.joint (fun b => supportTermOf P.E (q b)) c)
    (hread : ∀ c, seqJoint (family i) Z c =
      base.occ (e (P.E.realize
        (H.readCopy (H.interchange.movedJoint t s ht hs c)))))
    (hpar : ∀ j, e (q j) = base.val (Z j))
    (incl : Language.Embedding K.τ (P.E.obj I).carrier p.host.model.carrier)
    (d : p.idx → p.host.model.carrier)
    (hincl : ∀ a, incl a = (p.incl.onVertex PUnit.unit) (e a))
    (hd : ∀ a, d a = p.host.val (p.val a))
    (hlifts : Q.Lifts P.E P.D p.host.mem incl d ρ hjoint q) :
    OffHitCopyDiagramEq (S := oneVertexShape) (W := P.scheme) p family Z i := by
  have : CategoricalUnbounded K := P.D.categoricalUnbounded
  let moved := H.interchange.movedJoint t s ht hs
  let xs : (p.idx ⊕ ι) → p.host.model.carrier :=
    fun c => p.host.val (typeJoint (p := p) Z c)
  let ys : (p.idx ⊕ ι) → base.model.carrier :=
    fun c => base.val (seqJoint (family i) Z c)
  let realizedCopy : (p.idx ⊕ ι) → (P.E.obj I).carrier :=
    fun c => P.E.realize (H.readCopy (moved c))
  let realizedJoint : (p.idx ⊕ ι) → (P.E.obj Q.J).carrier :=
    fun c => P.E.realize (Q.joint (fun b => supportTermOf P.E (q b)) c)
  let realizedMoved : (p.idx ⊕ ι) → (P.E.obj Q.J).carrier :=
    fun c => P.E.realize (SupportTerm.along H.interchange.dstEmb (moved c))
  have hcardI : Model.card (P.E.obj I) = μ := P.card_obj_eq hμ I hI
  have hcardHost : Model.card p.host.model = μ := by simpa [hνμ] using p.host.card
  have hcardBase : Model.card base.model = μ := base.card
  have htρ : P.D.t ρ ≤ μ := (P.t_lt hμ hρ hρμ).le
  have hBc : P.D.t ρ ≤ Model.card p.host.model := htρ.trans hcardHost.ge
  have hBasec : P.D.t ρ ≤ Model.card base.model := htρ.trans hcardBase.ge
  have hIc : P.D.t ρ ≤ Model.card (P.E.obj I) := htρ.trans hcardI.ge
  have hJc : P.D.t ρ ≤ Model.card (P.E.obj Q.J) :=
    hIc.trans (mk_le_of_injective (P.E.map Q.f).injective)
  have hxs : xs = Sum.elim d (fun b => incl (q b)) := by
    funext c
    cases c with
    | inl a =>
      simp [xs, typeJoint, hd]
    | inr j =>
      simp only [xs, typeJoint]
      have hunit : (Z j).1 = PUnit.unit := Subsingleton.elim _ _
      rw [hunit]
      change (p.incl.onVertex PUnit.unit) (Z j).2 = incl (q j)
      rw [hincl]
      apply congrArg (p.incl.onVertex PUnit.unit)
      rw [hpar j]
      rfl
  have hys : ∀ c, ys c = e (realizedCopy c) := by
    intro c
    change base.val (seqJoint (family i) Z c) =
      e (P.E.realize (H.readCopy (H.interchange.movedJoint t s ht hs c)))
    exact (congrArg base.val (hread c)).trans
      (SMObject.val_occ base
        (e (P.E.realize (H.readCopy (H.interchange.movedJoint t s ht hs c)))))
  have hMJ : K.Mem (P.E.obj Q.J) := orderPresentation_obj_mem P.E Q.J
  have hMI : K.Mem (P.E.obj I) := P.hE I
  have h1 := hlifts hBc hJc
  rw [← hxs] at h1
  have hplacedFun :
      (fun c => SupportTerm.along H.interchange.srcEmb ((Sum.elim t s) c)) =
        Q.joint (fun b => supportTermOf P.E (q b)) :=
    funext hplaced
  have hnat :=
    (infra_69_lem61_off_hits (E := P.E) (D := P.D) H ρ hjoint hρ t s ht hs).along
      hρ H.interchange.srcEmb H.interchange.dstEmb
  have hnat' : SameNaturalDiagram K P.E P.D ρ hjoint
      (Q.joint (fun b => supportTermOf P.E (q b)))
      (fun c => SupportTerm.along H.interchange.dstEmb (moved c)) := by
    simpa [hplacedFun, moved, CopyInterchange.movedJoint] using hnat
  have h2 := SameNaturalDiagram.same hρ hnat' hJc hJc hMJ hMJ
  have hmap : ∀ c, P.E.map H.C.old (realizedCopy c) = realizedMoved c := by
    intro c
    unfold realizedCopy realizedMoved
    rw [P.E.realize_along, ChartOffHit.along_old_readCopy]
  have h3 := P.D.of_strong hjoint hMI hMJ hIc hJc realizedCopy realizedMoved
    (P.E.map H.C.old) hρ (P.E.map_strong H.C.old) hmap
  have h4 := P.D.of_strong hjoint hMI base.mem hIc hBasec realizedCopy ys
    e.toEmbedding hρ (strong_of_equiv K e hMI) fun c => (hys c).symm
  have h23 := P.D.trans hjoint hMJ hMJ hMI hJc hJc hIc realizedJoint realizedMoved
    realizedCopy h2 (P.D.symm hjoint hMI hMJ hIc hJc realizedCopy realizedMoved h3)
  have h123 := P.D.trans hjoint p.host.mem hMJ hMI hBc hJc hIc xs realizedJoint
    realizedCopy h1 h23
  have hfin := P.D.trans hjoint p.host.mem hMI base.mem hBc hIc hBasec xs realizedCopy ys
    h123 h4
  let τ0 : Cardinal.{u} := max #(p.idx ⊕ ι) ℵ₀
  let σ' : Cardinal.{u} := max ρ (ls K)
  have hτ0inf : ℵ₀ ≤ τ0 := le_max_right _ _
  have hτ0ρ : τ0 ≤ ρ := max_le hjoint hρ
  have hσ'inf : ℵ₀ ≤ σ' := hρ.trans (le_max_left _ _)
  have hσ'μ : σ' < μ := max_lt hρμ (P.ls_lt hμ)
  have htσ' : P.D.t σ' ≤ μ := (P.t_lt hμ hσ'inf hσ'μ).le
  have hBc' : P.D.t σ' ≤ Model.card p.host.model := htσ'.trans hcardHost.ge
  have hBase' : P.D.t σ' ≤ Model.card base.model := htσ'.trans hcardBase.ge
  have hBcτ : P.D.t τ0 ≤ Model.card p.host.model := (P.D.mono _ _ hτ0ρ).trans hBc
  have hBaseτ : P.D.t τ0 ≤ Model.card base.model := (P.D.mono _ _ hτ0ρ).trans hBasec
  have hsameτ := P.D.same_relevel hjoint hρ hτ0inf (le_max_left ρ (ls K))
    (hτ0ρ.trans (le_max_left ρ (ls K))) (le_max_right ρ (ls K)) p.host.mem base.mem
    hBc hBasec hBc' hBase' hBcτ hBaseτ xs ys hfin (le_max_left _ _)
    (id : (p.idx ⊕ ι) → p.idx ⊕ ι)
  simp only [id] at hsameτ
  have hSame : P.D.SameD p.host.model base.model xs ys :=
    ⟨p.host.mem, base.mem, hBcτ, hBaseτ, hsameτ⟩
  have hαμ : #(p.idx ⊕ ι) < μ := hjoint.trans_lt hρμ
  have hαν : #(p.idx ⊕ ι) < p.ν := by simpa [hνμ] using hαμ
  have hDeq :=
    (SingleModelData.diagramEq_iff_sameD (hμ := p.hν) (hν := hμ) p.host base xs ys hαν
      hαμ).mpr hSame
  simpa [OffHitCopyDiagramEq, SingleModelData.scheme, xs, ys] using hDeq

open Classical in
/-- **Infra `infra_69_hit_bound`:** Every supporting position of `Z` belongs to at most one of
the regions, and therefore excludes at most one index `i`. -/
theorem infra_69_hit_bound {α ι : Type u} (region : ι → Set α)
    (hdisj : ∀ i j, i ≠ j → Disjoint (region i) (region j)) :
    (∀ p i j, p ∈ region i → p ∈ region j → i = j) ∧
    (∀ p, #{i : ι // p ∈ region i} ≤ 1) := by
  have hunique : ∀ p i j, p ∈ region i → p ∈ region j → i = j := by
    intro p i j hi hj
    by_contra hne
    exact (Set.mem_empty_iff_false p).1 ((Set.disjoint_iff.mp (hdisj i j hne)) ⟨hi, hj⟩)
  refine ⟨hunique, fun p => ?_⟩
  exact le_one_iff_subsingleton.2
    ⟨fun a b => Subtype.ext (hunique p a.val b.val a.property b.property)⟩

open Classical in
/-- **Infra `infra_69_finitary_exceptions`:** Finitarity of supports gives at most
`|Z| + ℵ₀` excluded indices. -/
theorem infra_69_finitary_exceptions {α ι Z : Type u} (region : ι → Set α)
    (hhit : ∀ p i j, p ∈ region i → p ∈ region j → i = j)
    (support : Z → Set α) (hfin : ∀ z, (support z).Finite) :
    #{i : ι // ∃ z : Z, ∃ p ∈ support z, p ∈ region i} ≤ #Z + ℵ₀ := by
  classical
  let hitSet : Z → Set ι := fun z => {i | ∃ p ∈ support z, p ∈ region i}
  have hcard : ∀ z, #(hitSet z) ≤ ℵ₀ := by
    intro z
    let f : {i : ι // i ∈ hitSet z} → ↥(support z) := fun i =>
      ⟨Classical.choose i.property, (Classical.choose_spec i.property).1⟩
    have hinj : Function.Injective f := by
      intro a b h
      apply Subtype.ext
      have ha := Classical.choose_spec a.property
      have hb := Classical.choose_spec b.property
      have hpt : Classical.choose a.property = Classical.choose b.property := Subtype.ext_iff.mp h
      exact hhit _ a.val b.val (hpt ▸ ha.2) hb.2
    have : Finite (↥(support z)) := hfin z
    exact (mk_le_of_injective hinj).trans mk_le_aleph0
  have hunion : #(⋃ z, hitSet z) ≤ #Z * ℵ₀ := by
    calc
      #(⋃ z, hitSet z) ≤ sum fun z => #(hitSet z) := mk_iUnion_le_sum_mk
      _ ≤ #Z * ⨆ z, #(hitSet z) := sum_le_mk_mul_iSup _
      _ ≤ #Z * ℵ₀ := mul_le_mul' le_rfl (ciSup_le' hcard)
  have hmul : #Z * ℵ₀ ≤ #Z + ℵ₀ := by
    by_cases hZ : #Z = 0
    · rw [hZ, zero_mul]
      exact bot_le
    · rw [mul_comm, mul_eq_max_of_aleph0_le_left (le_refl ℵ₀) hZ, add_eq_max' (le_refl ℵ₀),
        max_comm]
  have hsub : #{i : ι // ∃ z : Z, ∃ p ∈ support z, p ∈ region i} ≤ #(⋃ z, hitSet z) := by
    refine mk_le_of_injective (f := fun i : {i : ι // ∃ z, ∃ p ∈ support z, p ∈ region i} =>
      (⟨i.val, ?_⟩ : ↥(⋃ z, hitSet z))) ?_
    · rcases i.property with ⟨z, p, hp, hreg⟩
      exact Set.mem_iUnion.mpr ⟨z, ⟨p, hp, hreg⟩⟩
    · intro a b h
      exact Subtype.ext (congrArg (fun s : ↥(⋃ z, hitSet z) => (s : ι)) h)
  exact hsub.trans (hunion.trans hmul)


/-! ## The κ-family (support copies, then the finitary hit set) -/

open Classical in
/-- The region in the enlargement reserved for a specified support cluster. -/
noncomputable def infra69ClusterRegion
    {I J : Type u} [LinearOrder I] [LinearOrder J]
    (C : ChartSupport I J) {σ κ : Cardinal.{u}} (hσ : ℵ₀ ≤ σ) (hκ : ℵ₀ ≤ κ)
    (hsup : #C.support ≤ σ) (hfill : OrderFillsCuts (σ + κ) I)
    (κIndex : Type u) (hκI : #κIndex ≤ κ) (q : C.Cluster) : κIndex → Set I :=
  Classical.choose (Classical.choose_spec
    (infra_69_copy_cluster C hσ hκ hsup hfill (C.clusterRepPoint q).property κIndex hκI))

open Classical in
/-- The new copy of the unshared support at the prescribed approximation index. -/
noncomputable def infra69ClusterCopy
    {I J : Type u} [LinearOrder I] [LinearOrder J]
    (C : ChartSupport I J) {σ κ : Cardinal.{u}} (hσ : ℵ₀ ≤ σ) (hκ : ℵ₀ ≤ κ)
    (hsup : #C.support ≤ σ) (hfill : OrderFillsCuts (σ + κ) I)
    (κIndex : Type u) (hκI : #κIndex ≤ κ) (q : C.Cluster) :
    κIndex → (↥(C.clusterAt (C.clusterRep q)) ↪o I) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (infra_69_copy_cluster C hσ hκ hsup hfill (C.clusterRepPoint q).property κIndex hκI)))

open Classical in
theorem infra_69_clusterCopy_spec
    {I J : Type u} [LinearOrder I] [LinearOrder J]
    (C : ChartSupport I J) {σ κ : Cardinal.{u}} (hσ : ℵ₀ ≤ σ) (hκ : ℵ₀ ≤ κ)
    (hsup : #C.support ≤ σ) (hfill : OrderFillsCuts (σ + κ) I)
    (κIndex : Type u) (hκI : #κIndex ≤ κ) (q : C.Cluster) :
    (∀ i y, (infra69ClusterCopy C hσ hκ hsup hfill κIndex hκI q i y : I) ∈
        infra69ClusterRegion C hσ hκ hsup hfill κIndex hκI q i) ∧
    (∀ i, infra69ClusterRegion C hσ hκ hsup hfill κIndex hκI q i ⊆
        C.slotCarrier (C.clusterRep q)) ∧
    (∀ i, IsConvexRegion (infra69ClusterRegion C hσ hκ hsup hfill κIndex hκI q i)) ∧
    (∀ i j, i ≠ j → Disjoint (infra69ClusterRegion C hσ hκ hsup hfill κIndex hκI q i)
        (infra69ClusterRegion C hσ hκ hsup hfill κIndex hκI q j)) ∧
    (∀ i y (a : C.anchorIdx),
      (a.val < infra69ClusterCopy C hσ hκ hsup hfill κIndex hκI q i y ↔
          C.old a.val < C.clusterRep q) ∧
      (infra69ClusterCopy C hσ hκ hsup hfill κIndex hκI q i y < a.val ↔
          C.clusterRep q < C.old a.val)) := by
  let hex := infra_69_copy_cluster C hσ hκ hsup hfill (C.clusterRepPoint q).property κIndex hκI
  rcases Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex)) with
    ⟨_, _, _, _, hmem, hslot, hconv, hdisj, hanchor⟩
  exact ⟨hmem, hslot, hconv, hdisj, hanchor⟩

open Classical in
/-- Package a family whose bad indices sit inside a finitary hit set of pairwise disjoint
regions. `infra_69_hit_bound` makes each position exclude at most one index, and
`infra_69_finitary_exceptions` bounds the union by `|Z| + ℵ₀`. -/
theorem infra_69_sequence_of_hits
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {base : W.Object μ hμ}
    (p : TupleOver K S W hμ base) (τ κ : Cardinal.{u})
    (κIndex : Type u) (hκ : #κIndex = κ)
    (family : κIndex → p.idx → Occurrence K S (W.asSystem hμ base))
    (hconcat : #(κIndex × p.idx) < μ)
    {α : Type u} (region : κIndex → Set α)
    (hdisj : ∀ i j, i ≠ j → Disjoint (region i) (region j))
    (supportOf : ∀ {ι : Type u},
      (ι → Occurrence K S (W.asSystem hμ base)) → ι → Set α)
    (hfin : ∀ {ι : Type u}
      (Z : ι → Occurrence K S (W.asSystem hμ base)) (z : ι), (supportOf Z z).Finite)
    (hgood : ∀ {ι : Type u}
      (Z : ι → Occurrence K S (W.asSystem hμ base)) (_hι : #ι ≤ τ) (i : κIndex),
      (∀ z, ∀ x ∈ supportOf Z z, x ∉ region i) →
      W.DiagramEq (X := p.host) (Y := base)
        (typeJoint (p := p) Z) (seqJoint (family i) Z)) :
    ∃ seq : ApproximationSequence p, seq.τ = τ ∧ #(seq.κIndex) = κ := by
  refine ⟨{
    τ := τ
    κIndex := κIndex
    family := family
    concat_bounded := hconcat
    few_exceptions := ?_ }, rfl, hκ⟩
  intro ι Z hι
  have hsub : ∀ i : κIndex,
      ¬ W.DiagramEq (X := p.host) (Y := base)
          (typeJoint (p := p) Z) (seqJoint (family i) Z) →
      ∃ z, ∃ x ∈ supportOf Z z, x ∈ region i := by
    intro i hbad
    by_contra hmiss
    exact hbad (hgood Z hι i (fun z x hx hreg => hmiss ⟨z, x, hx, hreg⟩))
  exact (mk_subtype_mono hsub).trans
    (infra_69_finitary_exceptions region (infra_69_hit_bound region hdisj).1
      (supportOf Z) (hfin Z))

open Classical in
/-- A placement whose support already lies on the old chart is its own copy: the pullback
along `Q.f` realizes `D(v, Z) = p ↾ Z` for every query that the placement lifts. -/
theorem infra_69_shared_diagramEq
    (P : SingleModelData K)
    {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible)
    (base : P.scheme.Object μ hμ)
    (p : TupleOver K oneVertexShape P.scheme hμ base)
    (hνμ : p.ν = μ)
    {I : Type u} [LinearOrder I] [Nonempty I] (hI : #I = μ)
    (e : (P.E.obj I).carrier ≃[K.τ] base.model.carrier)
    (incl : Language.Embedding K.τ (P.E.obj I).carrier p.host.model.carrier)
    (d : p.idx → p.host.model.carrier)
    (hincl : ∀ a, incl a = (p.incl.onVertex PUnit.unit) (e a))
    (hd : ∀ a, d a = p.host.val (p.val a))
    (Q : Placement P.E.lab P.E.arity I p.idx)
    (hshared : ∀ a, termSupport (Q.z a) ⊆ Set.range (⇑Q.f))
    (family : p.idx → Occurrence K oneVertexShape (P.scheme.asSystem hμ base))
    (hfam : ∀ a, family a =
      base.occ (e (P.E.realize ((Q.z a).pullback Q.f (hshared a)))))
    {ι : Type u} (Z : ι → Occurrence K oneVertexShape (P.scheme.asSystem hμ base))
    {ρ : Cardinal.{u}} (hρ : ℵ₀ ≤ ρ) (hρμ : ρ < μ)
    (hjoint : #(p.idx ⊕ ι) ≤ ρ)
    (q : ι → (P.E.obj I).carrier)
    (hpar : ∀ j, e (q j) = base.val (Z j))
    (hlifts : Q.Lifts P.E P.D p.host.mem incl d ρ hjoint q) :
    P.scheme.DiagramEq (X := p.host) (Y := base)
      (typeJoint (p := p) Z) (seqJoint family Z) := by
  let xs : (p.idx ⊕ ι) → p.host.model.carrier :=
    fun c => p.host.val (typeJoint (p := p) Z c)
  let ys : (p.idx ⊕ ι) → base.model.carrier :=
    fun c => base.val (seqJoint family Z c)
  let realizedPull : (p.idx ⊕ ι) → (P.E.obj I).carrier := fun c =>
    match c with
    | Sum.inl a => P.E.realize ((Q.z a).pullback Q.f (hshared a))
    | Sum.inr b => q b
  let realizedJoint : (p.idx ⊕ ι) → (P.E.obj Q.J).carrier :=
    fun c => P.E.realize (Q.joint (fun b => supportTermOf P.E (q b)) c)
  have hcardI : Model.card (P.E.obj I) = μ := P.card_obj_eq hμ I hI
  have hcardHost : Model.card p.host.model = μ := by simpa [hνμ] using p.host.card
  have hcardBase : Model.card base.model = μ := base.card
  have htρ : P.D.t ρ ≤ μ := (P.t_lt hμ hρ hρμ).le
  have hBc : P.D.t ρ ≤ Model.card p.host.model := htρ.trans hcardHost.ge
  have hBasec : P.D.t ρ ≤ Model.card base.model := htρ.trans hcardBase.ge
  have hIc : P.D.t ρ ≤ Model.card (P.E.obj I) := htρ.trans hcardI.ge
  have hJc : P.D.t ρ ≤ Model.card (P.E.obj Q.J) :=
    hIc.trans (mk_le_of_injective (P.E.map Q.f).injective)
  have hxs : xs = Sum.elim d (fun b => incl (q b)) := by
    funext c
    cases c with
    | inl a =>
      simp [xs, typeJoint, hd]
    | inr j =>
      simp only [xs, typeJoint]
      have hunit : (Z j).1 = PUnit.unit := Subsingleton.elim _ _
      rw [hunit]
      change (p.incl.onVertex PUnit.unit) (Z j).2 = incl (q j)
      rw [hincl]
      apply congrArg (p.incl.onVertex PUnit.unit)
      rw [hpar j]
      rfl
  have hys : ∀ c, ys c = e (realizedPull c) := by
    intro c
    cases c with
    | inl a =>
      change base.val (family a) =
        e (P.E.realize ((Q.z a).pullback Q.f (hshared a)))
      rw [hfam a]
      exact SMObject.val_occ base _
    | inr j =>
      change base.val (Z j) = e (q j)
      exact (hpar j).symm
  have hmap : ∀ c, P.E.map Q.f (realizedPull c) = realizedJoint c := by
    intro c
    cases c with
    | inl a =>
      change P.E.map Q.f (P.E.realize ((Q.z a).pullback Q.f (hshared a))) =
        P.E.realize (Q.z a)
      rw [P.E.realize_along, SupportTerm.along_pullback]
    | inr b =>
      change P.E.map Q.f (q b) =
        P.E.realize (SupportTerm.along Q.f (supportTermOf P.E (q b)))
      conv_lhs => rw [← realize_supportTermOf P.E (q b)]
      rw [P.E.realize_along]
  have hMJ : K.Mem (P.E.obj Q.J) := orderPresentation_obj_mem P.E Q.J
  have hMI : K.Mem (P.E.obj I) := P.hE I
  have h1 := hlifts hBc hJc
  rw [← hxs] at h1
  have h3 := P.D.of_strong hjoint hMI hMJ hIc hJc realizedPull realizedJoint
    (P.E.map Q.f) hρ (P.E.map_strong Q.f) hmap
  have h4 := P.D.of_strong hjoint hMI base.mem hIc hBasec realizedPull ys
    e.toEmbedding hρ (strong_of_equiv K e hMI) fun c => (hys c).symm
  have h13 := P.D.trans hjoint p.host.mem hMJ hMI hBc hJc hIc xs realizedJoint
    realizedPull h1 (P.D.symm hjoint hMI hMJ hIc hJc realizedPull realizedJoint h3)
  have hfin := P.D.trans hjoint p.host.mem hMI base.mem hBc hIc hBasec xs realizedPull ys
    h13 h4
  let τ0 : Cardinal.{u} := max #(p.idx ⊕ ι) ℵ₀
  let σ' : Cardinal.{u} := max ρ (ls K)
  have hτ0inf : ℵ₀ ≤ τ0 := le_max_right _ _
  have hτ0ρ : τ0 ≤ ρ := max_le hjoint hρ
  have hσ'inf : ℵ₀ ≤ σ' := hρ.trans (le_max_left _ _)
  have hσ'μ : σ' < μ := max_lt hρμ (P.ls_lt hμ)
  have htσ' : P.D.t σ' ≤ μ := (P.t_lt hμ hσ'inf hσ'μ).le
  have hBc' : P.D.t σ' ≤ Model.card p.host.model := htσ'.trans hcardHost.ge
  have hBase' : P.D.t σ' ≤ Model.card base.model := htσ'.trans hcardBase.ge
  have hBcτ : P.D.t τ0 ≤ Model.card p.host.model := (P.D.mono _ _ hτ0ρ).trans hBc
  have hBaseτ : P.D.t τ0 ≤ Model.card base.model := (P.D.mono _ _ hτ0ρ).trans hBasec
  have hsameτ := P.D.same_relevel hjoint hρ hτ0inf (le_max_left ρ (ls K))
    (hτ0ρ.trans (le_max_left ρ (ls K))) (le_max_right ρ (ls K)) p.host.mem base.mem
    hBc hBasec hBc' hBase' hBcτ hBaseτ xs ys hfin (le_max_left _ _)
    (id : (p.idx ⊕ ι) → p.idx ⊕ ι)
  simp only [id] at hsameτ
  have hSame : P.D.SameD p.host.model base.model xs ys :=
    ⟨p.host.mem, base.mem, hBcτ, hBaseτ, hsameτ⟩
  have hαμ : #(p.idx ⊕ ι) < μ := hjoint.trans_lt hρμ
  have hαν : #(p.idx ⊕ ι) < p.ν := by simpa [hνμ] using hαμ
  have hDeq :=
    (SingleModelData.diagramEq_iff_sameD (hμ := p.hν) (hν := hμ) p.host base xs ys hαν
      hαμ).mpr hSame
  simpa [SingleModelData.scheme, xs, ys] using hDeq

private theorem exists_gluing_of_cluster_copies
    {I J : Type u} [LinearOrder I] [LinearOrder J] (C : ChartSupport I J)
    {σ κ : Cardinal.{u}} (hσ : ℵ₀ ≤ σ) (hκ : ℵ₀ ≤ κ)
    (hsup : #C.support ≤ σ) (hfill : OrderFillsCuts (σ + κ) I)
    (κIndex : Type u) (hκI : #κIndex ≤ κ) :
    ∃ glueEmb : κIndex → C.unshared ↪o I,
      (∀ i y (a : C.anchorIdx),
        (a.val < glueEmb i y ↔ C.old a.val < y.val) ∧ (glueEmb i y < a.val ↔ y.val < C.old a.val)) ∧
      (∀ q q' : C.Cluster, q ≠ q' →
        Disjoint (C.slotCarrier (C.clusterRep q)) (C.slotCarrier (C.clusterRep q'))) ∧
      (∀ i y, glueEmb i y ∈ infra69ClusterRegion C hσ hκ hsup hfill κIndex hκI
        (C.clusterMk y) i) := by
  classical
  let spec (q : C.Cluster) :=
    infra_69_clusterCopy_spec C hσ hκ hsup hfill κIndex hκI q
  have hmem (q : C.Cluster) := (spec q).1
  have hside (q : C.Cluster) := (spec q).2.2.2.2
  let ypt (y : C.unshared) : ↥(C.clusterAt (C.clusterRep (C.clusterMk y))) :=
    ⟨y.val, ⟨y.property, Quotient.exact (C.clusterRepPoint_spec (C.clusterMk y))⟩⟩
  let glue (i : κIndex) (y : C.unshared) : I :=
    infra69ClusterCopy C hσ hκ hsup hfill κIndex hκI (C.clusterMk y) i (ypt y)
  have hsideY (i : κIndex) (y : C.unshared) (a : C.anchorIdx) :
      (a.val < glue i y ↔ C.old a.val < y.val) ∧ (glue i y < a.val ↔ y.val < C.old a.val) := by
    let q := C.clusterMk y
    have hs := hside q i (ypt y) a
    have hcut : C.SameCut (C.clusterRep q) y.val := (ypt y).property.2
    have hL : C.old a.val < C.clusterRep q ↔ C.old a.val < y.val := hcut a.val
    have hrne : C.clusterRep q ≠ C.old a.val := by
      intro h
      exact (C.clusterRepPoint q).property.2 ⟨a.val, h.symm⟩
    have hyne : y.val ≠ C.old a.val := by
      intro h
      exact y.property.2 ⟨a.val, h.symm⟩
    have hRep : C.clusterRep q < C.old a.val ↔ ¬ C.old a.val < C.clusterRep q := by
      constructor
      · exact fun h => not_lt_of_gt h
      · intro hnot
        rcases lt_trichotomy (C.clusterRep q) (C.old a.val) with hlt | heq | hgt
        · exact hlt
        · exact absurd heq hrne
        · exact absurd hgt hnot
    have hPt : y.val < C.old a.val ↔ ¬ C.old a.val < y.val := by
      constructor
      · exact fun h => not_lt_of_gt h
      · intro hnot
        rcases lt_trichotomy y.val (C.old a.val) with hlt | heq | hgt
        · exact hlt
        · exact absurd heq hyne
        · exact absurd hgt hnot
    refine ⟨?_, ?_⟩
    · have hglue : a.val < glue i y ↔ C.old a.val < C.clusterRep q := by
        simpa [glue, q] using hs.1
      exact hglue.trans hL
    · have hglue : glue i y < a.val ↔ C.clusterRep q < C.old a.val := by
        simpa [glue, q] using hs.2
      exact hglue.trans (hRep.trans (hL.not.trans hPt.symm))
  have hslots (q q' : C.Cluster) (hq : q ≠ q') :
      Disjoint (C.slotCarrier (C.clusterRep q)) (C.slotCarrier (C.clusterRep q')) := by
    suffices hlt : ∀ {q q' : C.Cluster}, q < q' →
        Disjoint (C.slotCarrier (C.clusterRep q)) (C.slotCarrier (C.clusterRep q')) by
      rcases lt_trichotomy q q' with hlt' | heq | hgt
      · exact hlt hlt'
      · exact absurd heq hq
      · exact (hlt hgt).symm
    intro q q' hlt
    let y := C.clusterRepPoint q
    let z := C.clusterRepPoint q'
    have hltJ : y.val < z.val := C.cluster_lt_iff.mp hlt
    have hcut : ¬ C.SameCut y.val z.val := by
      intro hs
      exact ne_of_lt hlt (by
        have hmk : C.clusterMk y = C.clusterMk z := Quotient.sound hs
        have hyq : C.clusterMk y = q := C.clusterRepPoint_spec q
        have hzq : C.clusterMk z = q' := C.clusterRepPoint_spec q'
        exact hyq.symm.trans (hmk.trans hzq))
    obtain ⟨a, hy, hz⟩ := C.exists_anchor_between hltJ hcut
    rw [Set.disjoint_left]
    intro i hiQ hiQ'
    have hb : C.old a.val ∈ C.anchors := a.property
    have hnot : ¬ C.old a.val < y.val := not_lt_of_gt hy
    have hnoti : ¬ C.old a.val < C.old i := (hiQ _ hb).not.mpr hnot
    have hzi : C.old a.val < C.old i := (hiQ' _ hb).mpr hz
    exact not_lt_of_ge (le_of_not_gt hnoti) hzi
  have hglueMono (i : κIndex) : StrictMono (glue i) := by
    intro y z hyz
    by_cases hcut : C.clusterMk y = C.clusterMk z
    · have hS : C.SameCut (C.clusterRep (C.clusterMk y)) z.val := by
        rw [hcut]
        exact (ypt z).property.2
      let zpt : ↥(C.clusterAt (C.clusterRep (C.clusterMk y))) := ⟨z.val, ⟨z.property, hS⟩⟩
      have hltp : ypt y < zpt := Subtype.coe_lt_coe.mp (Subtype.coe_lt_coe.mpr hyz)
      have himg :=
        (infra69ClusterCopy C hσ hκ hsup hfill κIndex hκI (C.clusterMk y) i).strictMono hltp
      have hmemiff : ∀ x : J,
          x ∈ C.clusterAt (C.clusterRep (C.clusterMk y)) ↔
          x ∈ C.clusterAt (C.clusterRep (C.clusterMk z)) := by
        intro x
        rw [hcut]
      have hpt : zpt ≍ ypt z := (Subtype.heq_iff_coe_eq hmemiff).mpr rfl
      have hfun := congr_arg_heq
        (fun q : C.Cluster =>
          (infra69ClusterCopy C hσ hκ hsup hfill κIndex hκI q i :
            ↥(C.clusterAt (C.clusterRep q)) → I)) hcut
      have himgeq := congr_heq hfun hpt
      calc glue i y
          = (infra69ClusterCopy C hσ hκ hsup hfill κIndex hκI (C.clusterMk y) i) (ypt y) := rfl
        _ < (infra69ClusterCopy C hσ hκ hsup hfill κIndex hκI (C.clusterMk y) i) zpt := himg
        _ = (infra69ClusterCopy C hσ hκ hsup hfill κIndex hκI (C.clusterMk z) i) (ypt z) :=
            himgeq
        _ = glue i z := rfl
    · have hmk : C.clusterMk y < C.clusterMk z :=
        lt_of_le_of_ne (C.clusterMk_mono hyz.le) hcut
      have hneCut : ¬ C.SameCut y.val z.val := fun hs => hcut (Quotient.sound hs)
      obtain ⟨a, hleft, hright⟩ :=
        C.exists_anchor_between (Subtype.coe_lt_coe.mpr hyz) hneCut
      exact ((hsideY i y a).2.mpr hleft).trans ((hsideY i z a).1.mpr hright)
  let glueEmb (i : κIndex) : C.unshared ↪o I :=
    OrderEmbedding.ofStrictMono (glue i) (hglueMono i)
  exact ⟨glueEmb, hsideY, hslots, fun i y => hmem (C.clusterMk y) i (ypt y)⟩

private def unsharedPoint {I J : Type u} [LinearOrder I] [LinearOrder J] (C : ChartSupport I J)
    (j : J) (hj : j ∈ C.support) (hn : ¬ ∃ t : I, C.old t = j) : C.unshared :=
  ⟨j, ⟨hj, by simpa [Set.mem_range] using hn⟩⟩

private noncomputable def gluedPosition {I J : Type u} [LinearOrder I] [LinearOrder J]
    (C : ChartSupport I J) (glue : C.unshared ↪o I) (j : J) (hj : j ∈ C.support) : I := by
  classical
  exact if h : ∃ t : I, C.old t = j then Classical.choose h else glue (unsharedPoint C j hj h)

private theorem gluedPosition_lt {I J : Type u} [LinearOrder I] [LinearOrder J]
    (C : ChartSupport I J) (glue : C.unshared ↪o I)
    (hsideY : ∀ (y : C.unshared) (a : C.anchorIdx),
      (a.val < glue y ↔ C.old a.val < y.val) ∧ (glue y < a.val ↔ y.val < C.old a.val))
    {j j' : J} (hj : j ∈ C.support) (hj' : j' ∈ C.support) (hlt : j < j') :
    gluedPosition C glue j hj < gluedPosition C glue j' hj' := by
  classical
  by_cases h : ∃ t : I, C.old t = j
  · by_cases h' : ∃ t : I, C.old t = j'
    · have h1 := Classical.choose_spec h
      have h2 := Classical.choose_spec h'
      have : C.old (Classical.choose h) < C.old (Classical.choose h') := by
        rw [h1, h2]; exact hlt
      simpa [gluedPosition, dite_eq_left h, dite_eq_left h'] using (C.old.lt_iff_lt).mp this
    · have h1 := Classical.choose_spec h
      have hsh : j ∈ C.shared := ⟨hj, ⟨Classical.choose h, h1⟩⟩
      have ha : C.old (Classical.choose h) ∈ C.anchors := by
        rw [h1]
        exact Set.mem_union_left C.sepImage hsh
      let a : C.anchorIdx := ⟨Classical.choose h, ha⟩
      have hlt' : C.old a.val < (unsharedPoint C j' hj' h').val := by
        have hpre : C.old (Classical.choose h) < j' := by simpa [h1] using hlt
        simpa [a, unsharedPoint] using hpre
      have hcmp := (hsideY (unsharedPoint C j' hj' h') a).1.mpr hlt'
      simpa [gluedPosition, dite_eq_left h, dite_eq_right h', a] using hcmp
  · by_cases h' : ∃ t : I, C.old t = j'
    · have h2 := Classical.choose_spec h'
      have hsh : j' ∈ C.shared := ⟨hj', ⟨Classical.choose h', h2⟩⟩
      have ha : C.old (Classical.choose h') ∈ C.anchors := by
        rw [h2]
        exact Set.mem_union_left C.sepImage hsh
      let a : C.anchorIdx := ⟨Classical.choose h', ha⟩
      have hlt' : (unsharedPoint C j hj h).val < C.old a.val := by
        have hpre : j < C.old (Classical.choose h') := by simpa [h2] using hlt
        simpa [a, unsharedPoint] using hpre
      have hcmp := (hsideY (unsharedPoint C j hj h) a).2.mpr hlt'
      simpa [gluedPosition, dite_eq_right h, dite_eq_left h', a] using hcmp
    · have hpts : unsharedPoint C j hj h < unsharedPoint C j' hj' h' := Subtype.coe_lt_coe.mp hlt
      simpa [gluedPosition, dite_eq_right h, dite_eq_right h'] using glue.strictMono hpts

private theorem sum_card_le_max_of_infinite {α β : Type u} {σ τ : Cardinal.{u}}
    (hσ : ℵ₀ ≤ σ) (hα : #α ≤ σ) (hβ : #β ≤ τ) : #(α ⊕ β) ≤ max σ τ := by
  rw [mk_sum, lift_id, lift_id]
  exact (add_le_add hα hβ).trans_eq (add_eq_max hσ)

private theorem support_copy_sequence_of_shared
    (P : SingleModelData K)
    {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible)
    (base : P.scheme.Object μ hμ)
    (p : TupleOver K oneVertexShape P.scheme hμ base) (hνμ : p.ν = μ)
    (σ τ κ : Cardinal.{u}) (hσ : ℵ₀ ≤ σ) (hσμ : σ < μ) (hidx : #p.idx ≤ σ) (hτμ : τ < μ)
    {I : Type u} [LinearOrder I] [Nonempty I] (hI : #I = μ)
    (e : (P.E.obj I).carrier ≃[K.τ] base.model.carrier)
    (incl : Language.Embedding K.τ (P.E.obj I).carrier p.host.model.carrier)
    (d : p.idx → p.host.model.carrier)
    (hincl : ∀ a, incl a = (p.incl.onVertex PUnit.unit) (e a))
    (hd : ∀ a, d a = p.host.val (p.val a))
    (Q : Placement P.E.lab P.E.arity I p.idx)
    (hlifts : ∀ {β : Type u} (ρ : Cardinal.{u}), ℵ₀ ≤ ρ → ρ ≤ max σ τ →
      ∀ (q : β → (P.E.obj I).carrier) (hj : #(p.idx ⊕ β) ≤ ρ),
        Q.Lifts P.E P.D p.host.mem incl d ρ hj q)
    (hshared : ∀ a, termSupport (Q.z a) ⊆ Set.range (⇑Q.f))
    (κIndex : Type u) (hκcard : #κIndex = κ) (hconcat : #(κIndex × p.idx) < μ) :
    ∃ seq : ApproximationSequence p, seq.τ = τ ∧ #(seq.κIndex) = κ := by
  classical
  let pull (a : p.idx) : Occurrence K oneVertexShape (P.scheme.asSystem hμ base) :=
    base.occ (e (P.E.realize ((Q.z a).pullback Q.f (hshared a))))
  exact @infra_69_sequence_of_hits K oneVertexShape P.scheme μ hμ base
    p τ κ κIndex hκcard (fun _ a => pull a) hconcat I
    (fun _ => (∅ : Set I)) (fun _ _ _ => empty_disjoint _)
    (fun {_} _ _ => (∅ : Set I)) (fun {_} _ _ => Set.finite_empty)
    (fun {ι} Z hι _ _ => by
      let ρ : Cardinal.{u} := max σ τ
      have hρ : ℵ₀ ≤ ρ := hσ.trans (le_max_left _ _)
      have hρμ : ρ < μ := max_lt hσμ hτμ
      have hjoint : #(p.idx ⊕ ι) ≤ ρ := sum_card_le_max_of_infinite hσ hidx hι
      let qv : ι → (P.E.obj I).carrier := fun j => e.symm (base.val (Z j))
      exact infra_69_shared_diagramEq P hμ base p hνμ hI e incl d hincl hd Q hshared
        pull (fun _ => rfl) Z hρ hρμ hjoint qv (fun j => e.apply_symm_apply _)
        (hlifts ρ hρ le_rfl qv hjoint))
open Classical in
/-- Build the support-copy sequence on a chart that already carries both the placement and
the room for the copies. `Q` lifts every joint of size at most `max σ τ`, and `I` fills cuts
of size `σ + κ`, so each unshared cluster can be copied into `κ` disjoint regions of `I`.
An index whose query supports miss those regions is off-hit, and
`infra_69_off_hit_diagramEq` gives `D(vᵢ, Z) = p ↾ Z`. The remaining indices are bounded by
`infra_69_finitary_exceptions`. When every support already lies on `I`, the pullback of `Q`
is the copy and there are no exceptions. -/
theorem infra_69_support_copy_sequence
    (P : SingleModelData K)
    {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible)
    (base : P.scheme.Object μ hμ)
    (p : TupleOver K oneVertexShape P.scheme hμ base)
    (hνμ : p.ν = μ)
    (σ τ κ : Cardinal.{u})
    (hσ : ℵ₀ ≤ σ) (hσμ : σ < μ) (hidx : #p.idx ≤ σ)
    (_hτ : ℵ₀ ≤ τ) (hτμ : τ < μ)
    (hκ : ℵ₀ ≤ κ) (_hκμ : κ < μ)
    (hprod : κ * #p.idx < μ)
    {I : Type u} [LinearOrder I] [Nonempty I] (hI : #I = μ)
    (hfill : OrderFillsCuts (σ + κ) I)
    (e : (P.E.obj I).carrier ≃[K.τ] base.model.carrier)
    (incl : Language.Embedding K.τ (P.E.obj I).carrier p.host.model.carrier)
    (d : p.idx → p.host.model.carrier)
    (hincl : ∀ a, incl a = (p.incl.onVertex PUnit.unit) (e a))
    (hd : ∀ a, d a = p.host.val (p.val a))
    (Q : Placement P.E.lab P.E.arity I p.idx)
    (hlifts : ∀ {β : Type u} (ρ : Cardinal.{u}), ℵ₀ ≤ ρ → ρ ≤ max σ τ →
      ∀ (q : β → (P.E.obj I).carrier) (hj : #(p.idx ⊕ β) ≤ ρ),
        Q.Lifts P.E P.D p.host.mem incl d ρ hj q) :
    ∃ seq : ApproximationSequence p, seq.τ = τ ∧ #(seq.κIndex) = κ := by
  classical
  let C : ChartSupport I Q.J := { old := Q.f, support := tupleSupport Q.z }
  have hsup : #C.support ≤ σ := (mk_tupleSupport_le hidx Q.z).trans_eq (max_eq_right hσ)
  let κIndex : Type u := (ord κ).ToType
  have hκcard : #κIndex = κ := Cardinal.mk_ord_toType κ; have hκI : #κIndex ≤ κ := le_of_eq hκcard
  have hconcat : #(κIndex × p.idx) < μ := by simpa only [mk_prod, lift_id, hκcard] using hprod
  by_cases hne : Nonempty C.unshared
  · obtain ⟨glueEmb, hsideY, hslots, hcopyMem⟩ :=
      exists_gluing_of_cluster_copies C hσ hκ hsup hfill κIndex hκI
    let spec (q : C.Cluster) := infra_69_clusterCopy_spec C hσ hκ hsup hfill κIndex hκI q
    have hsub (q : C.Cluster) := (spec q).2.1; have hconv (q : C.Cluster) := (spec q).2.2.1
    have hconv (q : C.Cluster) := (spec q).2.2.1; have hdisjC (q : C.Cluster) := (spec q).2.2.2.1
    let toU (j : Q.J) (hj : j ∈ tupleSupport Q.z) (hn : ¬ ∃ t : I, C.old t = j) : C.unshared :=
      unsharedPoint C j hj hn
    let locPos (i : κIndex) (j : Q.J) (hj : j ∈ tupleSupport Q.z) : I :=
      gluedPosition C (glueEmb i) j hj
    let copyTerm (i : κIndex) (a : p.idx) : SupportTerm P.E.lab P.E.arity I :=
      { label := (Q.z a).label
        pos := fun k => locPos i ((Q.z a).pos k)
          (termSupport_subset_tupleSupport Q.z a (Set.mem_range_self k))
        increasing := fun k k' hk =>
          gluedPosition_lt C (glueEmb i) (hsideY i)
            (termSupport_subset_tupleSupport Q.z a (Set.mem_range_self k))
            (termSupport_subset_tupleSupport Q.z a (Set.mem_range_self k'))
            ((Q.z a).increasing hk) }
    let family (i : κIndex) (a : p.idx) : Occurrence K oneVertexShape (P.scheme.asSystem hμ base) :=
      base.occ (e (P.E.realize (copyTerm i a)))
    let hitRegion (i : κIndex) : Set I :=
      ⋃ q : C.Cluster, infra69ClusterRegion C hσ hκ hsup hfill κIndex hκI q i
    have hdisjHit : ∀ i j, i ≠ j → Disjoint (hitRegion i) (hitRegion j) := by
      intro i j hneij
      refine Set.disjoint_iUnion_left.mpr (fun q => Set.disjoint_iUnion_right.mpr (fun q' => ?_))
      by_cases hqq : q = q'
      · subst hqq
        exact hdisjC q i j hneij
      · exact (hslots q q' hqq).mono (hsub q i) (hsub q' j)
    exact @infra_69_sequence_of_hits K oneVertexShape P.scheme μ hμ base
      p τ κ κIndex hκcard family hconcat I hitRegion hdisjHit
      (fun {_} Z z => termSupport (supportTermOf P.E (e.symm (base.val (Z z)))))
      (fun {_} Z z =>
        Set.finite_range (supportTermOf P.E (e.symm (base.val (Z z)))).pos)
      (fun {ι} Z hι i hmiss => by
        let qv : _ → (P.E.obj I).carrier := fun j => e.symm (base.val (Z j))
        let querySet : Set I :=
          ⋃ j, termSupport (supportTermOf P.E (qv j))
        let H : ChartOffHit I Q.J := {
          C := C
          copy := glueEmb i
          hslot := fun y a => hsideY i y a
          region := fun q => infra69ClusterRegion C hσ hκ hsup hfill κIndex hκI q i
          copy_mem := hcopyMem i
          convex := fun q => hconv q i
          disjoint_region := fun q q' hqq => (hslots q q' hqq).mono (hsub q i) (hsub q' i)
          query := querySet
          query_off := fun q => by
            rw [Set.disjoint_left]; intro x hx hxR
            rcases Set.mem_iUnion.mp hx with ⟨j, hj⟩
            exact hmiss j x hj (Set.mem_iUnion.mpr ⟨q, hxR⟩)
          nonempty_unshared := hne }
        have hposMem (a : p.idx) (k : Fin (P.E.arity (Q.z a).label)) :
            (Q.z a).pos k ∈ tupleSupport Q.z :=
          termSupport_subset_tupleSupport Q.z a (Set.mem_range_self k)
        let parmOf (j : Q.J) (hj : j ∈ tupleSupport Q.z) (h : ∃ t : I, C.old t = j) : H.Parm :=
          ⟨Classical.choose h, Or.inr (by
            have hsh : j ∈ C.shared := ⟨hj, h⟩; rw [Classical.choose_spec h]
            exact Set.mem_union_left C.sepImage hsh)⟩
        let posSrc (j : Q.J) (hj : j ∈ tupleSupport Q.z) :
            CopyInterchange.Src H.interchange :=
          if h : ∃ t : I, C.old t = j then ⟨Sum.inr (parmOf j hj h)⟩
          else ⟨Sum.inl (toU j hj h)⟩
        have hsrcEmb (j : Q.J) (hj : j ∈ tupleSupport Q.z) :
            H.interchange.srcEmb (posSrc j hj) = j := by
          unfold posSrc; split
          · rename_i h; exact Classical.choose_spec h
          · rfl
        let t (a : p.idx) :
            SupportTerm P.E.lab P.E.arity (CopyInterchange.Src H.interchange) :=
          { label := (Q.z a).label
            pos := fun k => posSrc ((Q.z a).pos k) (hposMem a k)
            increasing := fun k k' hk => by
              rw [← H.interchange.srcEmb.lt_iff_lt]
              rw [hsrcEmb _ (hposMem a k), hsrcEmb _ (hposMem a k')]
              exact (Q.z a).increasing hk }
        let s (b : ι) :
            SupportTerm P.E.lab P.E.arity (CopyInterchange.Src H.interchange) :=
          { label := (supportTermOf P.E (qv b)).label
            pos := fun k =>
              ⟨Sum.inr ⟨(supportTermOf P.E (qv b)).pos k,
                Or.inl (Set.mem_iUnion.mpr ⟨b, Set.mem_range_self k⟩)⟩⟩
            increasing := fun k k' hk => by
              simp only [CopyInterchange.src_lt_iff, CopyInterchange.sumOrig_inr]
              exact (C.old.lt_iff_lt).mpr ((supportTermOf P.E (qv b)).increasing hk) }
        have hs : ∀ b k, (s b).pos k ∉ H.interchange.regions.first := by
          intro b k hf; rcases hf with ⟨c, hc⟩; simp only [s] at hc; cases hc
        have ht : ∀ a k, (t a).pos k ∉ H.interchange.regions.second := by
          intro a k hsec; rcases hsec with ⟨p, hpval, ⟨c, hcross⟩⟩
          by_cases hex : ∃ t0 : I, C.old t0 = (Q.z a).pos k
          · have hval : ((t a).pos k).val = Sum.inr (parmOf _ (hposMem a k) hex) := by
              simp [t, posSrc, dite_eq_left hex]
            rw [hval] at hpval; injection hpval with hpeq
            have hp1 : p.val = Classical.choose hex := by rw [← hpeq]
            have hsh : (Q.z a).pos k ∈ C.shared := ⟨hposMem a k, hex⟩
            have ha : C.old p.val ∈ C.anchors := by
              rw [hp1, Classical.choose_spec hex]
              exact Set.mem_union_left C.sepImage hsh
            have hiff : H.interchange.leftOrig c p ↔ H.interchange.leftCopy c p := by
              change C.old p.val < c.val ↔ C.old p.val < C.old (H.copy c)
              rw [C.old.lt_iff_lt]; exact (H.hslot c ⟨p.val, ha⟩).1.symm
            exact hcross (propext hiff)
          · simp [t, posSrc, dite_eq_right hex] at hpval
        have hplaced : ∀ c,
            SupportTerm.along H.interchange.srcEmb ((Sum.elim t s) c) =
              Q.joint (fun b => supportTermOf P.E (qv b)) c := by
          intro c; cases c with
          | inl a =>
            refine SupportTerm.ext_of_label_eq rfl fun k => ?_
            simp only [SupportTerm.along, Sum.elim_inl, t, Placement.joint]
            exact hsrcEmb _ (hposMem a k)
          | inr b =>
            refine SupportTerm.ext_of_label_eq rfl fun k => ?_
            simp only [SupportTerm.along, Sum.elim_inr, s, Placement.joint,
              CopyInterchange.srcEmb_apply, CopyInterchange.sumOrig_inr]
            rfl
        have hread : ∀ c, seqJoint (family i) Z c =
            base.occ (e (P.E.realize
              (H.readCopy (H.interchange.movedJoint t s ht hs c)))) := by
          intro c; cases c with
          | inl a =>
            have hterm : copyTerm i a =
                H.readCopy (H.interchange.movedJoint t s ht hs (Sum.inl a)) := by
              refine SupportTerm.ext_of_label_eq rfl fun k => ?_
              apply C.old.injective
              let u := H.interchange.movedJoint t s ht hs (Sum.inl a)
              have hEq : C.old ((H.readCopy u).pos k) =
                  H.interchange.dstEmb (u.pos k) :=
                Classical.choose_spec
                  (H.dstAlong_support_subset_old u (Set.mem_range_self k))
              suffices hL : C.old ((copyTerm i a).pos k) =
                  H.interchange.dstEmb (u.pos k) from hL.trans hEq.symm
              have hmove : u.pos k = H.interchange.srcDstEquiv ((t a).pos k) := rfl
              rw [hmove, CopyInterchange.dstEmb_apply, CopyInterchange.srcDstEquiv_val]
              by_cases hex : ∃ t0 : I, C.old t0 = (Q.z a).pos k
              · simp only [t, posSrc, copyTerm, locPos, gluedPosition, dite_eq_left hex, parmOf,
                  CopyInterchange.sumCopy_inr]; rfl
              · simp only [t, posSrc, copyTerm, locPos, gluedPosition, dite_eq_right hex,
                  CopyInterchange.sumCopy_inl]; rfl
            simp [seqJoint, family, hterm]; rfl
          | inr b =>
            have hterm : H.readCopy (H.interchange.movedJoint t s ht hs (Sum.inr b)) =
                supportTermOf P.E (qv b) := by
              refine SupportTerm.ext_of_label_eq rfl fun k => ?_
              apply C.old.injective
              let u := H.interchange.movedJoint t s ht hs (Sum.inr b)
              have hEq : C.old ((H.readCopy u).pos k) =
                  H.interchange.dstEmb (u.pos k) :=
                Classical.choose_spec
                  (H.dstAlong_support_subset_old u (Set.mem_range_self k))
              have hmove : u.pos k = H.interchange.srcDstEquiv ((s b).pos k) := rfl
              rw [hEq, hmove, CopyInterchange.dstEmb_apply, CopyInterchange.srcDstEquiv_val]
              apply congrArg (⇑C.old); apply congrArg (supportTermOf P.E (qv b)).pos
              exact (Fin.ext rfl).symm
            simp only [seqJoint, hterm, realize_supportTermOf, qv, e.apply_symm_apply]
            exact (SMObject.occ_val base (Z b)).symm
        let ρ : Cardinal.{u} := max σ τ
        have hρ : ℵ₀ ≤ ρ := hσ.trans (le_max_left _ _); have hρμ : ρ < μ := max_lt hσμ hτμ
        have hjoint : #(p.idx ⊕ ι) ≤ ρ := sum_card_le_max_of_infinite hσ hidx hι
        simpa [OffHitCopyDiagramEq] using
          infra_69_off_hit_diagramEq P hμ base p hνμ i family Z hI e Q H
            hρ hρμ hjoint qv t s ht hs hplaced hread
            (fun j => e.apply_symm_apply (base.val (Z j)))
            incl d hincl hd (hlifts ρ hρ le_rfl qv hjoint))
  · have hshared : ∀ a, termSupport (Q.z a) ⊆ Set.range (⇑Q.f) := by
      intro a x hx; by_contra hnot
      exact hne ⟨⟨x, ⟨termSupport_subset_tupleSupport Q.z a hx, hnot⟩⟩⟩
    exact support_copy_sequence_of_shared P hμ base p hνμ σ τ κ hσ hσμ hidx hτμ hI e incl d
      hincl hd Q hlifts hshared κIndex hκcard hconcat


open Classical in
/-- **Infra `infra_69_assemble`:** Package the support-copy family into an
`ApproximationSequence` (Def 6.8: `concat_bounded`, `few_exceptions`).

On `SingleModelData`, matching `infra_69_place_type` and `infra_69_off_hit_diagramEq`.
Present `A` on the padded chart (`infra_69_present_padded`: Lemmas 5.5 and 5.4, cut filling
at `σ + κ`). Read `p` across the chart equivalence. Place it by the padded clause
`infra_69_place_on_fills` — not by `infra_69_place_type`, whose skeleton does not fill cuts.
`infra_69_support_copy_sequence` is the `κ`-family (`concat_bounded`, `few_exceptions`).

A general `WorkingScheme` has no order presentation and no `Placement`. This statement is
the single-model chain. `TupleOver.InBase` and `ApproximationSequence.ofConstFamily` are
not used. The level must be closed under the `σ⁺` profile recursion; a `{D.t, g}`-closure
point need not be. -/
theorem infra_69_assemble
    (P : SingleModelData K)
    {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible)
    (base : P.scheme.Object μ hμ)
    (p : TupleOver K oneVertexShape P.scheme hμ base)
    (hνμ : p.ν = μ)
    (σ τ κ : Cardinal.{u})
    (hσ : ℵ₀ ≤ σ) (hσμ : σ < μ) (hidx : #p.idx ≤ σ)
    (hτ : ℵ₀ ≤ τ) (hτμ : τ < μ)
    (hκ : ℵ₀ ≤ κ) (hκμ : κ < μ)
    (hprod : κ * #p.idx < μ)
    (hclosed : infra69PadRecursionClosed σ (max (ls K) ℵ₀)
      (max (max σ τ) (max (ls K) ℵ₀)) μ) :
    ∃ seq : ApproximationSequence p, seq.τ = τ ∧ #(seq.κIndex) = κ := by
  have hμSL : μ.IsStrongLimit := hμ.1.working.strongLimit
  have hη : ℵ₀ ≤ σ + κ := hσ.trans (self_le_add_right σ κ)
  have hημ : σ + κ < μ := add_lt_of_lt (P.aleph0_le hμ) hσμ hκμ
  obtain ⟨I, lo, neI, pad, hIcard, _, hfills, hex⟩ :=
    infra_69_present_padded (S := oneVertexShape) (W := P.scheme) (F := P.template)
      (hpres := P.hasPresentations) P.hasChainUnions hμ hμSL (η := σ + κ) hη hημ base
  let : LinearOrder I := lo
  let : Nonempty I := neI
  let : IsPadded I := pad
  obtain ⟨_, _, hIA⟩ := hex
  obtain ⟨e⟩ := hIA PUnit.unit
  let incl : Language.Embedding K.τ (P.E.obj I).carrier p.host.model.carrier :=
    (p.incl.onVertex PUnit.unit).comp e.toEmbedding
  let d : p.idx → p.host.model.carrier := fun i => p.host.val (p.val i)
  have hstrong : K.Strong incl :=
    K.strong_trans e.toEmbedding (p.incl.onVertex PUnit.unit)
      (strong_of_equiv K e (P.hE I)) (p.incl.onVertex_strong PUnit.unit)
  obtain ⟨Q, hQ⟩ :=
    infra_69_place_on_fills P hμ base p hνμ hσ hσμ hidx hτ hτμ hIcard e incl d
      hstrong (fun _ => rfl) (fun _ => rfl) hclosed
  have hfill : OrderFillsCuts (σ + κ) I := hfills (σ + κ) le_rfl
  exact infra_69_support_copy_sequence P hμ base p hνμ σ τ κ hσ hσμ hidx hτ hτμ hκ hκμ
    hprod hIcard hfill e incl d (fun _ => rfl) (fun _ => rfl) Q hQ


/-! ## Recursion-closed eligible levels -/

open Classical in
/-- Countable iteration that closes under `{t, g}` and under one full `σ⁺` profile recursion. -/
noncomputable def recursionTailTower (t g : Cardinal.{u} → Cardinal.{u})
    (σ b κ : Cardinal.{u}) : ℕ → Cardinal.{u}
  | 0 => max κ (max σ (max b ℵ₀))
  | n + 1 =>
      Order.succ (max
        ((2 : Cardinal.{u}) ^ recursionTailTower t g σ b κ n ⊔
          closureBound t g (recursionTailTower t g σ b κ n))
        (infra69PadRecursion σ b (recursionTailTower t g σ b κ n) (Order.succ σ).ord))

open Classical in
theorem recursionTailTower_strictMono (t g : Cardinal.{u} → Cardinal.{u})
    (σ b κ : Cardinal.{u}) : StrictMono (recursionTailTower t g σ b κ) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have hlt : recursionTailTower t g σ b κ n <
      max ((2 : Cardinal.{u}) ^ recursionTailTower t g σ b κ n ⊔
          closureBound t g (recursionTailTower t g σ b κ n))
        (infra69PadRecursion σ b (recursionTailTower t g σ b κ n) (Order.succ σ).ord) :=
    (cantor _).trans_le (le_sup_left.trans (le_max_left _ _))
  exact hlt.trans (Order.lt_succ _)

open Classical in
theorem recursionTailTower_le_iSup (t g : Cardinal.{u} → Cardinal.{u})
    (σ b κ : Cardinal.{u}) (n : ℕ) :
    recursionTailTower t g σ b κ n ≤ ⨆ n, recursionTailTower t g σ b κ n :=
  le_ciSup (f := recursionTailTower t g σ b κ) bddAbove_of_small n

open Classical in
/-- Eligible levels on which every smaller test size is profile-recursion closed. -/
def recursionClosedLevels (P : SingleModelData K) (σ : Cardinal.{u}) : Set Cardinal.{u} :=
  {μ | μ ∈ P.eligible ∧ ∀ β₀, β₀ < μ →
    infra69PadRecursionClosed σ (max (ls K) ℵ₀) β₀ μ}

open Classical in
/-- **Infra `infra_69_recursion_tail`.** Above any start there is an eligible level closed
under the `σ⁺` profile recursion at every smaller test size. The tail used by Lemma 6.9
is this class. A closure point of `{D.t, g}` alone need not belong to it. -/
theorem infra_69_recursion_tail (P : SingleModelData K) {σ : Cardinal.{u}} (_hσ : ℵ₀ ≤ σ) :
    recursionClosedLevels P σ ⊆ P.eligible ∧
      ∀ κ : Cardinal.{u}, ∃ μ, κ ≤ μ ∧ μ ∈ recursionClosedLevels P σ := by
  refine ⟨fun μ hμ => hμ.1, fun κ => ?_⟩
  let b : Cardinal.{u} := max (ls K) ℵ₀
  let t := P.D.t
  let g := P.g
  let tower := recursionTailTower t g σ b (max κ (Order.succ (ls K)))
  let μ : Cardinal.{u} := ⨆ n, tower n
  have hμge : max κ (Order.succ (ls K)) ≤ μ :=
    (le_max_left _ _).trans (recursionTailTower_le_iSup t g σ b _ 0)
  have hinf : ℵ₀ ≤ μ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (recursionTailTower_le_iSup t g σ b _ 0)))
  have hSL : μ.IsStrongLimit := by
    refine ⟨(aleph0_pos.trans_le hinf).ne', fun x hx => ?_⟩
    obtain ⟨n, hn⟩ := (lt_ciSup_iff' (f := tower) bddAbove_of_small).mp hx
    exact (power_le_power_left two_ne_zero (le_of_lt hn)).trans_lt
      (((le_sup_left : (2 : Cardinal.{u}) ^ tower n ≤ _).trans (le_max_left _ _)).trans_lt
        ((Order.lt_succ _).trans_le (recursionTailTower_le_iSup t g σ b _ (n + 1))))
  have hcof : Ordinal.cof μ.ord = ℵ₀ := by
    rw [Ordinal.iSup_ord]
    exact cof_iSup_nat_of_strictMono (fun n => (tower n).ord)
      fun i j hij => ord_lt_ord.mpr
        (recursionTailTower_strictMono t g σ b (max κ (Order.succ (ls K))) hij)
  have hworking : IsWorkingLevel μ := ⟨hinf, hSL, hcof⟩
  have hclosed : IsClosurePoint {t, g} μ := by
    refine ⟨hworking, fun u hu => ⟨fun θ hθinf hθμ => ?_⟩⟩
    obtain ⟨n, hn⟩ := (lt_ciSup_iff' (f := tower) bddAbove_of_small).mp hθμ
    have hbound : t θ ⊔ g θ ≤ closureBound t g (tower n) :=
      le_closureBound t g (le_of_lt hn)
    have hstep : closureBound t g (tower n) < tower (n + 1) :=
      ((le_sup_right : closureBound t g (tower n) ≤ _).trans (le_max_left _ _)).trans_lt
        (Order.lt_succ _)
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · exact (le_sup_left.trans hbound).trans_lt (hstep.trans_le
        (recursionTailTower_le_iSup t g σ b _ (n + 1)))
    · rw [Set.mem_singleton_iff] at hu
      subst hu
      exact (le_sup_right.trans hbound).trans_lt (hstep.trans_le
        (recursionTailTower_le_iSup t g σ b _ (n + 1)))
  have hls : ls K < μ :=
    (Order.lt_succ (ls K)).trans_le ((le_max_right κ _).trans hμge)
  have hrec : ∀ β₀, β₀ < μ → infra69PadRecursionClosed σ b β₀ μ := by
    intro β₀ hβ
    obtain ⟨n, hn⟩ := (lt_ciSup_iff' (f := tower) bddAbove_of_small).mp hβ
    exact (infra_69_pad_recursion_mono_start (le_of_lt hn) _).trans_lt
      ((le_max_right _ _).trans_lt
        ((Order.lt_succ _).trans_le (recursionTailTower_le_iSup t g σ b _ (n + 1))))
  exact ⟨μ, (le_max_left _ _).trans hμge, ⟨hclosed, hls⟩, hrec⟩

open Classical in
/-- **Single-model Lemma 6.9.** At a recursion-closed eligible level, `infra_69_assemble`
supplies the approximation sequence. -/
theorem SingleModelData.exists_approximationSequence
    (P : SingleModelData K)
    {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible)
    (base : P.scheme.Object μ hμ)
    (p : TupleOver K oneVertexShape P.scheme hμ base)
    (hνμ : p.ν = μ)
    (σ τ κ : Cardinal.{u})
    (hσ : ℵ₀ ≤ σ) (hσμ : σ < μ) (hidx : #p.idx ≤ σ)
    (hτ : ℵ₀ ≤ τ) (hτμ : τ < μ)
    (hκ : ℵ₀ ≤ κ) (hκμ : κ < μ)
    (hprod : κ * #p.idx < μ)
    (hclosed : infra69PadRecursionClosed σ (max (ls K) ℵ₀)
      (max (max σ τ) (max (ls K) ℵ₀)) μ) :
    ∃ seq : ApproximationSequence p, seq.τ = τ ∧ #(seq.κIndex) = κ :=
  infra_69_assemble P hμ base p hνμ σ τ κ hσ hσμ hidx hτ hτμ hκ hκμ hprod hclosed

/-! ## Retired: `WorkingScheme.exists_approximationSequence`

The general-`WorkingScheme` form of Lemma 6.9 was removed (unused anywhere). A general
`WorkingScheme` has no order presentation and no `Placement`, and its `DiagramEq` is not the
image of `P.scheme.DiagramEq` under a categoricity carrier equivalence, so the support-copy
chain does not apply. Lemma 6.9 is `SingleModelData.exists_approximationSequence`
(`infra_69_assemble`). -/


open Classical in
/-- The `SystemArrow` of a one-vertex carrier equivalence between single-model objects. -/
noncomputable def infra69EquivArrow
    (P : SingleModelData K) {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible)
    (A B : P.scheme.Object μ hμ)
    (e : ((P.scheme.asSystem hμ B).obj PUnit.unit).carrier ≃[K.τ]
      ((P.scheme.asSystem hμ A).obj PUnit.unit).carrier) :
    SystemArrow K oneVertexShape (P.scheme.asSystem hμ B) (P.scheme.asSystem hμ A) :=
  oneVertexArrow e.toEmbedding (strong_of_equiv K e B.mem)


/- `infra_69_transfer_sequence` (cross-scheme sequence transfer) was removed: it was retired,
unused, and stated without the level hypotheses of Lemma 6.9 (`pA` is not the image of `pB`).
Approximation sequences for Theorem 6.10 are `SingleModelData.exists_approximationSequence`. -/

end
end AEC
