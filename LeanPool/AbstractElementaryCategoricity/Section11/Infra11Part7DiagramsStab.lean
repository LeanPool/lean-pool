/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part7Diagrams

/-!
- result: Proposition 5.8, first route (used for Proposition 11.7, Stage B8): stabilization of
  the level comparisons
- source: source/openai-tex/build/sections/11-geometric-systems.tex:464-466
- excerpt: "If γ ≥ κ is another sufficiently large eligible cardinal, there is consequently a
  projection from the γ comparison classes to the κ comparison classes. This projection is
  onto: an object at level κ embeds into one at level γ by identifying it with a chart and
  using an order arrow. The projections compose. Let b bound the numbers of classes. If strict
  refinement continued arbitrarily high, recursively choose b⁺ many successive strict
  refinements and then an eligible cardinal above all the chosen levels. At each strict
  refinement some pair of classes at this final level has equal images before the refinement
  and unequal images after it. A fixed pair can witness this only once, since unequal images
  cannot merge in a refinement. There are at most b² = b pairs, a contradiction. Thus the
  comparisons stabilize."

**Organisation.**
- `RouteScheme.Jump`: one strict refinement above a prescribed cardinal: levels `κ ≤ γ` and two
  lists in objects of level `γ` compared at `κ` and not at `γ`.
- `RouteScheme.Jump.false`: there are not strict refinements arbitrarily high. The `b⁺` many
  successive refinements are chosen by recursion along the well-order `(b⁺).ord`; the lists are
  moved to a common final level by `RouteScheme.exists_up`, and two refinements with the same
  pair of classes at the final level contradict each other.
- `RouteScheme.exists_stab`: the stabilization threshold for lists with at most `σ` entries.
- `RouteScheme.Theta`: a monotone threshold above which reversal and stabilization hold.

**Fidelity.** "an object at level κ embeds into one at level γ by identifying it with a chart
and using an order arrow" is replaced by `RouteScheme.exists_up`, which uses categoricity at
`κ` and a level-`κ` section of an object of level `γ` (mixed downward closure) instead of the
chart; no hypothesis is added.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

namespace RouteScheme

variable (A : RouteScheme K S)

/-- A strict refinement above `θ`, for lists indexed by `ι₀`. -/
structure Jump (ι₀ : Type u) (θ : Cardinal.{u}) where
  /-- The starting scale of the jump in the route scheme. -/
  κ : Cardinal.{u}
  /-- The eligible comparison level of the two jump objects. -/
  γ : Cardinal.{u}
  hκ : κ ∈ A.eligible
  hγ : γ ∈ A.eligible
  le₁ : θ ≤ κ
  le₂ : κ ≤ γ
  /-- The object carrying the first tuple of the jump comparison. -/
  X : A.Object γ hγ
  /-- The object carrying the second tuple of the jump comparison. -/
  Y : A.Object γ hγ
  /-- The occurrences of the comparison tuple in the first object. -/
  xs : ι₀ → Occurrence K S (A.asSystem hγ X)
  /-- The occurrences of the comparison tuple in the second object. -/
  ys : ι₀ → Occurrence K S (A.asSystem hγ Y)
  low : A.Cmp hκ X Y xs ys
  high : ¬ A.Cmp hγ X Y xs ys

/-- Strict refinements do not continue arbitrarily high. -/
theorem Jump.false (ι₀ : Type u) (J : ∀ θ : Cardinal.{u}, A.Jump ι₀ θ) : False := by
  classical
  obtain ⟨b, B, hB⟩ := A.orb ι₀
  let σ₀ : Cardinal.{u} := #ι₀
  let θb : Cardinal.{u} := σ₀ ⊔ A.revBound σ₀ ⊔ b
  let B' : Cardinal.{u} := B ⊔ ℵ₀
  let Ω : Type u := (Order.succ B').ord.ToType
  have hΩ : #Ω = Order.succ B' := Cardinal.mk_ord_toType _
  have : Nonempty Ω := by
    rw [← Cardinal.mk_ne_zero_iff, hΩ]
    exact (pos_of_gt (Order.lt_succ B')).ne'
  let t : Ω → Cardinal.{u} := wellFounded_lt.fix
    (fun ξ rec => θb ⊔ ⨆ η : {η : Ω // η < ξ}, (J (rec η.val η.property)).γ)
  have ht : ∀ ξ, t ξ = θb ⊔ ⨆ η : {η : Ω // η < ξ}, (J (t η.val)).γ :=
    fun ξ => wellFounded_lt.fix_eq _ ξ
  have hθt : ∀ ξ, θb ≤ t ξ := fun ξ => by
    rw [ht ξ]
    exact le_sup_left
  have hchain : ∀ η ξ : Ω, η < ξ → (J (t η)).γ ≤ t ξ := by
    intro η ξ h
    rw [ht ξ]
    exact le_trans (le_ciSup (f := fun η : {η : Ω // η < ξ} => (J (t η.val)).γ)
      bddAbove_of_small ⟨η, h⟩) le_sup_right
  let Jx : ∀ ξ : Ω, A.Jump ι₀ (t ξ) := fun ξ => J (t ξ)
  obtain ⟨lam, hlam, hlamE⟩ := A.eligible_unbounded (⨆ ξ : Ω, (Jx ξ).γ)
  have hγlam : ∀ ξ, (Jx ξ).γ ≤ lam := fun ξ =>
    le_trans (le_ciSup (f := fun ξ : Ω => (Jx ξ).γ) bddAbove_of_small ξ) hlam
  have hθκ : ∀ ξ, θb ≤ (Jx ξ).κ := fun ξ => (hθt ξ).trans (Jx ξ).le₁
  have hθγ : ∀ ξ, θb ≤ (Jx ξ).γ := fun ξ => (hθκ ξ).trans (Jx ξ).le₂
  have hθlam : θb ≤ lam := (hθγ (Classical.arbitrary Ω)).trans (hγlam _)
  have hσθ : σ₀ ≤ θb := le_sup_left.trans le_sup_left
  have hrevθ : A.revBound σ₀ ≤ θb := le_sup_right.trans le_sup_left
  have hbθ : b ≤ θb := le_sup_right
  choose Zx ux hux using fun ξ => A.exists_up (Jx ξ).hγ hlamE (hγlam ξ) (Jx ξ).X
  choose Zy uy huy using fun ξ => A.exists_up (Jx ξ).hγ hlamE (hγlam ξ) (Jx ξ).Y
  let xh : ∀ ξ, ι₀ → Occurrence K S (A.asSystem hlamE (Zx ξ)) :=
    fun ξ a => (ux ξ).occImage ((Jx ξ).xs a)
  let yh : ∀ ξ, ι₀ → Occurrence K S (A.asSystem hlamE (Zy ξ)) :=
    fun ξ a => (uy ξ).occImage ((Jx ξ).ys a)
  have width : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ A.eligible} {X : A.Object μ hμ}
      (zs : ι₀ → Occurrence K S (A.asSystem hμ X)), #(Set.range zs) ≤ σ₀ :=
    fun zs => Cardinal.mk_range_le
  let r₁ : Ω → Ω → Prop := fun ξ ξ' => A.Cmp hlamE (Zx ξ) (Zx ξ') (xh ξ) (xh ξ')
  let r₂ : Ω → Ω → Prop := fun ξ ξ' => A.Cmp hlamE (Zy ξ) (Zy ξ') (yh ξ) (yh ξ')
  have hrevlam : A.revBound σ₀ ≤ lam := hrevθ.trans hθlam
  have e₁ : Equivalence r₁ :=
    ⟨fun ξ => Cmp.refl _, fun h => Cmp.symm hrevlam (width _) h,
      fun h h' => Cmp.trans hrevlam le_rfl (width _) h h'⟩
  have e₂ : Equivalence r₂ :=
    ⟨fun ξ => Cmp.refl _, fun h => Cmp.symm hrevlam (width _) h,
      fun h h' => Cmp.trans hrevlam le_rfl (width _) h h'⟩
  let s₁ : Setoid Ω := ⟨r₁, e₁⟩
  let s₂ : Setoid Ω := ⟨r₂, e₂⟩
  have hQ₁ : #(Quotient s₁) ≤ B := by
    refine hB hlamE (hbθ.trans hθlam) (fun q : Quotient s₁ => Zx q.out)
      (fun q => xh q.out) ?_
    rintro q q' hne ⟨f, hf, hfz⟩
    apply hne
    have hc : r₁ q.out q'.out := by
      have h0 : A.Cmp hlamE (Zx q.out) (Zx q'.out) (xh q.out)
          (fun a => f.occImage (xh q.out a)) := Cmp.of_arrow f hf (xh q.out)
      have he : (fun a => f.occImage (xh q.out a)) = xh q'.out := funext fun a => (hfz a).symm
      rw [he] at h0
      exact h0
    rw [← Quotient.out_eq q, ← Quotient.out_eq q']
    exact Quotient.sound hc
  have hQ₂ : #(Quotient s₂) ≤ B := by
    refine hB hlamE (hbθ.trans hθlam) (fun q : Quotient s₂ => Zy q.out)
      (fun q => yh q.out) ?_
    rintro q q' hne ⟨f, hf, hfz⟩
    apply hne
    have hc : r₂ q.out q'.out := by
      have h0 : A.Cmp hlamE (Zy q.out) (Zy q'.out) (yh q.out)
          (fun a => f.occImage (yh q.out a)) := Cmp.of_arrow f hf (yh q.out)
      have he : (fun a => f.occImage (yh q.out a)) = yh q'.out := funext fun a => (hfz a).symm
      rw [he] at h0
      exact h0
    rw [← Quotient.out_eq q, ← Quotient.out_eq q']
    exact Quotient.sound hc
  have hnotinj : ¬ Function.Injective
      (fun ξ : Ω => ((Quotient.mk s₁ ξ, Quotient.mk s₂ ξ) : Quotient s₁ × Quotient s₂)) := by
    intro hinj
    have h1 : #Ω ≤ #(Quotient s₁ × Quotient s₂) := Cardinal.mk_le_of_injective hinj
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hΩ] at h1
    have h2 : #(Quotient s₁) * #(Quotient s₂) ≤ B' :=
      (mul_le_mul' (hQ₁.trans le_sup_left) (hQ₂.trans le_sup_left)).trans
        (Cardinal.mul_eq_self le_sup_right).le
    exact absurd (h1.trans h2) (not_le.mpr (Order.lt_succ B'))
  have key : ∀ ξ ξ' : Ω, ξ < ξ' → r₁ ξ ξ' → r₂ ξ ξ' → False := by
    intro ξ ξ' hlt h₁ h₂
    have hγκ : (Jx ξ).γ ≤ (Jx ξ').κ := (hchain ξ ξ' hlt).trans (Jx ξ').le₁
    have hrevκ' : A.revBound σ₀ ≤ (Jx ξ').κ := hrevθ.trans (hθκ ξ')
    have hσκ' : σ₀ ≤ (Jx ξ').κ := hσθ.trans (hθκ ξ')
    have hκ'lam : (Jx ξ').κ ≤ lam := (Jx ξ').le₂.trans (hγlam ξ')
    have c2a : A.Cmp (Jx ξ').hκ (Zx ξ') (Jx ξ').X (xh ξ') (Jx ξ').xs :=
      (Cmp.of_arrow' (ux ξ') (hux ξ') (Jx ξ').xs).down (Jx ξ').le₂ ((width _).trans hσκ')
    have c2b : A.Cmp (Jx ξ').hκ (Jx ξ').Y (Zy ξ') (Jx ξ').ys (yh ξ') :=
      (Cmp.of_arrow (uy ξ') (huy ξ') (Jx ξ').ys).down (Jx ξ').le₂ ((width _).trans hσκ')
    have c2 : A.Cmp (Jx ξ').hκ (Zx ξ') (Zy ξ') (xh ξ') (yh ξ') :=
      Cmp.trans hrevκ' (Jx ξ').le₂ (width _)
        (Cmp.trans hrevκ' (Jx ξ').le₂ (width _) c2a (Jx ξ').low) c2b
    have c3a : A.Cmp (Jx ξ').hκ (Zx ξ) (Zx ξ') (xh ξ) (xh ξ') :=
      Cmp.down hκ'lam ((width _).trans hσκ') h₁
    have c3b : A.Cmp (Jx ξ').hκ (Zy ξ') (Zy ξ) (yh ξ') (yh ξ) :=
      Cmp.down hκ'lam ((width _).trans hσκ') (e₂.symm h₂)
    have c3 : A.Cmp (Jx ξ').hκ (Zx ξ) (Zy ξ) (xh ξ) (yh ξ) :=
      Cmp.trans hrevκ' hκ'lam (width _) (Cmp.trans hrevκ' hκ'lam (width _) c3a c2) c3b
    have c4 : A.Cmp (Jx ξ).hγ (Zx ξ) (Zy ξ) (xh ξ) (yh ξ) :=
      Cmp.down hγκ ((width _).trans (hσθ.trans (hθγ ξ))) c3
    have hrevγ : A.revBound σ₀ ≤ (Jx ξ).γ := hrevθ.trans (hθγ ξ)
    have c5 : A.Cmp (Jx ξ).hγ (Jx ξ).X (Jx ξ).Y (Jx ξ).xs (Jx ξ).ys :=
      Cmp.trans hrevγ (hγlam ξ) (width _)
        (Cmp.trans hrevγ (hγlam ξ) (width _) (Cmp.of_arrow (ux ξ) (hux ξ) (Jx ξ).xs) c4)
        (Cmp.of_arrow' (uy ξ) (huy ξ) (Jx ξ).ys)
    exact (Jx ξ).high c5
  simp only [Function.Injective, not_forall] at hnotinj
  obtain ⟨ξ, ξ', heq, hne⟩ := hnotinj
  have hr₁ : r₁ ξ ξ' := Quotient.exact (congrArg Prod.fst heq)
  have hr₂ : r₂ ξ ξ' := Quotient.exact (congrArg Prod.snd heq)
  rcases lt_or_gt_of_ne hne with h | h
  · exact key ξ ξ' h hr₁ hr₂
  · exact key ξ' ξ h (e₁.symm hr₁) (e₂.symm hr₂)

/-- Stabilization for lists indexed by a fixed type, in objects of the upper level. -/
theorem exists_stab_core (ι₀ : Type u) :
    ∃ θ : Cardinal.{u}, ∀ {κ γ : Cardinal.{u}} (hκ : κ ∈ A.eligible) (hγ : γ ∈ A.eligible),
      θ ≤ κ → κ ≤ γ → ∀ (X Y : A.Object γ hγ)
        (xs : ι₀ → Occurrence K S (A.asSystem hγ X))
        (ys : ι₀ → Occurrence K S (A.asSystem hγ Y)),
        A.Cmp hκ X Y xs ys → A.Cmp hγ X Y xs ys := by
  by_contra hno
  have hJ : ∀ θ : Cardinal.{u}, Nonempty (A.Jump ι₀ θ) := by
    intro θ
    by_contra hθ
    apply hno
    refine ⟨θ, fun {κ γ} hκ hγ h₁ h₂ X Y xs ys hlow => ?_⟩
    by_contra hhigh
    exact hθ ⟨⟨κ, γ, hκ, hγ, h₁, h₂, X, Y, xs, ys, hlow, hhigh⟩⟩
  exact Jump.false A ι₀ (fun θ => Classical.choice (hJ θ))

/-- Stabilization for lists indexed by a fixed type, in objects of any levels above the upper
level: the two lists are first put into subobjects of the upper level. -/
theorem exists_stab_index (ι₀ : Type u) :
    ∃ θ : Cardinal.{u}, ∀ {κ γ : Cardinal.{u}} (hκ : κ ∈ A.eligible) (hγ : γ ∈ A.eligible),
      θ ≤ κ → κ ≤ γ → ∀ {μ ν : Cardinal.{u}} {hμ : μ ∈ A.eligible} {hν : ν ∈ A.eligible}
        (X : A.Object μ hμ) (Y : A.Object ν hν)
        (xs : ι₀ → Occurrence K S (A.asSystem hμ X))
        (ys : ι₀ → Occurrence K S (A.asSystem hν Y)), γ ≤ μ → γ ≤ ν →
        A.Cmp hκ X Y xs ys → A.Cmp hγ X Y xs ys := by
  obtain ⟨θ₀, h₀⟩ := A.exists_stab_core ι₀
  refine ⟨θ₀ ⊔ #ι₀ ⊔ A.revBound #ι₀,
    fun {κ γ} hκ hγ hθ hκγ {μ ν hμ hν} X Y xs ys hγμ hγν hc => ?_⟩
  have hθ₀ : θ₀ ≤ κ := (le_sup_left.trans le_sup_left).trans hθ
  have hσ : #ι₀ ≤ κ := (le_sup_right.trans le_sup_left).trans hθ
  have hrev : A.revBound #ι₀ ≤ κ := le_sup_right.trans hθ
  have width : ∀ {μ : Cardinal.{u}} {hμ : μ ∈ A.eligible} {X : A.Object μ hμ}
      (zs : ι₀ → Occurrence K S (A.asSystem hμ X)), #(Set.range zs) ≤ #ι₀ :=
    fun zs => Cardinal.mk_range_le
  obtain ⟨X₁, d, hd, hcovx⟩ := A.down hμ hγ X ι₀ xs hγμ (hσ.trans hκγ)
  obtain ⟨Y₁, e, he, hcovy⟩ := A.down hν hγ Y ι₀ ys hγν (hσ.trans hκγ)
  choose x₁ hx₁ using hcovx
  choose y₁ hy₁ using hcovy
  obtain rfl : xs = fun a => d.occImage (x₁ a) := funext hx₁
  obtain rfl : ys = fun a => e.occImage (y₁ a) := funext hy₁
  have c1 : A.Cmp hκ X₁ X x₁ (fun a => d.occImage (x₁ a)) :=
    (Cmp.of_arrow d hd x₁).down hκγ ((width _).trans hσ)
  have c2 : A.Cmp hκ Y Y₁ (fun a => e.occImage (y₁ a)) y₁ :=
    (Cmp.of_arrow' e he y₁).down hκγ ((width _).trans hσ)
  have c3 : A.Cmp hκ X₁ Y₁ x₁ y₁ :=
    Cmp.trans hrev (hκγ.trans hγν) (width _)
      (Cmp.trans hrev (hκγ.trans hγμ) (width _) c1 hc) c2
  have c4 : A.Cmp hγ X₁ Y₁ x₁ y₁ := h₀ hκ hγ hθ₀ hκγ X₁ Y₁ x₁ y₁ c3
  have hrevγ : A.revBound #ι₀ ≤ γ := hrev.trans hκγ
  exact Cmp.trans hrevγ le_rfl (width _)
    (Cmp.trans hrevγ le_rfl (width _) (Cmp.of_arrow' d hd x₁) c4) (Cmp.of_arrow e he y₁)

/-- **Stabilization** (`AEC/Section5/text.md:130`: "Thus the comparisons stabilize"). Above a
threshold depending only on `σ`, the comparisons at two input levels `κ ≤ γ` agree on lists
with at most `σ` entries in objects of levels at least `γ`. -/
theorem exists_stab (σ : Cardinal.{u}) :
    ∃ θ : Cardinal.{u}, ∀ {κ γ : Cardinal.{u}} (hκ : κ ∈ A.eligible) (hγ : γ ∈ A.eligible),
      θ ≤ κ → κ ≤ γ → ∀ {μ ν : Cardinal.{u}} {hμ : μ ∈ A.eligible} {hν : ν ∈ A.eligible}
        (X : A.Object μ hμ) (Y : A.Object ν hν) {α : Type u}
        (xs : α → Occurrence K S (A.asSystem hμ X))
        (ys : α → Occurrence K S (A.asSystem hν Y)), γ ≤ μ → γ ≤ ν →
        #(Set.range xs) ≤ σ → A.Cmp hκ X Y xs ys → A.Cmp hγ X Y xs ys := by
  let ι₀ : Type u := Option (Quotient.out σ)
  obtain ⟨θ, hθ⟩ := A.exists_stab_index ι₀
  refine ⟨θ, fun {κ γ} hκ hγ h₁ h₂ {μ ν hμ hν} X Y {α} xs ys hγμ hγν hw hc => ?_⟩
  rcases isEmpty_or_nonempty α with hα | hα
  · exact Cmp.of_isEmpty hγ hγμ hγν xs ys
  · have hle : #(Set.range xs) ≤ #ι₀ := by
      refine hw.trans ?_
      change σ ≤ #(Option (Quotient.out σ))
      rw [Cardinal.mk_option, Cardinal.mk_out]
      exact le_self_add
    obtain ⟨inj⟩ := (Cardinal.le_def _ _).mp hle
    have : Nonempty (Set.range xs) := ⟨⟨xs (Classical.arbitrary α), _, rfl⟩⟩
    have hsurj : Function.Surjective (Function.invFun inj) :=
      Function.invFun_surjective inj.injective
    choose s hs using fun k : ι₀ => (Function.invFun inj k).property
    choose q hq using fun a : α => hsurj ⟨xs a, a, rfl⟩
    have hxq : ∀ a, xs (s (q a)) = xs a := fun a => by rw [hs, hq]
    have hyq : ∀ a, ys (s (q a)) = ys a := fun a => (hc.ker _ _).mp (hxq a)
    have c1 := hθ hκ hγ h₁ h₂ X Y (fun k => xs (s k)) (fun k => ys (s k)) hγμ hγν
      (hc.reindex s)
    have c2 : A.Cmp hγ X Y (fun a => xs (s (q a))) (fun a => ys (s (q a))) := c1.reindex q
    have ex : (fun a => xs (s (q a))) = xs := funext hxq
    have ey : (fun a => ys (s (q a))) = ys := funext hyq
    rw [ex, ey] at c2
    exact c2

/-- The stabilization threshold for lists with at most `σ` entries. -/
noncomputable def stabBound (σ : Cardinal.{u}) : Cardinal.{u} :=
  Classical.choose (A.exists_stab σ)

theorem stab {σ κ γ : Cardinal.{u}} (hκ : κ ∈ A.eligible) (hγ : γ ∈ A.eligible)
    (h₁ : A.stabBound σ ≤ κ) (h₂ : κ ≤ γ) {μ ν : Cardinal.{u}} {hμ : μ ∈ A.eligible}
    {hν : ν ∈ A.eligible} (X : A.Object μ hμ) (Y : A.Object ν hν) {α : Type u}
    (xs : α → Occurrence K S (A.asSystem hμ X)) (ys : α → Occurrence K S (A.asSystem hν Y))
    (hγμ : γ ≤ μ) (hγν : γ ≤ ν) (hw : #(Set.range xs) ≤ σ) (hc : A.Cmp hκ X Y xs ys) :
    A.Cmp hγ X Y xs ys :=
  Classical.choose_spec (A.exists_stab σ) hκ hγ h₁ h₂ X Y xs ys hγμ hγν hw hc

/-- The threshold at `σ`: the list size, the reversal bound and the stabilization bound. -/
noncomputable def theta1 (σ : Cardinal.{u}) : Cardinal.{u} :=
  σ ⊔ A.revBound σ ⊔ A.stabBound σ

/-- **The stabilization bound** (`AEC/Section5/text.md:122`: "take stabilization bounds"),
made monotone: the supremum of the thresholds at all sizes up to `σ`. -/
noncomputable def Theta (σ : Cardinal.{u}) : Cardinal.{u} :=
  ⨆ τ : Set.Iic σ, A.theta1 τ.val

theorem theta1_le_Theta {τ σ : Cardinal.{u}} (h : τ ≤ σ) : A.theta1 τ ≤ A.Theta σ :=
  le_ciSup (f := fun τ : Set.Iic σ => A.theta1 τ.val) bddAbove_of_small ⟨τ, h⟩

theorem Theta_mono : Monotone A.Theta := by
  intro σ σ' h
  have : Nonempty (Set.Iic σ) := ⟨⟨σ, Set.mem_Iic.mpr le_rfl⟩⟩
  exact ciSup_le fun τ => A.theta1_le_Theta (le_trans τ.property h)

theorem le_Theta (σ : Cardinal.{u}) : σ ≤ A.Theta σ :=
  (le_sup_left.trans le_sup_left).trans (A.theta1_le_Theta le_rfl)

theorem revBound_le_Theta {τ σ : Cardinal.{u}} (h : τ ≤ σ) : A.revBound τ ≤ A.Theta σ :=
  (le_sup_right.trans le_sup_left).trans (A.theta1_le_Theta h)

theorem stabBound_le_Theta {τ σ : Cardinal.{u}} (h : τ ≤ σ) : A.stabBound τ ≤ A.Theta σ :=
  le_sup_right.trans (A.theta1_le_Theta h)

end RouteScheme

end
end AEC
