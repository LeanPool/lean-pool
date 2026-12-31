/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part7DiagramsStab
public import LeanPool.AbstractElementaryCategoricity.Section4.Prop43BAF

/-!
- result: Proposition 5.8, first route (used for Proposition 11.7, Stage B8): the stabilized
  comparison and homogeneity at a receiving level
- source: source/openai-tex/build/sections/05-working-schemes.tex:508-534
- excerpt: "At a receiving level µ of countable cofinality, close below µ under these
  thresholds and under choices of a sufficiently large smaller eligible cardinal for each
  arity. Enumerate each of two objects by countably many nested bounded lists. To extend a
  match, choose a smaller eligible cardinal containing all the old and newly requested entries
  and above their stabilization thresholds. Put the data into subobjects at that cardinal and
  implement the equal stabilized diagrams by an arrow in the desired direction. Alternate the
  direction of extension and include the next enumeration list on each side. The union is a
  bijection preserving and reflecting every atomic formula, hence an isomorphism of systems.
  Starting with a given equal-diagram tuple makes it part of that isomorphism."

**Organisation.**
- `RouteScheme.SCmp`: the stabilized comparison, i.e. the comparison at some input level above
  the threshold `Theta` of the list and below both objects; `SCmp.cmp` says that it is then the
  comparison at every such level (stabilization).
- `RouteScheme.Match`: a bounded partial match (a set of pairs of occurrences whose two
  coordinate lists have equal stabilized diagrams).
- `Match.forth`, `Match.back`: "To extend a match ...".
- `exists_matching_chain`: "Alternate the direction of extension and include the next
  enumeration list on each side."
- `exists_iso_of_match`: "The union is a bijection preserving and reflecting every atomic
  formula, hence an isomorphism of systems." That the union is an arrow is the finite character
  of the arrow condition (`RouteScheme.loc`).
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- A type of cardinality at most `μ`, with `cf μ = ℵ₀`, is a countable union of sets of
cardinality below `μ`. -/
theorem RouteScheme.exists_small_exhaustion {α : Type u} {μ : Cardinal.{u}} (hα : #α ≤ μ)
    (hinf : ℵ₀ ≤ μ) (hcof : Ordinal.cof μ.ord = ℵ₀) :
    ∃ A : ℕ → Set α, (∀ n, #(A n) < μ) ∧ ∀ x, ∃ n, x ∈ A n := by
  rcases lt_or_eq_of_le hα with hlt | heq
  · refine ⟨fun _ => Set.univ, fun _ => ?_, fun x => ⟨0, Set.mem_univ x⟩⟩
    rw [Cardinal.mk_univ]
    exact hlt
  · obtain ⟨A, hA, -, hcov⟩ := exists_countable_set_exhaustion (X := α) heq hinf hcof
    exact ⟨A, hA, hcov⟩

namespace RouteScheme

variable {A : RouteScheme K S}

/-- **The stabilized comparison** of two lists: they are compared at an input level above the
threshold of the list and below both objects. -/
def SCmp (A : RouteScheme K S) {α : Type u} {μ ν : Cardinal.{u}} {hμ : μ ∈ A.eligible}
    {hν : ν ∈ A.eligible} (X : A.Object μ hμ) (Y : A.Object ν hν)
    (xs : α → Occurrence K S (A.asSystem hμ X))
    (ys : α → Occurrence K S (A.asSystem hν Y)) : Prop :=
  ∃ (κ : Cardinal.{u}) (hκ : κ ∈ A.eligible), A.Theta #(Set.range xs) ≤ κ ∧ κ ≤ μ ∧ κ ≤ ν ∧
    A.Cmp hκ X Y xs ys

section SCmpLemmas

variable {μ ν ρ : Cardinal.{u}} {hμ : μ ∈ A.eligible} {hν : ν ∈ A.eligible}
  {hρ : ρ ∈ A.eligible} {X : A.Object μ hμ} {Y : A.Object ν hν} {Z : A.Object ρ hρ}
  {α : Type u} {xs : α → Occurrence K S (A.asSystem hμ X)}
  {ys : α → Occurrence K S (A.asSystem hν Y)} {zs : α → Occurrence K S (A.asSystem hρ Z)}

theorem SCmp.mk_range_eq (h : A.SCmp X Y xs ys) : #(Set.range xs) = #(Set.range ys) := by
  obtain ⟨κ, hκ, -, -, -, hc⟩ := h
  exact hc.mk_range_eq

theorem SCmp.symm (h : A.SCmp X Y xs ys) : A.SCmp Y X ys xs := by
  obtain ⟨κ, hκ, hθ, h₁, h₂, hc⟩ := h
  refine ⟨κ, hκ, ?_, h₂, h₁, Cmp.symm ((A.revBound_le_Theta le_rfl).trans hθ) le_rfl hc⟩
  rw [← hc.mk_range_eq]
  exact hθ

theorem SCmp.trans (h₁ : A.SCmp X Y xs ys) (h₂ : A.SCmp Y Z ys zs) : A.SCmp X Z xs zs := by
  obtain ⟨κ₁, hκ₁, hθ₁, a₁, b₁, c₁⟩ := h₁
  obtain ⟨κ₂, hκ₂, hθ₂, a₂, b₂, c₂⟩ := h₂
  have hw : #(Set.range xs) = #(Set.range ys) := c₁.mk_range_eq
  rw [← hw] at hθ₂
  rcases le_total κ₁ κ₂ with h | h
  · have c₂' : A.Cmp hκ₁ Y Z ys zs := c₂.down h (hw.ge.trans ((A.le_Theta _).trans hθ₁))
    exact ⟨κ₁, hκ₁, hθ₁, a₁, h.trans b₂,
      Cmp.trans ((A.revBound_le_Theta le_rfl).trans hθ₁) b₁ hw.ge c₁ c₂'⟩
  · have c₁' : A.Cmp hκ₂ X Y xs ys := c₁.down h ((A.le_Theta _).trans hθ₂)
    exact ⟨κ₂, hκ₂, hθ₂, h.trans a₁, b₂,
      Cmp.trans ((A.revBound_le_Theta le_rfl).trans hθ₂) a₂ hw.ge c₁' c₂⟩

/-- **Stabilization**: equal stabilized diagrams are compared at every input level above the
threshold of the list and below both objects. -/
theorem SCmp.cmp (h : A.SCmp X Y xs ys) {γ : Cardinal.{u}} (hγ : γ ∈ A.eligible)
    (hθ : A.Theta #(Set.range xs) ≤ γ) (hγμ : γ ≤ μ) (hγν : γ ≤ ν) : A.Cmp hγ X Y xs ys := by
  obtain ⟨κ, hκ, hθκ, -, -, hc⟩ := h
  rcases le_total γ κ with hle | hle
  · exact hc.down hle ((A.le_Theta _).trans hθ)
  · exact A.stab hκ hγ ((A.stabBound_le_Theta le_rfl).trans hθκ) hle X Y xs ys hγμ hγν le_rfl hc

/-- Arrows preserve the stabilized diagram of a list below the threshold of its source. -/
theorem SCmp.of_arrow (f : SystemArrow K S (A.asSystem hμ X) (A.asSystem hν Y))
    (hf : A.permitted X Y f) (xs : α → Occurrence K S (A.asSystem hμ X))
    (hθ : A.Theta #(Set.range xs) ≤ μ) : A.SCmp X Y xs (fun a => f.occImage (xs a)) :=
  ⟨μ, hμ, hθ, le_rfl, A.level_le f, Cmp.of_arrow f hf xs⟩

theorem SCmp.reindex (h : A.SCmp X Y xs ys) {β : Type u} (r : β → α) :
    A.SCmp X Y (fun b => xs (r b)) (fun b => ys (r b)) := by
  obtain ⟨κ, hκ, hθ, h₁, h₂, hc⟩ := h
  refine ⟨κ, hκ, (A.Theta_mono ?_).trans hθ, h₁, h₂, hc.reindex r⟩
  refine Cardinal.mk_le_mk_of_subset ?_
  rintro _ ⟨b, rfl⟩
  exact ⟨r b, rfl⟩

end SCmpLemmas

/-! ### Bounded partial matches at a receiving level -/

section Matching

variable {μ : Cardinal.{u}} {hμ : μ ∈ A.eligible}

/-- A bounded partial match between two objects of a level: fewer than `μ` pairs of
occurrences whose coordinate lists have equal stabilized diagrams. -/
def Match (A : RouteScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ A.eligible} (X Y : A.Object μ hμ)
    (M : Set (Occurrence K S (A.asSystem hμ X) × Occurrence K S (A.asSystem hμ Y))) : Prop :=
  #M < μ ∧ A.SCmp X Y (fun p : M => p.val.1) (fun p : M => p.val.2)

/-- The opposite match. -/
theorem Match.swap {X Y : A.Object μ hμ}
    {M : Set (Occurrence K S (A.asSystem hμ X) × Occurrence K S (A.asSystem hμ Y))}
    (hM : A.Match X Y M) : A.Match Y X (Prod.swap ⁻¹' M) := by
  let r : ↥(Prod.swap ⁻¹' M) → ↥M := fun p => ⟨p.val.swap, p.property⟩
  have hr : Function.Injective r := by
    intro p q h
    apply Subtype.ext
    have h' : p.val.swap = q.val.swap := congrArg Subtype.val h
    exact Prod.swap_injective h'
  exact ⟨(Cardinal.mk_le_of_injective hr).trans_lt hM.1, hM.2.symm.reindex r⟩

/-- **Extending a match** (`AEC/Section5/text.md:134`: "To extend a match, choose a smaller
eligible cardinal containing all the old and newly requested entries and above their
stabilization thresholds. Put the data into subobjects at that cardinal and implement the
equal stabilized diagrams by an arrow in the desired direction."). -/
theorem Match.forth
    (hmid : ∀ σ < μ, ∃ κ, ∃ _ : κ ∈ A.eligible, A.Theta σ ≤ κ ∧ κ < μ)
    {X Y : A.Object μ hμ}
    {M : Set (Occurrence K S (A.asSystem hμ X) × Occurrence K S (A.asSystem hμ Y))}
    (hM : A.Match X Y M) (B : Set (Occurrence K S (A.asSystem hμ X))) (hB : #B < μ) :
    ∃ M' : Set (Occurrence K S (A.asSystem hμ X) × Occurrence K S (A.asSystem hμ Y)),
      M ⊆ M' ∧ A.Match X Y M' ∧ ∀ o ∈ B, ∃ p ∈ M', p.1 = o := by
  have hinf : ℵ₀ ≤ μ := A.eligible_infinite μ hμ
  let σ : Cardinal.{u} := #M + #B
  have hσ : σ < μ := Cardinal.add_lt_of_lt hinf hM.1 hB
  obtain ⟨κ, hκ, hθκ, hκμ⟩ := hmid σ hσ
  have hσκ : σ ≤ κ := (A.le_Theta σ).trans hθκ
  have hrev : A.revBound σ ≤ κ := (A.revBound_le_Theta le_rfl).trans hθκ
  have hwM : #(Set.range (fun p : M => p.val.1)) ≤ σ :=
    Cardinal.mk_range_le.trans (self_le_add_right _ _)
  obtain ⟨X', Y', i, j, h, xs', hi, hj, hh, hx, hy⟩ :=
    hM.2.cmp hκ ((A.Theta_mono hwM).trans hθκ) hκμ.le hκμ.le
  obtain ⟨X'', i'', g, -, hi'', hg, -, hgi, -, hcov⟩ :=
    A.common_section hμ hκ X X' X' i i hi hi B (fun o => o.val) hκμ.le
      ((self_le_add_left _ _).trans hσκ)
  choose c hc using hcov
  have hw' : #(Set.range xs') ≤ σ := Cardinal.mk_range_le.trans (self_le_add_right _ _)
  obtain ⟨r, hr, hrg⟩ := A.reverse hrev g hg xs' hw'
  let H : SystemArrow K S (A.asSystem hκ X'') (A.asSystem hκ Y') := SystemArrow.comp r h
  let fx : M ⊕ B → Occurrence K S (A.asSystem hμ X) :=
    Sum.elim (fun p => p.val.1) (fun o => o.val)
  let zs : M ⊕ B → Occurrence K S (A.asSystem hκ X'') :=
    Sum.elim (fun p => g.occImage (xs' p)) c
  let fy : M ⊕ B → Occurrence K S (A.asSystem hμ Y) := fun k => j.occImage (H.occImage (zs k))
  have hfx : ∀ k, fx k = i''.occImage (zs k) := by
    rintro (p | o)
    · change p.val.1 = i''.occImage (g.occImage (xs' p))
      exact (hx p).trans
        (congrArg (fun q : SystemArrow K S _ _ => q.occImage (xs' p)) hgi).symm
    · exact hc o
  have hfyM : ∀ p : M, fy (Sum.inl p) = p.val.2 := by
    intro p
    change j.occImage (h.occImage (r.occImage (g.occImage (xs' p)))) = p.val.2
    rw [hrg p]
    exact (hy p).symm
  have cNew : A.Cmp hκ X Y fx fy :=
    ⟨X'', Y', i'', j, H, zs, hi'', hj, A.comp r h hr hh, hfx, fun _ => rfl⟩
  let M' : Set (Occurrence K S (A.asSystem hμ X) × Occurrence K S (A.asSystem hμ Y)) :=
    Set.range (fun k => (fx k, fy k))
  have hM'card : #M' ≤ σ := by
    refine Cardinal.mk_range_le.trans ?_
    change #(M ⊕ B) ≤ #M + #B
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  refine ⟨M', ?_, ⟨hM'card.trans_lt hσ, ?_⟩, ?_⟩
  · intro p hp
    exact ⟨Sum.inl ⟨p, hp⟩, Prod.ext rfl (hfyM ⟨p, hp⟩)⟩
  · choose sec hsec using fun p : M' => p.property
    have c' : A.Cmp hκ X Y (fun p : M' => fx (sec p)) (fun p : M' => fy (sec p)) :=
      cNew.reindex sec
    have e1 : (fun p : M' => fx (sec p)) = fun p : M' => p.val.1 :=
      funext fun p => congrArg Prod.fst (hsec p)
    have e2 : (fun p : M' => fy (sec p)) = fun p : M' => p.val.2 :=
      funext fun p => congrArg Prod.snd (hsec p)
    rw [e1, e2] at c'
    exact ⟨κ, hκ, (A.Theta_mono (Cardinal.mk_range_le.trans hM'card)).trans hθκ, hκμ.le,
      hκμ.le, c'⟩
  · intro o ho
    exact ⟨(fx (Sum.inr ⟨o, ho⟩), fy (Sum.inr ⟨o, ho⟩)), ⟨Sum.inr ⟨o, ho⟩, rfl⟩, rfl⟩

/-- Extending a match in the other direction. -/
theorem Match.back
    (hmid : ∀ σ < μ, ∃ κ, ∃ _ : κ ∈ A.eligible, A.Theta σ ≤ κ ∧ κ < μ)
    {X Y : A.Object μ hμ}
    {M : Set (Occurrence K S (A.asSystem hμ X) × Occurrence K S (A.asSystem hμ Y))}
    (hM : A.Match X Y M) (B : Set (Occurrence K S (A.asSystem hμ Y))) (hB : #B < μ) :
    ∃ M' : Set (Occurrence K S (A.asSystem hμ X) × Occurrence K S (A.asSystem hμ Y)),
      M ⊆ M' ∧ A.Match X Y M' ∧ ∀ o ∈ B, ∃ p ∈ M', p.2 = o := by
  obtain ⟨N, hN, hNm, hcov⟩ := hM.swap.forth hmid B hB
  refine ⟨Prod.swap ⁻¹' N, fun p hp => ?_, hNm.swap, fun o ho => ?_⟩
  · exact hN (show p.swap ∈ Prod.swap ⁻¹' M from by simpa using hp)
  · obtain ⟨p, hp, e⟩ := hcov o ho
    exact ⟨p.swap, by simpa using hp, e⟩

/-- **The alternating chain of matches** (`AEC/Section5/text.md:134`: "Alternate the direction
of extension and include the next enumeration list on each side."). -/
theorem exists_matching_chain (hcof : Ordinal.cof μ.ord = ℵ₀)
    (hmid : ∀ σ < μ, ∃ κ, ∃ _ : κ ∈ A.eligible, A.Theta σ ≤ κ ∧ κ < μ)
    {X Y : A.Object μ hμ}
    {M₀ : Set (Occurrence K S (A.asSystem hμ X) × Occurrence K S (A.asSystem hμ Y))}
    (hM₀ : A.Match X Y M₀) :
    ∃ Ms : ℕ → Set (Occurrence K S (A.asSystem hμ X) × Occurrence K S (A.asSystem hμ Y)),
      Ms 0 = M₀ ∧ (∀ n, Ms n ⊆ Ms (n + 1)) ∧ (∀ n, A.Match X Y (Ms n)) ∧
      (∀ o : Occurrence K S (A.asSystem hμ X), ∃ n, ∃ p ∈ Ms n, p.1 = o) ∧
      ∀ o : Occurrence K S (A.asSystem hμ Y), ∃ n, ∃ p ∈ Ms n, p.2 = o := by
  have hinf : ℵ₀ ≤ μ := A.eligible_infinite μ hμ
  obtain ⟨AX, hAX, hcovX⟩ := exists_small_exhaustion (A.mk_occurrence_le hμ X) hinf hcof
  obtain ⟨AY, hAY, hcovY⟩ := exists_small_exhaustion (A.mk_occurrence_le hμ Y) hinf hcof
  have hstep : ∀ (n : ℕ) (M : {M // A.Match X Y M}), ∃ M' : {M // A.Match X Y M},
      M.val ⊆ M'.val ∧ (∀ o ∈ AX n, ∃ p ∈ M'.val, p.1 = o) ∧ ∀ o ∈ AY n, ∃ p ∈ M'.val, p.2 = o := by
    rintro n ⟨M, hM⟩
    obtain ⟨M₁, h₁, hM₁, hc₁⟩ := hM.forth hmid (AX n) (hAX n)
    obtain ⟨M₂, h₂, hM₂, hc₂⟩ := hM₁.back hmid (AY n) (hAY n)
    refine ⟨⟨M₂, hM₂⟩, h₁.trans h₂, fun o ho => ?_, hc₂⟩
    obtain ⟨p, hp, e⟩ := hc₁ o ho
    exact ⟨p, h₂ hp, e⟩
  choose step hstep using hstep
  let seq : ℕ → {M // A.Match X Y M} := fun n => Nat.rec ⟨M₀, hM₀⟩ (fun n prev => step n prev) n
  refine ⟨fun n => (seq n).val, rfl, fun n => (hstep n (seq n)).1, fun n => (seq n).property,
    fun o => ?_, fun o => ?_⟩
  · obtain ⟨n, hn⟩ := hcovX o
    exact ⟨n + 1, (hstep n (seq n)).2.1 o hn⟩
  · obtain ⟨n, hn⟩ := hcovY o
    exact ⟨n + 1, (hstep n (seq n)).2.2 o hn⟩

/-- **Homogeneity at a receiving level** (`AEC/Section5/text.md:134`: "The union is a bijection
preserving and reflecting every atomic formula, hence an isomorphism of systems. Starting with
a given equal-diagram tuple makes it part of that isomorphism."). A bounded partial match
between two objects of a receiving level extends to an arrow that is bijective at every
vertex. -/
theorem exists_iso_of_match (hcof : Ordinal.cof μ.ord = ℵ₀)
    (hmid : ∀ σ < μ, ∃ κ, ∃ _ : κ ∈ A.eligible, A.Theta σ ≤ κ ∧ κ < μ)
    {X Y : A.Object μ hμ}
    {M₀ : Set (Occurrence K S (A.asSystem hμ X) × Occurrence K S (A.asSystem hμ Y))}
    (hM₀ : A.Match X Y M₀) :
    ∃ F : SystemArrow K S (A.asSystem hμ X) (A.asSystem hμ Y), A.permitted X Y F ∧
      (∀ v, Function.Bijective (F.onVertex v)) ∧ ∀ p ∈ M₀, F.occImage p.1 = p.2 := by
  classical
  obtain ⟨Ms, hMs0, hMsucc, hMs, hcovX, hcovY⟩ := exists_matching_chain hcof hmid hM₀
  have hmono : ∀ m n, m ≤ n → Ms m ⊆ Ms n := fun m n h =>
    monotone_nat_of_le_succ (f := Ms) hMsucc h
  -- the atomic content of a match
  have hker : ∀ n p q, p ∈ Ms n → q ∈ Ms n → (p.1 = q.1 ↔ p.2 = q.2) := by
    intro n p q hp hq
    obtain ⟨κ, hκ, -, -, -, hc⟩ := (hMs n).2
    exact hc.ker ⟨p, hp⟩ ⟨q, hq⟩
  have hvert : ∀ n p, p ∈ Ms n → p.1.1 = p.2.1 := by
    intro n p hp
    obtain ⟨κ, hκ, -, -, -, hc⟩ := (hMs n).2
    exact hc.vertex_eq ⟨p, hp⟩
  -- every stage is implemented by arrows through small sections
  have hloc : ∀ n, ∃ (κ : Cardinal.{u}) (hκ : κ ∈ A.eligible) (X' Y' : A.Object κ hκ)
      (i : SystemArrow K S (A.asSystem hκ X') (A.asSystem hμ X))
      (j : SystemArrow K S (A.asSystem hκ Y') (A.asSystem hμ Y))
      (h : SystemArrow K S (A.asSystem hκ X') (A.asSystem hκ Y')),
      A.permitted X' X i ∧ A.permitted Y' Y j ∧ A.permitted X' Y' h ∧
      ∀ p ∈ Ms n, ∃ o' : Occurrence K S (A.asSystem hκ X'),
        i.occImage o' = p.1 ∧ j.occImage (h.occImage o') = p.2 := by
    intro n
    obtain ⟨κ, hκ, -, -, -, X', Y', i, j, h, xs', hi, hj, hh, hx, hy⟩ := (hMs n).2
    exact ⟨κ, hκ, X', Y', i, j, h, hi, hj, hh, fun p hp =>
      ⟨xs' ⟨p, hp⟩, (hx ⟨p, hp⟩).symm, (hy ⟨p, hp⟩).symm⟩⟩
  -- the union is the graph of a vertexwise map
  have hex : ∀ v (x : ((A.asSystem hμ X).obj v).carrier),
      ∃ y : ((A.asSystem hμ Y).obj v).carrier, ∃ n,
        ((⟨v, x⟩ : Occurrence K S (A.asSystem hμ X)),
          (⟨v, y⟩ : Occurrence K S (A.asSystem hμ Y))) ∈ Ms n := by
    intro v x
    obtain ⟨n, ⟨o₁, ⟨w, y⟩⟩, hp, rfl⟩ := hcovX ⟨v, x⟩
    obtain rfl : v = w := hvert n _ hp
    exact ⟨y, n, hp⟩
  choose Fv hFv using hex
  have huniq : ∀ v (x : ((A.asSystem hμ X).obj v).carrier)
      (y : ((A.asSystem hμ Y).obj v).carrier) n,
      ((⟨v, x⟩ : Occurrence K S (A.asSystem hμ X)),
        (⟨v, y⟩ : Occurrence K S (A.asSystem hμ Y))) ∈ Ms n → y = Fv v x := by
    intro v x y n hp
    obtain ⟨m, hq⟩ := hFv v x
    have h := (hker (max n m) _ _ (hmono n _ (le_max_left n m) hp)
      (hmono m _ (le_max_right n m) hq)).mp rfl
    exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have hinjv : ∀ v (x x' : ((A.asSystem hμ X).obj v).carrier), Fv v x = Fv v x' → x = x' := by
    intro v x x' e
    obtain ⟨n, hp⟩ := hFv v x
    obtain ⟨m, hq⟩ := hFv v x'
    have h := (hker (max n m) _ _ (hmono n _ (le_max_left n m) hp)
      (hmono m _ (le_max_right n m) hq)).mpr (by rw [e])
    exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
  -- finitely many points lie in one stage, with a vertexwise implementation
  have hfin : ∀ s : Finset (Occurrence K S (A.asSystem hμ X)),
      ∃ (κ : Cardinal.{u}) (hκ : κ ∈ A.eligible) (X' Y' : A.Object κ hκ)
        (i : SystemArrow K S (A.asSystem hκ X') (A.asSystem hμ X))
        (j : SystemArrow K S (A.asSystem hκ Y') (A.asSystem hμ Y))
        (h : SystemArrow K S (A.asSystem hκ X') (A.asSystem hκ Y')),
        A.permitted X' X i ∧ A.permitted Y' Y j ∧ A.permitted X' Y' h ∧
        ∀ v (x : ((A.asSystem hμ X).obj v).carrier),
          (⟨v, x⟩ : Occurrence K S (A.asSystem hμ X)) ∈ s →
          ∃ x' : ((A.asSystem hκ X').obj v).carrier,
            i.onVertex v x' = x ∧ j.onVertex v (h.onVertex v x') = Fv v x := by
    intro s
    choose N hN using fun o : Occurrence K S (A.asSystem hμ X) => hFv o.1 o.2
    obtain ⟨κ, hκ, X', Y', i, j, h, hi, hj, hh, himp⟩ := hloc (s.sup N)
    refine ⟨κ, hκ, X', Y', i, j, h, hi, hj, hh, fun v x hx => ?_⟩
    have hmem := hmono _ _ (Finset.le_sup hx) (hN ⟨v, x⟩)
    obtain ⟨⟨w, x'⟩, e₁, e₂⟩ := himp _ hmem
    obtain ⟨rfl, e₁⟩ := Sigma.mk.inj_iff.mp e₁
    exact ⟨x', eq_of_heq e₁, eq_of_heq (Sigma.mk.inj_iff.mp e₂).2⟩
  -- the vertex maps are embeddings of structures
  let emb : ∀ v, Language.Embedding K.τ ((A.asSystem hμ X).obj v).carrier
      ((A.asSystem hμ Y).obj v).carrier := fun v =>
    { toFun := Fv v
      inj' := hinjv v
      map_fun' := by
        intro k f xs
        obtain ⟨κ, hκ, X', Y', i, j, h, -, -, -, himp⟩ := hfin
          (insert (⟨v, Language.Structure.funMap f xs⟩ : Occurrence K S (A.asSystem hμ X))
            (Finset.univ.image (fun l : Fin k =>
              (⟨v, xs l⟩ : Occurrence K S (A.asSystem hμ X)))))
        choose x' hx₁ hx₂ using fun l : Fin k => himp v (xs l)
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ l)))
        obtain ⟨c', hc₁, hc₂⟩ := himp v (Language.Structure.funMap f xs)
          (Finset.mem_insert_self _ _)
        have hc : c' = Language.Structure.funMap f x' := by
          apply (i.onVertex v).injective
          rw [hc₁, (i.onVertex v).map_fun]
          exact congrArg (Language.Structure.funMap f) (funext fun l => (hx₁ l).symm)
        change Fv v (Language.Structure.funMap f xs) =
          Language.Structure.funMap f (fun l => Fv v (xs l))
        rw [← hc₂, hc, (h.onVertex v).map_fun, (j.onVertex v).map_fun]
        exact congrArg (Language.Structure.funMap f) (funext fun l => hx₂ l)
      map_rel' := by
        intro k r xs
        obtain ⟨κ, hκ, X', Y', i, j, h, -, -, -, himp⟩ := hfin
          (Finset.univ.image (fun l : Fin k =>
            (⟨v, xs l⟩ : Occurrence K S (A.asSystem hμ X))))
        choose x' hx₁ hx₂ using fun l : Fin k => himp v (xs l)
          (Finset.mem_image_of_mem _ (Finset.mem_univ l))
        have e₁ : xs = fun l => i.onVertex v (x' l) := funext fun l => (hx₁ l).symm
        have e₂ : (fun l => Fv v (xs l)) = fun l => j.onVertex v (h.onVertex v (x' l)) :=
          funext fun l => (hx₂ l).symm
        change Language.Structure.RelMap r (fun l => Fv v (xs l)) ↔
          Language.Structure.RelMap r xs
        rw [e₂, e₁]
        exact ((j.onVertex v).map_rel r _).trans
          (((h.onVertex v).map_rel r x').trans ((i.onVertex v).map_rel r x').symm) }
  have hsurj : ∀ v, Function.Surjective (emb v) := by
    intro v y
    obtain ⟨n, ⟨⟨w, x⟩, o₂⟩, hp, rfl⟩ := hcovY ⟨v, y⟩
    obtain rfl : w = v := hvert n _ hp
    exact ⟨x, (huniq w x y n hp).symm⟩
  let F : SystemArrow K S (A.asSystem hμ X) (A.asSystem hμ Y) :=
    { onVertex := emb
      onVertex_strong := fun v => by
        have hs := strong_of_equiv K (embeddingEquivOfSurjective (emb v) (hsurj v))
          ((A.asSystem hμ X).inK v)
        have he : (embeddingEquivOfSurjective (emb v) (hsurj v)).toEmbedding = emb v := by
          ext x
          rfl
        rwa [he] at hs
      comm := by
        intro v w hvw
        ext x
        obtain ⟨κ, hκ, X', Y', i, j, h, -, -, -, himp⟩ := hfin
          {(⟨v, x⟩ : Occurrence K S (A.asSystem hμ X)),
            (⟨w, (A.asSystem hμ X).edge hvw x⟩ : Occurrence K S (A.asSystem hμ X))}
        obtain ⟨x', hx₁, hx₂⟩ := himp v x (by simp)
        obtain ⟨c', hc₁, hc₂⟩ := himp w ((A.asSystem hμ X).edge hvw x) (by simp)
        have hc : c' = (A.asSystem hκ X').edge hvw x' := by
          apply (i.onVertex w).injective
          rw [hc₁, ← hx₁]
          exact (DFunLike.congr_fun (i.comm hvw) x').symm
        change Fv w ((A.asSystem hμ X).edge hvw x) = (A.asSystem hμ Y).edge hvw (Fv v x)
        rw [← hc₂, hc, ← hx₂]
        have e₁ := DFunLike.congr_fun (h.comm hvw) x'
        have e₂ := DFunLike.congr_fun (j.comm hvw) (h.onVertex v x')
        simp only [Language.Embedding.comp_apply] at e₁ e₂
        rw [e₁, e₂] }
  have hFmem : ∀ p, (∃ n, p ∈ Ms n) → F.occImage p.1 = p.2 := by
    rintro ⟨⟨v, x⟩, ⟨w, y⟩⟩ ⟨n, hp⟩
    obtain rfl : v = w := hvert n _ hp
    exact congrArg (Sigma.mk v) (huniq v x y n hp).symm
  refine ⟨F, A.loc X Y F fun s => ?_, fun v => ⟨hinjv v, hsurj v⟩,
    fun p hp => hFmem p ⟨0, hMs0 ▸ hp⟩⟩
  obtain ⟨κ, hκ, X', Y', i, j, h, hi, hj, hh, himp⟩ := hfin s
  refine ⟨κ, hκ, X', Y', i, j, h, hi, hj, hh, ?_⟩
  rintro ⟨v, x⟩ ho
  obtain ⟨x', e₁, e₂⟩ := himp v x ho
  exact ⟨⟨v, x'⟩, congrArg (Sigma.mk v) e₁, congrArg (Sigma.mk v) e₂⟩

end Matching

end RouteScheme

end
end AEC
