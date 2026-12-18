/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StTail
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StTestingLevel
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StCopies
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StChain
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StLocal
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StKnown
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StUniq

/-!
- result: Proposition 10.7 (Change of base for the geometry)
- source: source/openai-tex/build/sections/10-geometry.tex:308-309
- step: Since $ D^{K} $ (x, Z) \(= D^{K} (x_{j},\) Z), the two candidate types over B agree on
  every test of the uniform comparison size. Bounded testing makes their full types equal.
- interpretation (Dec 8, NOT a repair of the English proof): "a sufficiently closed level much
  larger than λ₀" (aec.tex 4074) is read as Prop 6.15's "closed under the bounds below with that
  cardinal included in their fixed input data". The converse's last step "Bounded testing makes
  their full types equal" (aec.tex 4090) needs the level closed under the testing bounds; our
  bounded testing (`TestingBoundAt`) holds only on such levels. So B's level must lie in an
  unbounded set T ⊆ W.eligible of levels above λ₀ closed under W's testing function
  (`general_tail_closed_under`), NOT merely be any eligible level ≥ a threshold. This is reading
  the paper's own closure condition, not patching a gap.
- excerpt: For the converse let x be a finite list independent over P (B). Fix a parameter test Z ⊆
  B large enough to be used in the uniform comparison of the type of x over B, but with |Z| < λ₀.
  ... A known product of the $ p^{B} $ has this same joint diagram with Z ... Since $ D^{K} $ (x,
  Z) \(= D^{K} (x_{j},\) Z), the two candidate types over B agree on every test of the uniform
  comparison size. Bounded testing makes their full types equal. This proves the converse.

A list `xs` independent over `P(B)` has, over `B`, the type of a known product `ys` of copies of
`p^B` of the same length: the two extensions amalgamate over `B` with `xs` sent to `ys`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The base-change comparison at a specified closed level. The proof uses the underlying
models and their actual common copy, not membership in one fixed-diagram scheme. -/
theorem infra_10_7_same_type_at (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (μ : Cardinal.{u})
    (hcl : ClosedLevel K (singleModelDataOfCategorical K).E
      (singleModelDataOfCategorical K).D (singleModelDataOfCategorical K).g μ)
    (hlt : D.lam0 < μ) :
    ∀ (B : PointedModel K D) (N : Model K.τ)
        (g : Language.Embedding K.τ B.M.carrier N.carrier),
        Model.card B.M = μ → K.Mem B.M → K.Mem N → K.Strong g → Model.card N = Model.card B.M →
        ∀ xs : List N.carrier, (∀ x ∈ xs, InPointSet D N (g.comp B.copy) x) →
          (∀ F : List B.M.carrier, FiniteIndependent D B.M B.copy F →
              FiniteIndependent D N (g.comp B.copy) (F.map g ++ xs)) →
        ∀ (N₀ : Model K.τ) (g₀ : Language.Embedding K.τ B.M.carrier N₀.carrier)
          (ys : List N₀.carrier),
          K.Mem N₀ → K.Strong g₀ → Model.card N₀ = Model.card B.M → ys.length = xs.length →
          (∀ y ∈ ys, D.realizes N₀ (g₀.comp B.copy) y) →
          (∀ i : Fin ys.length,
            ∃ (M' : Model K.τ) (k : Language.Embedding K.τ M'.carrier N₀.carrier)
              (b : Language.Embedding K.τ B.M.carrier M'.carrier),
              K.Mem M' ∧ K.Strong k ∧ K.Strong b ∧ (∀ x, k (b x) = g₀ x) ∧
              (∀ j : Fin ys.length, j < i → ∃ y, k y = ys.get j) ∧
              ∀ y, k y ≠ ys.get i) →
          ∃ (N' : Model K.τ) (h : Language.Embedding K.τ N.carrier N'.carrier)
            (h₀ : Language.Embedding K.τ N₀.carrier N'.carrier),
            K.Mem N' ∧ K.Strong h ∧ K.Strong h₀ ∧ (∀ x, h (g x) = h₀ (g₀ x)) ∧
            xs.map h = ys.map h₀ := by
  intro B N g hμ hB hN hg hNc xs hpts hindep N₀ g₀ ys hN₀ hg₀ hcN₀ hlen hreal hwit
  have hcardB : D.lam0 < Model.card B.M := hμ ▸ hlt
  have hBc : ∀ ρ, aleph0 ≤ ρ → ρ < μ →
      (singleModelDataOfCategorical K).D.t ρ ≤ Model.card B.M :=
    fun ρ h0 hρ => hμ ▸ (hcl.t_lt h0 hρ).le
  have hBl : ∀ ρ, aleph0 ≤ ρ → ρ < D.lam0 →
      (singleModelDataOfCategorical K).D.t ρ ≤ Model.card B.M :=
    fun ρ h0 hρ => (hD0.closedLevel.t_lt h0 hρ).le.trans hcardB.le
  -- the uniform comparison size fits below λ₀ (aec.tex 4078)
  have hls : aleph0 ≤ ls K := (isLSBound_ls K).1
  have hsz : (singleModelDataOfCategorical K).g aleph0 + ls K < D.lam0 :=
    Cardinal.add_lt_of_lt (hD0.1.le) (hD0.closedLevel.g_lt le_rfl hD0.1) hD0.closedLevel.ls_lt
  have hθl : Order.succ ((singleModelDataOfCategorical K).g aleph0 + ls K) < D.lam0 := by
    obtain ⟨ℓ, -, h1, h2⟩ := hD0.2.2.2 _ hsz
    exact (Order.succ_le_of_lt h1).trans_lt h2
  have hθreg : (Order.succ ((singleModelDataOfCategorical K).g aleph0 + ls K)).IsRegular :=
    Cardinal.isRegular_succ (hls.trans le_add_self)
  have htest : ∀ (β : Type u), #β ≤ (singleModelDataOfCategorical K).g aleph0 + ls K →
      ∀ Z : β → B.M.carrier, JointAgree (singleModelDataOfCategorical K).D D.lam0 xs.get
        (ys.get ∘ Fin.cast hlen.symm) (g ∘ Z) (g₀ ∘ Z) := by
    intro β hβ Z
    have hβθ : #β < Order.succ ((singleModelDataOfCategorical K).g aleph0 + ls K) :=
      hβ.trans_lt (Order.lt_succ _)
    obtain ⟨x, hx, hagree, hindx⟩ := infra_10_7_st_copies K D hD hD0 hls0 μ hcl hlt
      B N g hμ hB hN hg xs hpts hindep β Z _ hθreg hβθ hθl
    obtain ⟨Ns, s, fs, xN, hNs, hfs, hNsc, d, hs, hsc, hsZ, hxN, C, -⟩ :=
      infra_10_7_st_chain K D hD hD0 hls0 B hB hcardB β Z _ hθreg hβθ hθl x xs.length hx hindx
    obtain ⟨j, hj⟩ := infra_10_7_st_local K D hD hD0 hls0 B hB hcardB (hμ ▸ hcl.cat) β Z _ hθreg
      hβθ hθl x xs.length hx hindx Ns s fs xN hNs hfs hNsc d hs hsc hsZ hxN C
    have hk := infra_10_7_st_known K D hD hD0 hls0 B hB N₀ g₀ ys hN₀ hg₀ hreal hwit β Z
      (hβ.trans hsz.le)
    have hu := infra_10_7_st_uniq K D hD hD0 hls0 μ hcl B hμ hB B.M N₀
      (Language.Embedding.refl K.τ B.M.carrier) g₀ hB hN₀ (K.strong_refl _ hB) hg₀ (x j) ys
      xs.length (hx j) hlen β Z hj hk
    have hc := hagree j
    exact JointAgree.trans hB hBl hc.symm hu
  obtain ⟨N', h, h₀, hN', hh, hh₀, -, hcomm, hmap⟩ :=
    infra_10_7_st_testing_level K D hD0 μ hcl B.M N N₀ hμ (hNc.trans hμ)
      (hcN₀.trans hμ) hB g g₀ hN hN₀ hg hg₀ xs.length
      xs.get (ys.get ∘ Fin.cast hlen.symm) htest
  refine ⟨N', h, h₀, hN', hh, hh₀, hcomm, ?_⟩
  apply List.ext_get (by simp [hlen])
  intro i h1 h2
  simpa using hmap ⟨i, by simpa using h1⟩

theorem infra_10_7_same_type (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (W : WorkingScheme K oneVertexShape.{u}) (_hW : IsWorkingPackage W)
    (hlev : ∀ μ ∈ W.eligible, D.lam0 < μ)
    (_hne : ∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ))
    (C : PointedCopies D W) (hT5 : ∃ T5 : Set Cardinal.{u}, EligibleSubclass W.eligible T5) :
    ∃ lam : Cardinal.{u}, D.lam0 < lam ∧ ∃ T : Set Cardinal.{u}, StrongTail W.eligible T ∧
      CountablySupClosed T ∧
      ∀ (B : PointedModel K D) (N : Model K.τ)
        (g : Language.Embedding K.τ B.M.carrier N.carrier),
        C.IsLargeObject T lam B → K.Mem B.M → K.Mem N → K.Strong g → Model.card N = Model.card B.M →
        ∀ xs : List N.carrier, (∀ x ∈ xs, InPointSet D N (g.comp B.copy) x) →
          (∀ F : List B.M.carrier, FiniteIndependent D B.M B.copy F →
              FiniteIndependent D N (g.comp B.copy) (F.map g ++ xs)) →
        ∀ (N₀ : Model K.τ) (g₀ : Language.Embedding K.τ B.M.carrier N₀.carrier)
          (ys : List N₀.carrier),
          K.Mem N₀ → K.Strong g₀ → Model.card N₀ = Model.card B.M → ys.length = xs.length →
          (∀ y ∈ ys, D.realizes N₀ (g₀.comp B.copy) y) →
          (∀ i : Fin ys.length,
            ∃ (M' : Model K.τ) (k : Language.Embedding K.τ M'.carrier N₀.carrier)
              (b : Language.Embedding K.τ B.M.carrier M'.carrier),
              K.Mem M' ∧ K.Strong k ∧ K.Strong b ∧ (∀ x, k (b x) = g₀ x) ∧
              (∀ j : Fin ys.length, j < i → ∃ y, k y = ys.get j) ∧
              ∀ y, k y ≠ ys.get i) →
          ∃ (N' : Model K.τ) (h : Language.Embedding K.τ N.carrier N'.carrier)
            (h₀ : Language.Embedding K.τ N₀.carrier N'.carrier),
            K.Mem N' ∧ K.Strong h ∧ K.Strong h₀ ∧ (∀ x, h (g x) = h₀ (g₀ x)) ∧
            xs.map h = ys.map h₀ := by
  obtain ⟨T, hT, hTsup, hTc⟩ := infra_10_7_st_tail K D hD hD0 hls0 W hlev hT5
  refine ⟨Order.succ D.lam0, Order.lt_succ D.lam0, T, hT, hTsup, ?_⟩
  intro B N g hBW
  obtain ⟨μ, -, hμT, -, hμ⟩ := hBW.card_eq
  exact infra_10_7_same_type_at K D hD hD0 hls0 μ (hTc μ hμT).1 (hTc μ hμT).2 B N g hμ

end
end AEC
