/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1110
public import LeanPool.AbstractElementaryCategoricity.Section10.Results
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7SameType
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7KnownProduct
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10ZeroCard
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10ZkFreshIndep
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10ZkGlue

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types), zero axes
- source: source/openai-tex/build/sections/11-geometric-systems.tex:599-600
- step: At zero axes this is the base-change calculation of Proposition 10.7.
- excerpt: Proof. At zero axes this is the base-change calculation of Proposition 10.7. Types in
  the pointed scheme over a whole pointed base are the underlying K-types: an amalgam or type
  identification over that base already fixes the point. All objects at the level have full P-rank
  by Corollary 10.10.
- reading: on zero axes a jointly fresh tuple is a list of distinct new basis elements of the
  root over `P(X_∅)`; it is independent over the whole pointed base `X_∅`, so by Proposition 10.7
  (at its sufficiently closed levels) it is a product of copies of `p^{X_∅}`; products over the
  base have one K-type. This stub states the K-type conclusion: a K-amalgam of the two roots over
  `X_∅` identifying the tuples.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal


theorem infra_11_10_zero_ktype (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass {μ : Cardinal.{u} | μ.IsStrongLimit} T ∧
      (∀ μ ∈ T, D.lam0 < μ) ∧
      ∀ μ ∈ T, n = 0 →
      ∀ (X Y0 Y1 : GeometricSystem K n L) (PX : X.IsPointed D) (P0 : Y0.IsPointed D)
        (P1 : Y1.IsPointed D),
        X.UniformAt μ → Y0.UniformAt μ → Y1.UniformAt μ →
        ∀ (f0 : GeometricArrow K X Y0) (f1 : GeometricArrow K X Y1),
          f0.IsPointed PX P0 → f1.IsPointed PX P1 →
          ∀ (k : ℕ) (labs : Fin k → Finset (Fin n)) (hlabs : ∀ i, labs i ∈ L)
            (b0 : ∀ i, (Y0.vertex (labs i)).carrier)
            (b1 : ∀ i, (Y1.vertex (labs i)).carrier),
            JointlyFreshIndexed f0 labs hlabs b0 →
            JointlyFreshIndexed f1 labs hlabs b1 →
            ∃ (N : Model K.τ) (h0 : ∀ t, Language.Embedding K.τ (Y0.vertex t).carrier N.carrier)
              (h1 : ∀ t, Language.Embedding K.τ (Y1.vertex t).carrier N.carrier),
              K.Mem N ∧ (∀ t, K.Strong (h0 t)) ∧ (∀ t, K.Strong (h1 t)) ∧
              (∀ t, (h0 t).comp (f0.onVertex t) = (h1 t).comp (f1.onVertex t)) ∧
              ∀ i, h0 (labs i) (b0 i) = h1 (labs i) (b1 i) := by
  classical
  obtain ⟨lam3, hl03, hrc⟩ := infra_11_10_zero_card K D hD hD0 hls0
  let T := eligibleTail {μ | LamClosedLevel K μ} (Order.succ lam3)
  have hT := (lamClosedLevel_eligible K).tail (Order.succ lam3)
  refine ⟨T, ⟨fun μ hμ => hμ.1.mem_eligible.1.working.strongLimit, hT.2⟩, ?_, ?_⟩
  · rintro μ ⟨-, hμ⟩
    exact hl03.trans (Order.succ_le_iff.mp hμ)
  rintro μ ⟨hμ, hΛμ⟩ rfl X Y0 Y1 PX P0 P1 hX hY0 hY1 f0 f1 hf0 hf1 k labs hlabs b0 b1 hfr0 hfr1
  have hl3 : lam3 < μ := Order.succ_le_iff.mp hΛμ
  have hlμ : D.lam0 < μ := hl03.trans hl3
  have hcX := hrc μ hl3 X PX hX rfl ∅
  have hc0 := hrc μ hl3 Y0 P0 hY0 rfl ∅
  have hc1 := hrc μ hl3 Y1 P1 hY1 rfl ∅
  let B0 : PointedModel K D := ⟨X.vertex ∅, PX.copy ∅, PX.copy_strong ∅, PX.copy_delta ∅⟩
  obtain ⟨N₀, g₀, ys, hN₀, hg₀, hN₀c, hlen, hyr, hyp⟩ :=
    infra_10_7_known_product_at K D hD hD0 μ hμ hlμ k B0 (X.inK ∅) hcX
  have hsub : ∀ t : Finset (Fin 0), t ⊆ ∅ := fun t z _ => z.elim0
  have side : ∀ (Y : GeometricSystem K 0 L) (PY : Y.IsPointed D) (f : GeometricArrow K X Y),
      f.IsPointed PX PY → Model.card (Y.vertex ∅) = μ →
      ∀ b : ∀ i, (Y.vertex (labs i)).carrier, JointlyFreshIndexed f labs hlabs b →
      ∃ (N' : Model K.τ) (h : Language.Embedding K.τ (Y.vertex ∅).carrier N'.carrier)
        (h₀ : Language.Embedding K.τ N₀.carrier N'.carrier),
        K.Mem N' ∧ K.Strong h ∧ K.Strong h₀ ∧
        (∀ x, h (f.onVertex ∅ x) = h₀ (g₀ x)) ∧
        ∀ i : Fin k, h (Y.le (hsub (labs i)) (b i)) =
          h₀ (ys.get ⟨i, i.isLt.trans_eq hlen.symm⟩) := by
    intro Y PY f hf hcY b hfr
    obtain ⟨hpts, hind⟩ := infra_11_10_zk_fresh_indep K D hD hls0 X Y PX PY f hf k labs hlabs b hfr
    have hgc : (f.onVertex ∅).comp B0.copy = PY.copy ∅ := hf ∅
    let xs := List.ofFn (fun i => Y.le (hsub (labs i)) (b i))
    obtain ⟨N', h, h₀, hN', hh, hh₀, hcomm, hmap⟩ :=
      infra_10_7_same_type_at K D hD hD0 hls0 μ hμ.closedLevel hlμ B0 (Y.vertex ∅)
        (f.onVertex ∅) hcX (X.inK ∅) (Y.inK ∅) (f.onVertex_strong ∅)
        (hcY.trans hcX.symm) xs (by rw [hgc]; exact hpts)
        (fun F hF => by rw [hgc]; exact hind F hF)
        N₀ g₀ ys hN₀ hg₀ (hN₀c.trans hcX.symm) (by simp [xs, hlen]) hyr hyp
    refine ⟨N', h, h₀, hN', hh, hh₀, hcomm, fun i => ?_⟩
    have h2 := congrArg (fun l => l[(i : ℕ)]?) hmap
    have hi : (i : ℕ) < ys.length := i.isLt.trans_eq hlen.symm
    simp only [xs, List.getElem?_map, List.getElem?_ofFn, List.getElem?_eq_getElem hi] at h2
    simpa [List.get_eq_getElem, eq_comm] using h2
  obtain ⟨N0', h0, h00, hN0', hh0, hh00, hx0, hb0⟩ := side Y0 P0 f0 hf0 hc0 b0 hfr0
  obtain ⟨N1', h1, h01, hN1', hh1, hh01, hx1, hb1⟩ := side Y1 P1 f1 hf1 hc1 b1 hfr1
  obtain ⟨N, m0, m1, c, hN, hm0, hm1, hg0, hg1⟩ := infra_11_10_zk_glue K μ hμ
    (hls0.trans hlμ.le) N₀ (Y0.vertex ∅) (Y1.vertex ∅) N0' N1' h0 h00 h1 h01 hN₀
    (Y0.inK ∅) (Y1.inK ∅) hN0' hN1' hh0 hh00 hh1 hh01 hN₀c hc0 hc1
  refine ⟨N, fun t => m0.comp (Y0.le (hsub t)), fun t => m1.comp (Y1.le (hsub t)), hN,
    fun t => K.strong_trans _ _ (Y0.le_strong _) hm0,
    fun t => K.strong_trans _ _ (Y1.le_strong _) hm1, fun t => ?_, fun i => ?_⟩
  · ext x
    have e0 := congrArg (fun e => e x) (f0.comm (hsub t))
    have e1 := congrArg (fun e => e x) (f1.comm (hsub t))
    simp only [Language.Embedding.comp_apply] at e0 e1 ⊢
    rw [← e0, ← e1, hg0 _ _ (hx0 _), hg1 _ _ (hx1 _)]
  · simp only [Language.Embedding.comp_apply]
    rw [hg0 _ _ (hb0 i), hg1 _ _ (hb1 i)]

end
end AEC
