/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralStages
public import LeanPool.AbstractElementaryCategoricity.Section8.TiedAlongGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82ExistsGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.MarkedPairScheme
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra67sStripEmbed
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra615sLevelIso
public import LeanPool.AbstractElementaryCategoricity.Section7.ClosureLevelT

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: The samples and their language (the samples).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **The strip order `W` of Lemma 8.3** (aec.tex 3345): "We may take J, Z, and a further order
W, to be padded dense orders. Padding means that the order has a well-ordered subset of its own
cardinality. In addition, W has many disjoint convex substrips, each of the level size." At a strong
limit `μ > κ`: `W = (H + 1) ×ₗ J₀` with `H = μ ×ₗ μ` and `J₀` small and `κ`-order-saturated; the
fibre over `a < μ` (all points whose first coordinate lies in the block `{a} × μ` of `H`) is convex,
padded, of size `μ`, and distinct fibres are disjoint.
interpretation (Dec 8 night): "many" is read as `μ` many (one per point of `lvlOrder μ`); each
substrip is padded so that Proposition 6.15's substrips are orders used (aec.tex 2761). -/
theorem infra_83_strip_family_order {κ μ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hμ : μ.IsStrongLimit)
    (hκμ : κ < μ) :
    ∃ (Wo : Type u) (_ : LinearOrder Wo) (_ : Nonempty Wo), OrderSat83.OrderSaturated κ Wo ∧
      DenselyOrdered Wo ∧ #Wo = μ ∧ IsPadded Wo ∧
      ∃ fib : lvlOrder μ → Set Wo,
        (∀ a, IsConvexRegion (fib a) ∧ #(fib a) = μ ∧ IsPadded ↥(fib a)) ∧
        Pairwise (Function.onFun Disjoint fib) := by
  classical
  obtain ⟨J₀, _, hJ₀, hcard₀⟩ := OrderSat83.exists_orderSaturated hκ
  have hμ0 : ℵ₀ ≤ μ := hμ.aleph0_le
  have hsucc : Order.succ κ < μ := hμ.isSuccLimit.succ_lt hκμ
  have hsmall : #J₀ < μ := hcard₀ ▸ hμ.isStrongPrelimit hsucc
  have hne₀ : Nonempty J₀ := by
    rw [← Cardinal.mk_ne_zero_iff, hcard₀]
    exact (power_ne_zero _ two_ne_zero)
  let H := lvlOrder μ ×ₗ lvlOrder μ
  let I := WithTop H
  let Wo := Lex (I × J₀)
  have hH : #H = μ := by
    change #(lvlOrder μ × lvlOrder μ) = μ
    rw [mk_prod, lift_id, mk_lvlOrder hμ0, mul_eq_self hμ0]
  have hI : #I = μ := by
    change #(Option H) = μ
    rw [mk_option, hH]
    exact add_one_eq hμ0
  have hW : #Wo = μ := by
    change #(I × J₀) = μ
    rw [mk_prod, lift_id, lift_id, hI]
    exact mul_eq_left hμ0 hsmall.le (Cardinal.mk_ne_zero _)
  have hsat : OrderSat83.OrderSaturated κ Wo := OrderSat83.orderSaturated_lex hJ₀
  have hκ1 : (1 : Cardinal) < κ := one_lt_aleph0.trans_le hκ
  let j₀ := Classical.arbitrary J₀
  let ι : lvlOrder μ → lvlOrder μ → Wo := fun a b => toLex (((toLex (a, b) : H) : I), j₀)
  have hι : ∀ a, StrictMono (ι a) := fun a b b' h =>
    Prod.Lex.toLex_lt_toLex.2 (Or.inl (WithTop.coe_lt_coe.2
      (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, h⟩))))
  let fib : lvlOrder μ → Set Wo := fun a => {w | ∃ b : lvlOrder μ, (ofLex w).1 = ((toLex (a,
    b) : H) : I)}
  have hfibι : ∀ a b, ι a b ∈ fib a := fun a b => ⟨b, rfl⟩
  have hfibc : ∀ a, #(fib a) = μ := fun a => by
    apply le_antisymm
    · exact hW ▸ Cardinal.mk_set_le _
    · rw [← mk_lvlOrder hμ0]
      exact Cardinal.mk_le_of_injective (f := fun b => (⟨ι a b, hfibι a b⟩ : fib a))
        (fun b b' h => (hι a).injective (congrArg Subtype.val h))
  have hfibp : ∀ a, IsPadded ↥(fib a) := fun a =>
    General.isPadded_of_embedding (ret_padded (lvlOrder μ))
      (OrderEmbedding.ofStrictMono (fun b => (⟨ι a b, hfibι a b⟩ : fib a))
        (fun b b' h => (hι a) h)) (by rw [hfibc, mk_lvlOrder hμ0])
  have hconv : ∀ a, IsConvexRegion (fib a) := by
    intro a x hx y hy z hxz hzy
    obtain ⟨b₁, hb₁⟩ := hx
    obtain ⟨b₂, hb₂⟩ := hy
    have h1 := Prod.Lex.monotone_fst _ _ hxz
    have h2 := Prod.Lex.monotone_fst _ _ hzy
    rw [hb₁] at h1
    rw [hb₂] at h2
    cases hz : (ofLex z).1 with
    | none => rw [hz] at h2; exact absurd h2 (not_le_of_gt (WithTop.coe_lt_top _))
    | some h =>
      rw [hz] at h1 h2
      have h1' : (toLex (a, b₁) : H) ≤ h := WithTop.coe_le_coe.1 h1
      have h2' : h ≤ (toLex (a, b₂) : H) := WithTop.coe_le_coe.1 h2
      have hn : (ofLex h).1 = a :=
        le_antisymm (Prod.Lex.monotone_fst _ _ h2') (Prod.Lex.monotone_fst _ _ h1')
      refine ⟨(ofLex h).2, ?_⟩
      have : h = toLex (a, (ofLex h).2) := by rw [← hn]; rfl
      rw [hz]; exact congrArg (fun t : H => ((t : H) : I)) this
  have hdisj : Pairwise (Function.onFun Disjoint fib) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    rintro w ⟨a, ha⟩ ⟨b, hb⟩
    rw [ha] at hb
    exact hmn (Prod.mk.inj (toLex.injective (WithTop.coe_injective hb))).1
  let a₀ := Classical.arbitrary (lvlOrder μ)
  refine ⟨Wo, inferInstance, ⟨ι a₀ a₀⟩, hsat, ⟨fun x y hxy => ?_⟩, hW, ?_, fib,
    fun a => ⟨hconv a, hfibc a, hfibp a⟩, hdisj⟩
  · obtain ⟨z, hz1, hz2⟩ := hsat {x} {y} (by simpa using hκ1) (by simpa using hκ1)
      (by simp [hxy])
    exact ⟨z, hz1 x rfl, hz2 y rfl⟩
  · exact General.isPadded_of_embedding (ret_padded (lvlOrder μ))
      (OrderEmbedding.ofStrictMono (ι a₀) (hι a₀)) (by rw [hW, mk_lvlOrder hμ0])

/-- **High samples, any scheme** (proof of Lemma 8.3, aec.tex 3341-3344): "At arbitrarily high
closed input levels choose a pair X = F(J) ≤ Y, Y ≃ F(Z), with Y all-dominated over X + b. Choose
the presentations sufficiently rich for any prescribed set-sized order-saturation bound. We may take
J, Z, and a further order W, to be padded dense orders. ... In addition, W has many disjoint convex
substrips, each of the level size. Proposition 6.15, in its presentation-invariant form, puts Y
over X into L = F(J + W). All these choices concern the already working scheme C." Together with
the Corollary 6.16 family `r_i : Y → X` of 3348 at the sample level.
REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): the sample half of
`infra_83_samples_language_general`; the expansion half is `infra_83_sample_expansion_general`. -/
theorem infra_83_samples_high_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hiso : P.CommutesWithIso)
    (_hTA : P.TiedAlongGeneral) (_hcompIso : ComponentwiseIso W)
    (_hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) (hfix : DDFixedPres W DD) :
    ∃ (fs : W.template.FiniteSupport) (N : General.NaturalPresentation W fs (fun J _ => IsPadded J))
      (ft : FixedTerms fs), DDFixedAt DD N ft ∧
    ∀ κ θ : Cardinal.{u}, ℵ₀ ≤ κ → ∃ μ ∈ R, θ ≤ μ ∧ κ < μ ∧ ∃ Sm : Sample83G W P μ,
      OrderSat83.OrderSaturated κ Sm.J.α ∧ OrderSat83.OrderSaturated κ Sm.Z.α ∧
      OrderSat83.OrderSaturated κ Sm.Wo.α ∧
      Nonempty (ApproximateRetraction K S W Sm.M.hμ Sm.M.X Sm.M.Y Sm.M.incl) ∧
      (∀ j : ft.ι, Sm.M.incl.onVertex (ft.vtx j) (Sm.eJ (ft.vtx j) (fs.realize _ (ft.term j))) =
        Sm.eZ (ft.vtx j) (fs.realize _ (ft.term j))) ∧
      Sm.PresBy N := by
  classical
  -- REPAIR OF STUB DECOMPOSITION (Dec 9): the samples are presented by a presentation with fixed
  -- distinguished data (Definition 5.2(2), aec.tex 2103; aec.tex 4072; `DDFixedPres`)
  obtain ⟨fs0, N0, ft0, h0⟩ := hfix
  obtain ⟨TT, ft, hft⟩ := infra_72_testing_tail_of W hpack.core R hR fs0 N0
    (fun _ N' => ∃ ft', DDFixedAt DD N' ft') ⟨ft0, h0⟩
  refine ⟨TT.fs, TT.N, ft, hft, fun κ θ hκ => ?_⟩
  have hTT : EligibleSubclass W.eligible TT.T := EligibleSubclass.trans TT.subclass hR
  obtain ⟨T', hE, hex⟩ := infra_82_exists_eligible W P hpack harr hiso TT.T hTT
  obtain ⟨μ, hθμ, hμT'⟩ := hE.2.1 (max θ (Order.succ κ))
  have hμT : μ ∈ TT.T := hE.1 hμT'
  have hel : μ ∈ W.eligible := hTT.1 hμT
  have hSL : μ.IsStrongLimit :=
    (testingClosed_mem_eligible TT.C TT.g (TT.mem hμT)).1.working.strongLimit
  have hκμ : κ < μ := (Order.lt_succ κ).trans_le ((le_max_right _ _).trans hθμ)
  have hμ0 : ℵ₀ ≤ μ := W.eligible_infinite μ hel
  -- "We may take J, Z, and a further order W, to be padded dense orders"
  obtain ⟨J, _, hJs, hJd, hJc, SJ, hSJ, hSJw⟩ := OrderSat83.exists_saturated_padded hκ hSL hκμ
  obtain ⟨Z, _, hZs, hZd, hZc, SZ, hSZ, hSZw⟩ := OrderSat83.exists_saturated_padded hκ hSL hκμ
  obtain ⟨Wo, _, _, hWs, hWd, hWc, hWp, fib, hfib, hfibd⟩ :=
    infra_83_strip_family_order hκ hSL hκμ
  have hJp : IsPadded J := ⟨⟨SJ, hSJ.trans hJc.symm, hSJw⟩⟩
  have hZp : IsPadded Z := ⟨⟨SZ, hSZ.trans hZc.symm, hSZw⟩⟩
  have hne : ∀ (A : Type u), #A = μ → Nonempty A := fun A hA =>
    mk_ne_zero_iff.mp (hA ▸ (aleph0_pos.trans_le hμ0).ne')
  have : Nonempty J := hne J hJc
  have : Nonempty Z := hne Z hZc
  have : Fact (IsPadded J) := ⟨hJp⟩
  have : Fact (IsPadded Z) := ⟨hZp⟩
  have hJWc : #(stripAppend J Wo) = μ := by
    change #(J ⊕ Wo) = μ
    rw [mk_sum, lift_id, lift_id, hJc, hWc, add_eq_self hμ0]
  have : Fact (IsPadded (stripAppend J Wo)) :=
    ⟨TT.N.adm_mono J _ hJp (stripInl J Wo) (hJWc.trans hJc.symm)⟩
  -- "choose a pair X = F(J) ≤ Y ... with Y all-dominated over X + b" (Theorem 7.9 / Lemma 8.2)
  obtain ⟨M, hMμ, e, he, hebij⟩ := hex μ hμT' (TT.N.pres hel J hJc)
  subst hMμ
  -- "Y ≃ F(Z)": all objects at a level are isomorphic (shared `infra_615s_level_iso`)
  obtain ⟨φZ, hφZ, eZ, heZ⟩ := infra_615s_level_iso TT.N M.hμ Z hZc M.Y
  -- "Proposition 6.15, in its presentation-invariant form, puts Y over X into L = F(J + W)"
  have hinf : Infinite (lvlOrder M.μ) :=
    Cardinal.infinite_iff.mpr (by rw [mk_lvlOrder hμ0]; exact hμ0)
  let ψ := Infinite.natEmbedding (lvlOrder M.μ)
  obtain ⟨g, hg, hgc⟩ := infra_67s_strip_embed_padded hpack TT hμT M.hμ J Wo hJc hWc hJWc
    (fun n => fib (ψ n)) (fun n => ⟨(hfib _).1, (hfib _).2.1⟩)
    (fun m n hmn => hfibd (ψ.injective.ne hmn)) (fun n => (hfib _).2.2) M.Y
    (e.comp M.incl) (W.comp e M.incl he M.incl_arrow)
  -- the Corollary 6.16 family (3348)
  obtain ⟨AR⟩ := TT.retract hμT M.X M.Y M.incl M.incl_arrow
  obtain ⟨χ⟩ := Cardinal.eq.1 (hWc.trans (mk_lvlOrder hμ0).symm)
  let Sm : Sample83G W P M.μ :=
    { M := M, level := rfl, J := ⟨J⟩, Z := ⟨Z⟩, Wo := ⟨Wo⟩, padJ := hJp, padZ := hZp,
      padW := hWp, denseJ := hJd, denseZ := hZd, denseW := hWd, cardJ := hJc, cardZ := hZc,
      cardW := hWc, strip := fun w => fib (χ w),
      strip_convex := fun w => ⟨fun x hx y hy z hz => (hfib _).1 x hx y hy z hz.1 hz.2⟩,
      strip_card := fun w => (hfib _).2.1,
      strip_disj := fun w w' hne => hfibd (χ.injective.ne hne),
      eJ := fun v => (MarkedPairScheme.equivOfBijective (e.onVertex v) (hebij v)).comp
        (TT.N.e M.hμ J hJc v),
      eZ := eZ,
      L := TT.N.pres M.hμ (stripAppend J Wo) hJWc, toL := g, toL_arrow := hg,
      eL := fun v => TT.N.e M.hμ (stripAppend J Wo) hJWc v,
      overX := fun v x => hgc v x
      eJ_edge := fun {i j} h x => by
        change (W.asSystem _ M.X).edge h (e.onVertex i (TT.N.e M.hμ J hJc i x)) =
          e.onVertex j (TT.N.e M.hμ J hJc j ((W.template.present J).edge h x))
        rw [← TT.N.e_edge]
        exact (congrFun (congrArg DFunLike.coe (e.comm h)) _).symm
      eZ_edge := fun {i j} h x => by
        rw [heZ, heZ, ← TT.N.e_edge]
        exact (congrFun (congrArg DFunLike.coe (φZ.comm h)) _).symm
      eL_edge := fun {i j} h x => TT.N.e_edge M.hμ (stripAppend J Wo) hJWc h x }
  have hPres : Sm.PresBy TT.N := by
    refine ⟨⟨⟨hJp⟩, Sm.cardJ, ⟨e, he, fun v x => rfl⟩⟩,
      ⟨inferInstance, hJWc,
        ⟨SystemArrow.refl (W.asSystem M.hμ Sm.L),
          W.structural_iso _ _ _ (W.isStructIso_refl _), fun v x => rfl⟩⟩⟩
  refine ⟨M.μ, TT.subclass.1 hμT, (le_max_left _ _).trans hθμ, hκμ, Sm, hJs, hZs, hWs, ⟨AR⟩,
    fun j => ?_, hPres⟩
  -- the fixed data of `X = F(J)` and `Y ≃ F(Z)` agree (`Section8Arrows`: `incl ∘ e` and `φZ` are
  -- arrows of `C`)
  change M.incl.onVertex _ (e.onVertex _ (TT.N.e M.hμ J hJc _ _)) = _
  rw [heZ]
  exact ddfix_agree harr hft hJc hZc (e.comp M.incl) (W.comp e M.incl he M.incl_arrow) φZ
    (W.structural_iso _ _ φZ hφZ) j

end
end AEC
