/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1112
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12FbLocal
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12FbJoin
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12FbSwap
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12FbDescend
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12FbCongr
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWitness
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11Remaining

/-!
- result: Claim 11.12 (Bounded rank cost and chosen coordinates), in `G_L`
- source: source/openai-tex/build/sections/11-geometric-systems.tex:763-792
- step: "The witnessing-chain assertion of Theorem 7.13 retains this configuration in a chain
  X = V_0 → V_1 → ⋯ → V_ω, where a_i is free over V_i from X and belongs to V_{i+1}. We may
  construct
  this chain inside the actual U. ... The tuple d is finite, so Proposition 6.13 at the limit of
  cofinality ω makes the actual type tp(d/V_ω; U) free from some V_n. Hence d and a_n have product
  over V_n. The base-change rule of Proposition 6.12, together with the freeness of a_n over V_n
  from X, gives that a_n and d have product over X."
- note: proved (Dec 15). The ω-list (a_i) (indexed by ULift ℕ) is product-independent by Claim
  11.11 (infra_11_11_fresh_pi, with FiniteFreshProduct from infra_11_11_remaining: aec.tex 4470 "It
  is jointly fresh and hence product-independent over X"); Theorem 7.13's witnessing chain
  (infra_713s_witness) is built in a common extension (aec.tex 4470 "Equivalently, the
  witnessing-chain amalgamation may retain all of these data in a common extension"); fb_local,
  fb_join, fb_swap, fb_descend, fb_swap and fb_congr then give the product over X. INTERPRETATION:
  the levels are restricted to ℵ₀ < μ (eligibleTail ... (succ ℵ₀)), an eligible subclass of T, so
  the ω-list is bounded below μ (Theorem 7.13 asks |list| < μ); the conclusion is asserted on an
  eligible subclass, as the statement already allows.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Some `a_k` and `d` have (tied) product over `X`. -/
theorem infra_11_12_fb_product (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      FreshSequenceProduct K S W Gd T' hT' := by
  /- Assembly (aec.tex 4470-4478). -/
  by_cases hS : Nonempty S.Vertex
  swap
  · refine ⟨T, ⟨subset_rfl, hTe.2.1, hTe.2.2⟩, hT, ?_⟩
    intro μ hμ X U Y sf sg hsg sh f g h extra ι dU s hs a hset
    exact absurd ⟨(Gd.F X).vertex.symm ∅⟩ hS
  -- Claim 11.11: "It is jointly fresh and hence product-independent over X" (aec.tex 4470)
  obtain ⟨Tr, hTer, hTr, -, hprodr, -⟩ := infra_11_11_remaining K S W hpack Gd hD hls0 ⟨T, hTe⟩
  have hTe0 : EligibleSubclass W.eligible (T ∩ Tr) := EligibleSubclass.inter hTe hTer
  have hE0 : EligibleSubclass T (T ∩ Tr) := ⟨Set.inter_subset_left, hTe0.2.1, hTe0.2.2⟩
  have hT0 : Tail W.eligible (T ∩ Tr) := ⟨hTe0.1, hTe0.2.1⟩
  have hprod0 : FiniteFreshProduct K S W Gd (T ∩ Tr) hT0 := hprodr.mono Set.inter_subset_right
  obtain ⟨Cl⟩ := general_levelClosure W hpack (T ∩ Tr) hTe0
  obtain ⟨Tw, hw, Hw⟩ := infra_713s_witness W hpack (T ∩ Tr) hTe0 Cl
  obtain ⟨Tl, hl, Hl⟩ := infra_11_12_fb_local W hpack (T ∩ Tr) hTe0
  obtain ⟨Tc, hc, Hc⟩ := infra_11_12_fb_congr W hpack (T ∩ Tr) hTe0
  obtain ⟨Ts, hs', Hs⟩ := infra_11_12_fb_swap W hpack (T ∩ Tr) hTe0
  obtain ⟨Td, hd, Hd⟩ := infra_11_12_fb_descend W hpack (T ∩ Tr) hTe0 hS
  have hI : EligibleSubclass (T ∩ Tr)
      (eligibleTail ((((Tw ∩ Tl) ∩ Tc) ∩ Ts) ∩ Td) (Order.succ ℵ₀)) :=
    ((((hw.inter hl).inter hc).inter hs').inter hd).tail _
  have hTE' := EligibleSubclass.trans hI hTe0
  refine ⟨_, EligibleSubclass.trans hI hE0, ⟨hTE'.1, hTE'.2.1⟩, ?_⟩
  intro μ hμ X U Y sf sg hsg sh f g h extra ι dU s hs a hset
  have hμe : μ ∈ W.eligible := hTE'.1 hμ
  have hμw : μ ∈ Tw := hμ.1.1.1.1.1
  have hμl : μ ∈ Tl := hμ.1.1.1.1.2
  have hμc : μ ∈ Tc := hμ.1.1.1.2
  have hμs : μ ∈ Ts := hμ.1.1.2
  have hμd : μ ∈ Td := hμ.1.2
  have hμ0 : ℵ₀ < μ := Order.succ_le_iff.mp hμ.2
  have hμT0 : μ ∈ T ∩ Tr := hw.1 hμw
  obtain ⟨-, hsub, hfinι, -, -, hfr⟩ := hset
  obtain ⟨-, hface, -, hpt, -, -⟩ := hsub
  have hinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμe
  have hlenA : #PUnit.{u + 1} < μ := (Cardinal.lt_aleph0_of_finite _).trans_le hinf
  have hlenD : #ι < μ := (Cardinal.lt_aleph0_of_finite _).trans_le hinf
  -- the jointly fresh ω-list (a_i) over X, hosted in U, is product-independent
  let Ls := freshList sg hsg (Gd.F U) (ι := ULift.{u} ℕ) (fun _ => s) (fun _ => hs)
    (fun i => a i.down)
  let : LinearOrder Ls.δ := (inferInstance : LinearOrder (ULift.{u} ℕ))
  have : WellFoundedLT Ls.δ := (inferInstance : WellFoundedLT (ULift.{u} ℕ))
  have hPI : General.ProductIndependentTied Ls :=
    infra_11_11_fresh_pi K S W Gd (T ∩ Tr) hT0 hprod0 μ hμT0 X U sg hsg g (ι := ULift.{u} ℕ)
      (fun _ => s) (fun _ => hs) (fun i => a i.down) hpt hface
      (hfr.comp (fun i : ULift.{u} ℕ => i.down) ULift.down_injective)
  have hcard : #(Σ i, Ls.indexAt i) < μ := by
    change #(Σ _ : ULift.{u} ℕ, PUnit.{u + 1}) < μ
    rw [Cardinal.mk_congr (Equiv.sigmaPUnit _), Cardinal.mk_eq_aleph0]
    exact hμ0
  -- the witnessing chain X = V_0 → V_1 → ⋯ → V_ω of Theorem 7.13 (in a common extension)
  obtain ⟨C⟩ := Hw μ hμw hμe X Ls hPI hcard
  -- d, read in the ambient of the chain, over V_ω
  let p : TupleOver K S W hμe (C.stage ⊤) :=
    asTuple C.toTop C.toTop_arrow (fun i => C.listToTop.mapOcc (dU i))
  -- Proposition 6.13: tp(d/V_ω) is free from some V_k
  obtain ⟨k, hkfree⟩ := Hl μ hμl hμe X Ls (⟨Equiv.ulift, Iff.rfl⟩ : Ls.δ ≃o ℕ) C p rfl hfinι
  have hk : ((k : WithTop Ls.δ)) ≤ ⊤ := le_top
  let aK : TupleOver K S W hμe (C.stage (k : WithTop Ls.δ)) :=
    asTuple (C.step hk) (C.step_arrow hk) (C.mark k ⊤ (WithTop.coe_lt_top k))
  let dK : TupleOver K S W hμe (C.stage (k : WithTop Ls.δ)) :=
    p.restrict (C.step hk) (C.step_arrow hk)
  -- "Hence d and a_n have product over V_n" (aec.tex 4476)
  have P1 : General.IsProductTied aK dK (aK.join p) (Equiv.refl _) :=
    infra_11_12_fb_join (C.step hk) (C.step_arrow hk) (C.mark k ⊤ (WithTop.coe_lt_top k)) p hkfree
  have P2 := Hs μ hμs hμe (C.stage (k : WithTop Ls.δ)) aK dK (aK.join p) (Equiv.refl _) rfl rfl rfl
    hlenA hlenD P1
  -- base change along X → V_k, with a_k free over V_k from X (aec.tex 4478)
  have hfreeA : General.IsTiedFreeMixed (C.into (k : WithTop Ls.δ))
      (aK.restrict (C.into (k : WithTop Ls.δ)) (C.into_arrow _)) aK (Equiv.refl _) := C.free k
  have P3 := Hd μ hμd hμe X (C.stage (k : WithTop Ls.δ)) (C.into _) (C.into_arrow _) dK aK
    (aK.join p) _ rfl rfl rfl hlenD hlenA hfreeA P2
  have P4 := Hs μ hμs hμe X _ _ _ _ rfl rfl rfl hlenD hlenA P3
  -- the tuples built in the chain have the Galois types of a_k, d and (a_k, d) in U
  have hcomm : ∀ v x, C.toTop.onVertex v ((C.step hk).onVertex v ((C.into _).onVertex v x)) =
      C.listToTop.onVertex v (sg.onVertex v x) := by
    intro v x
    have h1 := DFunLike.congr_fun (C.into_step hk v) x
    have h2 := DFunLike.congr_fun (C.comm_A v) x
    simp only [Language.Embedding.comp_apply] at h1 h2
    rw [h1]; exact h2
  have hreflP : W.permitted (X := C.top) (Y := C.top) (SystemArrow.refl (W.asSystem hμe C.top)) :=
    W.structural_iso C.top C.top (SystemArrow.refl _) (W.isStructIso_refl C.top)
  have G1 : SameGaloisType (aK.restrict (C.into _) (C.into_arrow _))
      (singleOver sg hsg (seqOcc K S W Gd hs a k.down)) (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨μ, hμe, C.top, C.toTop, C.listToTop, C.toTop_arrow, C.listToTop_arrow, ?_, ?_⟩
    · intro v; ext x; exact hcomm v x
    · intro i; exact C.mark_spec k PUnit.unit
  have G2 : SameGaloisType (dK.restrict (C.into _) (C.into_arrow _)) (asTuple sg hsg dU)
      (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨μ, hμe, C.top, SystemArrow.refl _, C.listToTop, hreflP, C.listToTop_arrow, ?_, ?_⟩
    · intro v; ext x; exact hcomm v x
    · intro i; rfl
  have G3 : SameGaloisType ((aK.join p).restrict (C.into _) (C.into_arrow _))
      (asTuple sg hsg (Sum.elim (fun _ : PUnit.{u + 1} => seqOcc K S W Gd hs a k.down) dU))
      (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨μ, hμe, C.top, SystemArrow.refl _, C.listToTop, hreflP, C.listToTop_arrow, ?_, ?_⟩
    · intro v; ext x; exact hcomm v x
    · rintro (i | i)
      · exact C.mark_spec k PUnit.unit
      · rfl
  refine ⟨k.down, Hc μ hμc hμe X (aK.restrict (C.into _) (C.into_arrow _))
    (dK.restrict (C.into _) (C.into_arrow _)) ((aK.join p).restrict (C.into _) (C.into_arrow _))
    (singleOver sg hsg (seqOcc K S W Gd hs a k.down))
    (asTuple sg hsg dU)
    (asTuple sg hsg (Sum.elim (fun _ : PUnit.{u + 1} => seqOcc K S W Gd hs a k.down) dU)) _
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) rfl rfl rfl rfl rfl rfl hlenA hlenD
    G1 G2 G3 ?_ P4⟩
  ext x
  rcases x with x | x <;> rfl

end
end AEC
