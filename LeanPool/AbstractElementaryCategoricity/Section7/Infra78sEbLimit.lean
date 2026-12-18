/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sElCocone
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sElGalois
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sElInv5

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the limit step of the recursion — the union of a chain of stages below a limit stage is a
  stage (unions of the pairs and of the bookkeeping sets, invariant (5) preserved)
- excerpt: aec.tex 2973-2975 "At limits use the working scheme's unions; Definition 7.7 preserves
  the marginal invariant. All these unions have size κ, since ρ^+ < κ."
- note: piece of `infra_78s_eb_matrix`; general-scheme counterpart of the single-model LimitStep /
  `infra_78_limSpec_exists`. The levels are drawn from an eligible subclass (unions and Definition
  7.7 at κ). Pre-decomposed (Dec 8) into `infra_78s_el_cocone` (the union pair),
  `infra_78s_el_galois` (the mark type) and `infra_78s_el_inv5` (invariant (5)); the union stage
  (R_∞ = ⋃ R_a, S_∞ = ⋃ S_a, |·| ≤ |k|·ρ = ρ) is assembled here sorry-free. Interpretation, not a
  repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- **The limit step.** -/
theorem infra_78s_eb_limit (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ ρ, μ ∈ T → κ ∈ T → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : TupleOver K S W hμ X) (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        (Finite p.idx ∨ (#p.idx ≤ θ ∧ General.ContinuityTiedAt p hκ)) → p.ν = μ →
        ∀ (seq : ApproximationSequence p) (k : (Order.succ ρ).ord.ToType), Order.IsSuccLimit k →
        ∀ C : General.StageChain78 W hμ hκ X p seq ρ {a // a < k},
          ∃ u, ∃ g : ∀ a, General.StageArr78 (C.st a) u, General.IsUnion78 C u g := by
  obtain ⟨T1, h1, HG⟩ := infra_78s_el_galois W hW T5 hT5
  obtain ⟨T2, h2, HI⟩ := infra_78s_el_inv5 W hW T5 hT5 Cl
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  intro μ κ ρ hμT hκT hμ hκ hμρ hρκ X p θ hθ hθμ hp hν seq k hk C
  classical
  have hμ0 : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hρ : ℵ₀ ≤ ρ := hμ0.trans hμρ.le
  have hμκ : μ < κ := hμρ.trans ((Order.lt_succ_of_not_isMax (not_isMax ρ)).trans hρκ)
  have hpμ : #p.idx < μ := by
    rcases hp with hfin | ⟨hle, -⟩
    · exact (Cardinal.lt_aleph0_of_finite _).trans_le hμ0
    · exact hle.trans_lt hθμ
  obtain ⟨Xu, Yu, lX, lY, ju, hlX, hlY, hju, hlXc, hlYc, hsq, hcX, hcY⟩ :=
    infra_78s_el_cocone hW hρ hρκ hk C
  obtain ⟨a0⟩ : Nonempty {a // a < k} := by
    obtain ⟨a, ha⟩ := not_isMin_iff.1 hk.not_isMin
    exact ⟨⟨a, ha⟩⟩
  have eY : ∀ a b (h : a ≤ b) y, (lY a).mapOcc y = (lY b).mapOcc ((C.arr a b h).fY.mapOcc y) :=
    fun a b h y => by rw [← hlYc a b h]; rfl
  have hιc : ∀ a, SystemArrow.comp (C.st a).ι (lX a) = SystemArrow.comp (C.st a0).ι (lX a0) := by
    intro a
    have h1 : ∀ c (h : c ≤ max a a0), SystemArrow.comp (C.st c).ι (lX c) =
        SystemArrow.comp (C.st (max a a0)).ι (lX (max a a0)) := by
      intro c h
      rw [← hlXc c _ h, ← SystemArrow.comp_assoc, (C.arr c _ h).ι_comp]
    rw [h1 a (le_max_left _ _), h1 a0 (le_max_right _ _)]
  have hbc : ∀ a x, (lY a).mapOcc ((C.st a).b x) = (lY a0).mapOcc ((C.st a0).b x) := by
    intro a x
    have h1 : ∀ c (h : c ≤ max a a0), (lY c).mapOcc ((C.st c).b x) =
        (lY (max a a0)).mapOcc ((C.st (max a a0)).b x) := by
      intro c h
      rw [eY c _ h, ← (C.arr c _ h).b_comp]
    rw [h1 a (le_max_left _ _), h1 a0 (le_max_right _ _)]
  -- "All these unions have size κ, since ρ^+ < κ"; the bookkeeping unions have size ≤ |k|·ρ = ρ
  have hkc : #{a // a < k} ≤ ρ := by
    have h := Cardinal.mk_Iio_lt k (by rw [mk_ord_toType, Ordinal.type_toType])
    rw [mk_ord_toType] at h
    exact Order.lt_succ_iff.1 h
  let R : Set (Occurrence K S (W.asSystem hκ Xu)) := ⋃ a, (lX a).mapOcc '' (C.st a).R
  let Sb : Set (Occurrence K S (W.asSystem hκ Yu)) := ⋃ a, (lY a).mapOcc '' (C.st a).Sb
  have hRc : #R ≤ ρ := (Cardinal.mk_iUnion_le _).trans (Cardinal.mul_le_of_le hρ hkc
    (ciSup_le' fun a => Cardinal.mk_image_le.trans (C.st a).R_card))
  have hSc : #Sb ≤ ρ := (Cardinal.mk_iUnion_le _).trans (Cardinal.mul_le_of_le hρ hkc
    (ciSup_le' fun a => Cardinal.mk_image_le.trans (C.st a).S_card))
  let u : General.Stage78 W hμ hκ X p seq ρ :=
    { Xo := Xu
      Yo := Yu
      j := ju
      j_arrow := hju
      ι := SystemArrow.comp (C.st a0).ι (lX a0)
      ι_arrow := W.comp _ _ (C.st a0).ι_arrow (hlX a0)
      b := (lY a0).mapOcc ∘ (C.st a0).b
      R := R
      Sb := Sb
      R_card := hRc
      S_card := hSc
      R_sub_S := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨a, y, hy, rfl⟩ := Set.mem_iUnion.1 hx
        refine Set.mem_iUnion.2 ⟨a, (C.st a).j.mapOcc y, (C.st a).R_sub_S ⟨y, hy, rfl⟩, ?_⟩
        change (SystemArrow.comp (C.st a).j (lY a)).mapOcc y = _
        rw [hsq]; rfl
      anchors := fun x i => Set.mem_iUnion.2 ⟨a0, _, (C.st a0).anchors x i, rfl⟩
      b_mem := fun x => Set.mem_iUnion.2 ⟨a0, _, (C.st a0).b_mem x, rfl⟩
      mark_type := HG μ κ hμT.1 hκT.1 hμκ hμ hκ p hν hpμ (C.st a0).ι (C.st a0).ι_arrow
        (C.st a0).j (C.st a0).j_arrow (C.st a0).b (lX a0) (hlX a0) (lY a0) (hlY a0) ju hju (hsq a0)
        (C.st a0).mark_type
      inv5 := HI μ κ ρ hμT.2 hκT.2 hμ hκ hμρ hρκ X p θ hθ hθμ hp hν seq k hk C Xu Yu lX lY ju
        hlX hlY hju hlXc hlYc hsq hcX a0 }
  let g : ∀ a, General.StageArr78 (C.st a) u := fun a =>
    { fX := lX a
      fY := lY a
      hfX := hlX a
      hfY := hlY a
      sq := (hsq a).symm
      ι_comp := hιc a
      b_comp := fun x => (hbc a x).symm
      R_mono := fun x hx => Set.mem_iUnion.2 ⟨a, hx⟩
      S_mono := fun x hx => Set.mem_iUnion.2 ⟨a, hx⟩ }
  refine ⟨u, g, hlXc, hlYc, hcX, hcY, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨a, y, hy, rfl⟩ := Set.mem_iUnion.1 hx
    exact ⟨a, y, hy, rfl⟩
  · obtain ⟨a, y, hy, rfl⟩ := Set.mem_iUnion.1 hx
    exact ⟨a, y, hy, rfl⟩

end
end AEC
