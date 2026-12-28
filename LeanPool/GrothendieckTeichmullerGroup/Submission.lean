/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.GrothendieckTeichmullerGroup.PureBraid
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open LeanPool.GrothendieckTeichmullerGroup
open scoped commutatorElement

public theorem problem_IsFreeProfinite.mem_of_conj_mem :
    ∀ {π : Type*} [Group π] [TopologicalSpace π] [IsTopologicalGroup π]
      [CompactSpace π] [TotallyDisconnectedSpace π] {I : Type*} {b : I → π},
      IsFreeProfinite b → ∀ (i : I) {g c : π}, c ≠ 1 → c ∈ closedZpowers (b i) →
        g * c * g⁻¹ ∈ closedZpowers (b i) → g ∈ closedZpowers (b i) :=
  IsFreeProfinite.mem_of_conj_mem

public theorem problem_IsFreeProfinite.centralizer_eq_bot_of_isOpen :
    ∀ {π : Type*} [Group π] [TopologicalSpace π] [IsTopologicalGroup π]
      [CompactSpace π] [TotallyDisconnectedSpace π] {I : Type*} {b : I → π}
      [Nontrivial I], IsFreeProfinite b → ∀ U : Subgroup π, IsOpen (U : Set π) →
        Subgroup.centralizer (U : Set π) = ⊥ :=
  IsFreeProfinite.centralizer_eq_bot_of_isOpen

public theorem problem_IsFreeProfinite.eq_one_of_isOfFinOrder :
    ∀ {π : Type*} [Group π] [TopologicalSpace π] [IsTopologicalGroup π]
      [CompactSpace π] [TotallyDisconnectedSpace π] {I : Type*} {b : I → π},
      IsFreeProfinite b → ∀ {z : π}, IsOfFinOrder z → z = 1 :=
  IsFreeProfinite.eq_one_of_isOfFinOrder

public theorem problem_bijective_gtHom :
    ∀ {π : Type*} [Group π] [TopologicalSpace π] [IsTopologicalGroup π]
      [CompactSpace π] [TotallyDisconnectedSpace π] {x y : π}
      (hb : IsFreeProfinite ![x, y]) (l : ZHatˣ) {m : ZHat}, (l : ZHat) = 2 * m + 1 →
      ∀ {f : π}, RelI hb f → RelII hb m f → Function.Bijective (gtHom hb (l : ZHat) f) :=
  bijective_gtHom

public theorem problem_not_surjective_gtHom :
    ∀ {π : Type*} [Group π] [TopologicalSpace π] [IsTopologicalGroup π]
      [CompactSpace π] [TotallyDisconnectedSpace π] {x y : π}
      (hb : IsFreeProfinite ![x, y]),
      ⁅y, x⁆ ∈ commutator π ∧ RelI hb ⁅y, x⁆ ∧ ¬ Function.Surjective (gtHom hb 1 ⁅y, x⁆) :=
  not_surjective_gtHom

public theorem problem_GTPair.toMulAut_injective :
    ∀ {π : Type*} [Group π] [TopologicalSpace π] [IsTopologicalGroup π]
      [CompactSpace π] [TotallyDisconnectedSpace π] {x y : π}
      (hb : IsFreeProfinite ![x, y]), Function.Injective (GTPair.toMulAut (hb := hb)) :=
  GTPair.toMulAut_injective

public theorem problem_exists_endo :
    ∀ {π : Type} [Group π] [TopologicalSpace π] [IsTopologicalGroup π]
      [CompactSpace π] [TotallyDisconnectedSpace π] {x y : π}
      {hb : IsFreeProfinite ![x, y]} (p : GTPair hb), RelIII hb M05Hat.s p.f →
      ∃ (c : ZMod 5 → M05Hat) (Φ : M05Hat →ₜ* M05Hat), c 0 = 1 ∧
        (∀ i, c (i + 2) = c i * adj hb M05Hat.s p.f (i + 2)) ∧
        (∀ i, Φ (M05Hat.s i) = deform M05Hat.s (p.l : ZHat) c i) ∧ Function.Bijective Φ :=
  exists_endo

public theorem problem_relIII_mul_iff :
    ∀ {π : Type} [Group π] [TopologicalSpace π] [IsTopologicalGroup π]
      [CompactSpace π] [TotallyDisconnectedSpace π] {x y : π}
      {hb : IsFreeProfinite ![x, y]} (p q : GTPair hb), RelIII hb M05Hat.s p.f →
      (RelIII hb M05Hat.s (p * q).f ↔ RelIII hb M05Hat.s q.f) :=
  relIII_mul_iff

public theorem problem_mem_profiniteGT_iff_pure :
    ∀ {π : Type} [Group π] [TopologicalSpace π] [IsTopologicalGroup π]
      [CompactSpace π] [TotallyDisconnectedSpace π] {x y : π}
      {hb : IsFreeProfinite ![x, y]} {p : GTPair hb}, p ∈ profiniteGT hb ↔ RelIIIPure hb p.f :=
  mem_profiniteGT_iff_pure

public theorem problem_relI_of_relIIIPure :
    ∀ {π : Type} [Group π] [TopologicalSpace π] [IsTopologicalGroup π]
      [CompactSpace π] [TotallyDisconnectedSpace π] {x y : π}
      {hb : IsFreeProfinite ![x, y]} {f : π}, f ∈ (commutator π).topologicalClosure →
      RelIIIPure hb f → RelI hb f :=
  relI_of_relIIIPure

public theorem problem_relIIIBraid_iff :
    ∀ {π : Type} [Group π] [TopologicalSpace π] [IsTopologicalGroup π]
      [CompactSpace π] [TotallyDisconnectedSpace π] {x y : π}
      {hb : IsFreeProfinite ![x, y]} {f : π}, f ∈ (commutator π).topologicalClosure →
      (RelIIIBraid hb f ↔ RelIIIPure hb f) :=
  relIIIBraid_iff

public theorem problem_exists_mem_profiniteGT :
    ∀ {π : Type} [Group π] [TopologicalSpace π] [IsTopologicalGroup π]
      [CompactSpace π] [TotallyDisconnectedSpace π] {x y : π}
      {hb : IsFreeProfinite ![x, y]} (l : ZHatˣ) {f : π}, f ∈ (commutator π).topologicalClosure →
      (∃ m : ZHat, (l : ZHat) = 2 * m + 1 ∧ RelII hb m f) → (RelIIIPure hb f ∨ RelIIIBraid hb f) →
        ∃ p ∈ profiniteGT hb, p.l = l ∧ p.f = f :=
  exists_mem_profiniteGT
