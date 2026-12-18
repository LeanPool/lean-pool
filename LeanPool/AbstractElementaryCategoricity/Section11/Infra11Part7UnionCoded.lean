/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.GLPreScheme
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5UnionPieces
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5UnionSystem
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5UnionUpper

/-! # Infra11 part7 union coded -/

/-
- result: Proposition 11.7, coding coherent chain unions
- source: source/openai-tex/build/sections/11-geometric-systems.tex:390-395
- excerpt: "The structural conditions are Lemma 11.5."
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- Convert a pointed geometric isomorphism to a Definition 11.1 arrow. -/
def GeometricArrow.toPointedMap {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    {n : ℕ} {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D}
    (f : GeometricArrow K X Y) (hf : f.IsPointed PX PY) : PointedSystemMap PX PY where
  onVertex := f.onVertex
  onVertex_strong := f.onVertex_strong
  comm := f.comm
  pointed := hf
  extends_witness := ⟨X.piece, Y.piece, PX.piece_witnessing, PY.piece_witnessing,
    f.extends_piece⟩

/-- A chain with a coherent family of witnessing partitions has a coded union object.

The coherence of the witnessing partitions is explicit: `PointedSystemMap` only asserts that
some witnessing partition extends for each arrow, and does not provide a globally compatible
choice by itself. -/
theorem GLPreScheme.exists_coded_union
    {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {D : MinimalData K}
    {n : ℕ} {L : Set (Finset (Fin n))} (P : GLPreScheme D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) (hL : Admissible n L)
    {μ : Cardinal.{u}}
    (hμ : μ ∈ P.eligible) (hμ0 : D.lam0 ≤ μ)
    (I : Type u) [LinearOrder I] [Nonempty I]
    (obj : I → P.Object μ hμ)
    (f : ∀ {i j : I}, i ≤ j → PointedSystemMap (P.point hμ (obj i)) (P.point hμ (obj j)))
    (hf : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) t,
      (f (hij.trans hjk)).onVertex t =
        ((f hjk).onVertex t).comp ((f hij).onVertex t))
    (hsize : #I ≤ μ ∨ ∀ t, ∃ A : Set (Σ i, ((P.face hμ (obj i)).vertex t).carrier),
      #A ≤ μ ∧ ∀ i (x : ((P.face hμ (obj i)).vertex t).carrier),
        ∃ p, p ∈ A ∧ ∃ (k : I) (hik : i ≤ k) (hpk : p.1 ≤ k),
          (f hik).onVertex t x = (f hpk).onVertex t p.2)
    (R : ∀ i s, s ∈ L → Set ((P.face hμ (obj i)).vertex s).carrier)
    (hR : ∀ i, (P.face hμ (obj i)).IsWitnessingPartition (R i))
    (hRf : ∀ {i j : I} (hij : i ≤ j) s (hs : s ∈ L),
      (f hij).onVertex s '' R i s hs ⊆ R j s hs) :
    ∃ U : P.Object μ hμ,
      ∃ incl : (i : I) →
        SystemArrow K (glShape n) (P.asSystem hμ (obj i)) (P.asSystem hμ U),
        (∀ i, P.permitted (obj i) U (incl i)) ∧
        (∀ i j (h : i ≤ j), SystemArrow.comp
          (f h).toSystemArrow (incl j) = incl i) ∧
        (∀ v (x : ((P.asSystem hμ U).obj v).carrier),
          ∃ i y, (incl i).onVertex v y = x) ∧
        ∀ {ν : Cardinal.{u}} (hν : ν ∈ P.eligible) (Z : P.Object ν hν)
          (toZ : ∀ i, PointedSystemMap (P.point hμ (obj i)) (P.point hν Z)),
          (∀ {i j : I} (hij : i ≤ j) t,
            ((toZ j).onVertex t).comp ((f hij).onVertex t) = (toZ i).onVertex t) →
          μ ≤ ν →
          ∃ toU : PointedSystemMap (P.point hμ U) (P.point hν Z),
            ∀ i t, (toU.onVertex t).comp
              ((incl i).onVertex (⟨t⟩ : (glShape n).Vertex)) =
              (toZ i).onVertex t := by
  classical
  let X : I → GeometricSystem K n L := fun i => P.face hμ (obj i)
  let PX : ∀ i, (X i).IsPointed D := fun i => P.point hμ (obj i)
  obtain ⟨V, PV, g, hV, hgcocone, hcover, hpiece⟩ :=
    infra_11_5_union_system K D hD hls0 hL μ hμ0 I X PX
      (fun i => P.uniform hμ (obj i)) (fun {i j} hij => f hij) hf hsize R hR hRf
  obtain ⟨U, φ, hφ, hbij, hpieces⟩ := P.realize μ hμ V PV hV
  let φm : PointedSystemMap PV (P.point hμ U) := φ.toPointedMap hφ
  have hcomp : ∀ i, ∃ q : PointedSystemMap (PX i) (P.point hμ U),
      ∀ t, q.onVertex t = (φ.onVertex t).comp ((g i).onVertex t) := by
    intro i
    exact P.composition μ hμ (X i) V (P.face hμ U) (PX i) PV (P.point hμ U)
      (P.uniform hμ (obj i)) (g i) φm
  choose q hq using hcomp
  choose incl hincl hinclMap using fun i => P.arrow_exists (q i)
  refine ⟨U, incl, hincl, ?_, ?_, ?_⟩
  · intro i j hij
    apply SystemArrow.ext
    intro v
    cases v with
    | up t =>
      ext x
      change (incl j).onVertex ⟨t⟩ ((f hij).onVertex t x) =
        (incl i).onVertex ⟨t⟩ x
      rw [hinclMap j t, hinclMap i t]
      change (q j).onVertex t ((f hij).onVertex t x) = (q i).onVertex t x
      rw [hq j, hq i]
      exact congrArg (φ.onVertex t) (DFunLike.congr_fun (hgcocone hij t) x)
  · intro v x
    cases v with
    | up t =>
      let e := Equiv.ofBijective (φ.onVertex t) (hbij t)
      obtain ⟨i, y, hy⟩ := hcover t (e.symm x)
      refine ⟨i, y, ?_⟩
      have he : (φ.onVertex t) ((g i).onVertex t y) = x := by
        rw [hy]
        change e (e.symm x) = x
        exact e.apply_symm_apply x
      change (incl i).onVertex ⟨t⟩ y = x
      rw [hinclMap i t, hq i]
      exact he
  · intro ν hν Z toZ htoZ hμν
    let Y := P.face hν Z
    let PY : Y.IsPointed D := P.point hν Z
    have hupper :
        ∃ v : PointedSystemMap PV PY, ∀ i t,
          (v.onVertex t).comp ((g i).onVertex t) = (toZ i).onVertex t :=
        infra_11_5_union_upper K D hD hls0 hL μ hμ0 I
          X PX (fun i => P.uniform hμ (obj i)) (fun {i j} hij => f hij) hf R hR hRf
        V PV g hV hgcocone hcover hpiece ν hμν Y PY (P.uniform hν Z) toZ htoZ
    obtain ⟨v, hv⟩ := hupper
    obtain ⟨ψ, hψbij, hψpieces, hψφ, hφψ⟩ :=
      φ.exists_inverse hbij hpieces
    have hψ := GeometricArrow.isPointed_of_leftInverse hφ hψφ
    obtain ⟨toU, htoU⟩ :=
      PointedSystemMap.exists_iso_comp ψ hψ hψbij hψpieces v
    refine ⟨toU, ?_⟩
    intro i t
    ext x
    change (toU.onVertex t)
      ((incl i).onVertex (⟨t⟩ : (glShape n).Vertex) x) =
      (toZ i).onVertex t x
    rw [hinclMap i t, hq i, htoU]
    change (v.onVertex t) ((ψ.onVertex t) ((φ.onVertex t) ((g i).onVertex t x))) =
      (toZ i).onVertex t x
    rw [hψφ t ((g i).onVertex t x)]
    exact DFunLike.congr_fun (hv i t) x


/-- The chain-union clause under its total-cardinality hypothesis: a bounded set of representatives
at every vertex, rather than a bound on the number of chain stages. -/
theorem GLPreScheme.chain_union_of_cover
    {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {D : MinimalData K}
    {n : ℕ} {L : Set (Finset (Fin n))} (P : GLPreScheme D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) (hL : Admissible n L)
    {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible) (hμ0 : D.lam0 ≤ μ)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (obj : I → P.Object μ hμ)
    (f : ∀ {i j : I}, i ≤ j → PointedSystemMap (P.point hμ (obj i)) (P.point hμ (obj j)))
    (hf : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) t,
      (f (hij.trans hjk)).onVertex t =
        ((f hjk).onVertex t).comp ((f hij).onVertex t))
    (hcover : ∀ t, ∃ A : Set (Σ i, ((P.face hμ (obj i)).vertex t).carrier), #A ≤ μ ∧
      ∀ i (x : ((P.face hμ (obj i)).vertex t).carrier), ∃ p, p ∈ A ∧
        ∃ (k : I) (hik : i ≤ k) (hpk : p.1 ≤ k),
          (f hik).onVertex t x = (f hpk).onVertex t p.2) :
    ∃ U : P.Object μ hμ,
      ∃ incl : (i : I) →
        SystemArrow K (glShape n) (P.asSystem hμ (obj i)) (P.asSystem hμ U),
        (∀ i, P.permitted (obj i) U (incl i)) ∧
        (∀ i j (h : i ≤ j), SystemArrow.comp
          (f h).toSystemArrow (incl j) = incl i) ∧
        (∀ v (x : ((P.asSystem hμ U).obj v).carrier),
          ∃ i y, (incl i).onVertex v y = x) ∧
        ∀ {ν : Cardinal.{u}} (hν : ν ∈ P.eligible) (Z : P.Object ν hν)
          (toZ : ∀ i, PointedSystemMap (P.point hμ (obj i)) (P.point hν Z)),
          (∀ {i j : I} (hij : i ≤ j) t,
            ((toZ j).onVertex t).comp ((f hij).onVertex t) = (toZ i).onVertex t) →
          μ ≤ ν →
          ∃ toU : PointedSystemMap (P.point hμ U) (P.point hν Z),
            ∀ i t, (toU.onVertex t).comp
              ((incl i).onVertex (⟨t⟩ : (glShape n).Vertex)) =
              (toZ i).onVertex t := by
  let X : I → GeometricSystem K n L := fun i => P.face hμ (obj i)
  let PX : ∀ i, (X i).IsPointed D := fun i => P.point hμ (obj i)
  obtain ⟨R, hR, hRf⟩ := infra_11_5_union_pieces K D hD hls0 hL μ hμ0 I X PX
    (fun i => P.uniform hμ (obj i)) f hf
  exact P.exists_coded_union hD hls0 hL hμ hμ0 I obj f hf (Or.inr hcover) R hR hRf

/-- The chain-union construction with the system-arrow interface used by Definition 5.2.
This is stated for well-founded index orders; the package clause itself has no such restriction. -/
theorem GLPreScheme.chain_union_arrows_of_cover
    {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {D : MinimalData K}
    {n : ℕ} {L : Set (Finset (Fin n))} (P : GLPreScheme D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) (hL : Admissible n L)
    {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible) (hμ0 : D.lam0 ≤ μ)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (obj : I → P.Object μ hμ)
    (le : ∀ i j, i ≤ j →
      SystemArrow K (glShape n) (P.asSystem hμ (obj i)) (P.asSystem hμ (obj j)))
    (hle : ∀ i j h, P.permitted (obj i) (obj j) (le i j h))
    (_hrefl : ∀ i, le i i le_rfl = SystemArrow.refl _)
    (htrans : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
      SystemArrow.comp (le i j hij) (le j k hjk) = le i k (hij.trans hjk))
    (hcover : ∀ v, ∃ A : Set (Σ i, ((P.asSystem hμ (obj i)).obj v).carrier),
      #A ≤ μ ∧ ∀ i (x : ((P.asSystem hμ (obj i)).obj v).carrier),
        ∃ p, p ∈ A ∧ ∃ (k : I) (hik : i ≤ k) (hpk : p.1 ≤ k),
          (le i k hik).onVertex v x = (le p.1 k hpk).onVertex v p.2) :
    ∃ U : P.Object μ hμ,
      ∃ incl : (i : I) →
        SystemArrow K (glShape n) (P.asSystem hμ (obj i)) (P.asSystem hμ U),
        (∀ i, P.permitted (obj i) U (incl i)) ∧
        (∀ i j (h : i ≤ j), SystemArrow.comp (le i j h) (incl j) = incl i) ∧
        (∀ v (x : ((P.asSystem hμ U).obj v).carrier),
          ∃ i y, (incl i).onVertex v y = x) ∧
        ∀ {ν : Cardinal.{u}} (hν : ν ∈ P.eligible) (Z : P.Object ν hν)
          (toZ : (i : I) →
            SystemArrow K (glShape n) (P.asSystem hμ (obj i)) (P.asSystem hν Z)),
          (∀ i, P.permitted (obj i) Z (toZ i)) →
          (∀ i j (h : i ≤ j), SystemArrow.comp (le i j h) (toZ j) = toZ i) →
          μ ≤ ν →
          ∃ toU : SystemArrow K (glShape n) (P.asSystem hμ U) (P.asSystem hν Z),
            P.permitted U Z toU ∧
            ∀ i, SystemArrow.comp (incl i) toU = toZ i := by
  classical
  let permittedMaps {i j : I} (h : i ≤ j) :=
    (P.permitted_iff (obj i) (obj j) (le i j h)).mp (hle i j h)
  let f {i j : I} (h : i ≤ j) : PointedSystemMap (P.point hμ (obj i)) (P.point hμ (obj j)) :=
    Classical.choose (permittedMaps h)
  have hf_arrow {i j : I} (h : i ≤ j) t :
      (f h).onVertex t = (le i j h).onVertex ⟨t⟩ :=
    Classical.choose_spec (permittedMaps h) t
  have hf {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) t :
      (f (hij.trans hjk)).onVertex t =
        ((f hjk).onVertex t).comp ((f hij).onVertex t) := by
    ext x
    rw [hf_arrow (hij.trans hjk) t, hf_arrow hjk t, hf_arrow hij t]
    exact congrArg (fun a => (a.onVertex ⟨t⟩) x) (htrans i j k hij hjk).symm
  have hcover' : ∀ t, ∃ A : Set (Σ i, ((P.face hμ (obj i)).vertex t).carrier),
      #A ≤ μ ∧ ∀ i (x : ((P.face hμ (obj i)).vertex t).carrier),
        ∃ p, p ∈ A ∧ ∃ (k : I) (hik : i ≤ k) (hpk : p.1 ≤ k),
          (f hik).onVertex t x = (f hpk).onVertex t p.2 := by
    intro t
    obtain ⟨A, hA, hAcover⟩ := hcover ⟨t⟩
    refine ⟨A, hA, ?_⟩
    intro i x
    obtain ⟨p, hp, k, hik, hpk, heq⟩ := hAcover i x
    refine ⟨p, hp, k, hik, hpk, ?_⟩
    rw [hf_arrow hik t, hf_arrow hpk t]
    exact heq
  obtain ⟨U, incl, hincl, hcone, hjoint, hfactor⟩ :=
    P.chain_union_of_cover hD hls0 hL hμ hμ0 I obj f hf hcover'
  refine ⟨U, incl, hincl, ?_, hjoint, ?_⟩
  · intro i j h
    apply SystemArrow.ext
    intro v
    cases v with
    | up t =>
      ext x
      have hc := congrArg (fun a => (a.onVertex ⟨t⟩) x) (hcone i j h)
      change (incl j).onVertex ⟨t⟩ ((f h).onVertex t x) =
        (incl i).onVertex ⟨t⟩ x at hc
      rw [congrArg (fun g => g x) (hf_arrow h t)] at hc
      exact hc
  · intro ν hν Z toZ htoZ hcompat hμν
    let g (i : I) : PointedSystemMap (P.point hμ (obj i)) (P.point hν Z) :=
      Classical.choose ((P.permitted_iff (obj i) Z (toZ i)).mp (htoZ i))
    have hg_arrow (i : I) t :
        (g i).onVertex t = (toZ i).onVertex ⟨t⟩ :=
      Classical.choose_spec ((P.permitted_iff (obj i) Z (toZ i)).mp (htoZ i)) t
    have hgcompat {i j : I} (h : i ≤ j) t :
        ((g j).onVertex t).comp ((f h).onVertex t) = (g i).onVertex t := by
      ext x
      rw [hg_arrow j t, hf_arrow h t, hg_arrow i t]
      exact congrArg (fun a => (a.onVertex ⟨t⟩) x) (hcompat i j h)
    obtain ⟨u, hu⟩ := hfactor hν Z g hgcompat hμν
    obtain ⟨toU, htoU, htoUmap⟩ := P.arrow_exists u
    refine ⟨toU, htoU, ?_⟩
    intro i
    apply SystemArrow.ext
    intro v
    cases v with
    | up t =>
      ext x
      have h := DFunLike.congr_fun (hu i t) x
      change toU.onVertex ⟨t⟩ ((incl i).onVertex ⟨t⟩ x) =
        (toZ i).onVertex ⟨t⟩ x
      rw [htoUmap t, ← hg_arrow i t]
      change u.onVertex t ((incl i).onVertex ⟨t⟩ x) = (g i).onVertex t x
      exact h

end
end AEC
