/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section5.NamedWorkingScheme
public import LeanPool.AbstractElementaryCategoricity.Section5.PackageClauses

/-!
# Package transfer for `namedWorkingScheme` (Proposition 5.7)

If `W` is a working package and `T` lies above the naming threshold for the fixed list `c`,
then `namedWorkingScheme W X0 c T hT` is again a working package.

Threshold hypotheses: `#ι < μ0`, every level of `T` is `≥ μ0`, and every level of `T` is
infinite.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

namespace WorkingScheme

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- Saturation: named diagrams are `W`-diagrams of names followed by the further list. -/
theorem isSaturated_namedWorkingScheme
    (W : WorkingScheme K S) (hSat : IsSaturated W)
    {μ0 : Cardinal.{u}} {hμ0 : μ0 ∈ W.eligible} (X0 : W.Object μ0 hμ0)
    {ι : Type u} (c : ι → Occurrence K S (W.asSystem hμ0 X0))
    (T : Set Cardinal.{u}) (hT : EligibleSubclass W.eligible T)
    (hι : #ι < μ0) (hTail : ∀ μ ∈ T, μ0 ≤ μ) (hinf : ∀ μ ∈ T, aleph0 ≤ μ) :
    IsSaturated (namedWorkingScheme W X0 c T hT hι hTail hinf) where
  saturated := fun {μ ν} {hμ} {hν} {α β} X Y xs base ext hα hβ hext hEq => by
    have hμT : μ ∈ T := hμ
    have hιμ : #ι < μ := named_index_lt_of_tail hι hTail hμT
    let extW : (ι ⊕ α) ⊕ β → Occurrence K S Y.system := fun i =>
      match i with
      | Sum.inl (Sum.inl j) => Y.names j
      | Sum.inl (Sum.inr a) => ext (Sum.inl a)
      | Sum.inr b => ext (Sum.inr b)
    obtain ⟨Z0, f0, zs0, hf0, hzs0, hEqZ⟩ :=
      hSat.saturated (X := X.base) (Y := Y.base)
        (xs := Sum.elim X.names xs) (base := Sum.elim Y.names base) (ext := extW)
        (sum_mk_lt_of_lt (hinf μ hμT) hιμ hα) hβ
        (by
          rintro (j | a)
          · rfl
          · exact hext a) hEq
    let Z : NamedObject W X0 c μ (EligibleSubclass.mem_source hT hμT) :=
      ⟨Z0, fun j => zs0 (Sum.inl (Sum.inl j)), by
        have hpush : W.DiagramEq X.base Z0 X.names (fun j => zs0 (Sum.inl (Sum.inl j))) := by
          have h := W.diagram_preserved X.base Z0 f0 hf0 X.names hιμ hιμ
          have heq : (fun j => zs0 (Sum.inl (Sum.inl j))) =
              (fun j => f0.mapOcc (X.names j)) := by
            funext j; exact hzs0 (Sum.inl j)
          simpa [heq, SystemArrow.mapOcc] using h
        exact W.diagram_trans X0 X.base Z0 c X.names _ X.realizes hpush⟩
    let zs : α ⊕ β → Occurrence K S (W.asSystem (EligibleSubclass.mem_source hT hμT) Z0) :=
      fun i => match i with
        | Sum.inl a => zs0 (Sum.inl (Sum.inr a))
        | Sum.inr b => zs0 (Sum.inr b)
    refine ⟨Z, f0, zs, ⟨hf0, ?_⟩, ?_, ?_⟩
    · intro j
      change zs0 (Sum.inl (Sum.inl j)) =
          ⟨(X.names j).1, f0.onVertex (X.names j).1 (X.names j).2⟩
      have h := hzs0 (Sum.inl j)
      have occ_eq : Sum.elim X.names xs (Sum.inl j) = X.names j :=
        Sum.elim_inl X.names xs j
      rw [occ_eq] at h
      exact h
    · intro i
      change zs0 (Sum.inl (Sum.inr i)) =
          ⟨(xs i).1, f0.onVertex (xs i).1 (xs i).2⟩
      have h := hzs0 (Sum.inr i)
      have occ_eq : Sum.elim X.names xs (Sum.inr i) = xs i :=
        Sum.elim_inr X.names xs i
      rw [occ_eq] at h
      exact h
    · -- Reassociate `(ι ⊕ α) ⊕ β` back to `ι ⊕ (α ⊕ β)` for `NamedDiagramEq`.
      let e := sumAssocNamesLeft ι α β
      have h' :=
        (W.diagram_reindex Z0 Y.base e.symm zs0 extW).mp hEqZ
      have heqX : (fun b => zs0 (e b)) = Sum.elim Z.names zs := by
        funext b; cases b with
          | inl _ => rfl
          | inr ab => cases ab <;> rfl
      have heqY : (fun b => extW (e b)) = Sum.elim Y.names ext := by
        funext b; cases b with
          | inl _ => rfl
          | inr ab => cases ab <;> rfl
      have h'' : W.DiagramEq Z.base Y.base (Sum.elim Z.names zs) (Sum.elim Y.names ext) := by
        simpa [heqX, heqY] using h'
      exact h''

/-- Mixed downward: request names together with the given occurrences. -/
theorem hasMixedDownward_namedWorkingScheme
    (W : WorkingScheme K S) (hMix : HasMixedDownward W)
    {μ0 : Cardinal.{u}} {hμ0 : μ0 ∈ W.eligible} (X0 : W.Object μ0 hμ0)
    {ι : Type u} (c : ι → Occurrence K S (W.asSystem hμ0 X0))
    (T : Set Cardinal.{u}) (hT : EligibleSubclass W.eligible T)
    (hι : #ι < μ0) (hTail : ∀ μ ∈ T, μ0 ≤ μ) (hinf : ∀ μ ∈ T, aleph0 ≤ μ) :
    HasMixedDownward (namedWorkingScheme W X0 c T hT hι hTail hinf) where
  downward := fun {μ ν} hμ hν X γ occ hνμ hγ => by
    have hμT : μ ∈ T := hμ
    have hνT : ν ∈ T := hν
    have hιν : #ι < ν := named_index_lt_of_tail hι hTail hνT
    have hιμ : #ι < μ := named_index_lt_of_tail hι hTail hμT
    have hsum : #(ι ⊕ γ) ≤ ν := by
      rw [← add_def]
      exact Cardinal.add_le_of_le (hinf ν hνT) (le_of_lt hιν) hγ
    obtain ⟨Y0, f0, hf0, hocc⟩ :=
      hMix.downward (hμ := EligibleSubclass.mem_source hT hμT)
        (hν := EligibleSubclass.mem_source hT hνT) X.base (ι ⊕ γ)
        (Sum.elim X.names occ) hνμ hsum
    let hnamesY : ι → Occurrence K S (W.asSystem (EligibleSubclass.mem_source hT hνT) Y0) :=
      fun j => Classical.choose (hocc (Sum.inl j))
    have hnamesY_spec : ∀ j, X.names j = f0.mapOcc (hnamesY j) :=
      fun j => Classical.choose_spec (hocc (Sum.inl j))
    refine ⟨⟨Y0, hnamesY, ?_⟩, f0, ⟨hf0, fun j => hnamesY_spec j⟩, ?_⟩
    · have hpush : W.DiagramEq Y0 X.base hnamesY X.names := by
        have h := W.diagram_preserved Y0 X.base f0 hf0 hnamesY hιν hιμ
        have heq : X.names = (fun j => f0.mapOcc (hnamesY j)) := by
          funext j; exact hnamesY_spec j
        simpa [heq, SystemArrow.mapOcc] using h
      exact W.diagram_trans X0 X.base Y0 c X.names hnamesY X.realizes
        (W.diagram_symm Y0 X.base hnamesY X.names hpush)
    · intro i
      obtain ⟨y, hy⟩ := hocc (Sum.inr i)
      exact ⟨y, hy⟩

/-- Exhaustion transfer at one level (paper ℕ-chain form). Name preservation: the names are a
bounded list, hence appear in some stage of the covering chain; a double-name `diagram_iso` at that
stage identifies them. The base arrow is permitted by the underlying chain exhaustion. -/
theorem satisfiesExhaustion_namedWorkingScheme
    (W : WorkingScheme K S) (hEx : SatisfiesExhaustion W)
    {μ0 : Cardinal.{u}} {hμ0 : μ0 ∈ W.eligible} (X0 : W.Object μ0 hμ0)
    {ι : Type u} (c : ι → Occurrence K S (W.asSystem hμ0 X0))
    (T : Set Cardinal.{u}) (hT : EligibleSubclass W.eligible T)
    (hι : #ι < μ0) (hTail : ∀ μ ∈ T, μ0 ≤ μ) (hinf : ∀ μ ∈ T, aleph0 ≤ μ) :
    SatisfiesExhaustion (namedWorkingScheme W X0 c T hT hι hTail hinf) where
  exhaustion := fun {μ} {hμ} X Y f {α} xs hα hmono hcov hdiag => by
    have hμT : μ ∈ T := hμ
    have hιμ : #ι < μ := named_index_lt_of_tail hι hTail hμT
    classical
    have hn : PreservesNames X Y f := by
      intro j
      obtain ⟨n, i, hi⟩ := hcov (X.names j)
      have hb : #(ι ⊕ α n) < μ := by
        rw [mk_sum, lift_id, lift_id]
        exact add_lt_of_lt (hinf μ hμT) hιμ (hα n)
      obtain ⟨ψ, ⟨_, hψnames⟩, hψxs⟩ :=
        (namedDiagramEq_iff_iso X Y (xs n)
          (fun k => f.mapOcc (xs n k)) hb).mp (hdiag n)
      -- `hψnames`: Y.names = ψ '' X.names; `hψxs`: f agrees with ψ on `xs n`.
      have h1 : Y.names j = ψ.mapOcc (X.names j) := hψnames j
      have h2 : ψ.mapOcc (X.names j) = ψ.mapOcc (xs n i) := by rw [hi]
      have h3 : ψ.mapOcc (xs n i) = f.mapOcc (xs n i) := (hψxs i).symm
      have h4 : f.mapOcc (xs n i) = f.mapOcc (X.names j) := by rw [hi]
      exact h1.trans (h2.trans (h3.trans h4))
    refine ⟨?_, hn⟩
    refine hEx.exhaustion X.base Y.base f (α := α) xs hα hmono hcov ?_
    intro n
    exact NamedDiagramEq.diagramEq (hdiag n)

/-- Chain-union transfer for nonempty chains, using cocone naturality from `W`. -/
theorem hasChainUnions_namedWorkingScheme
    (W : WorkingScheme K S) (hU : HasChainUnions W)
    {μ0 : Cardinal.{u}} {hμ0 : μ0 ∈ W.eligible} (X0 : W.Object μ0 hμ0)
    {ι : Type u} (c : ι → Occurrence K S (W.asSystem hμ0 X0))
    (T : Set Cardinal.{u}) (hT : EligibleSubclass W.eligible T)
    (hι : #ι < μ0) (hTail : ∀ μ ∈ T, μ0 ≤ μ) (hinf : ∀ μ ∈ T, aleph0 ≤ μ) :
    HasChainUnions (namedWorkingScheme W X0 c T hT hι hTail hinf) where
  union := fun {μ} hμ index _ _inst obj le le_arrow hid hcomp hcov => by
    classical
    have hμT : μ ∈ T := hμ
    let hμW : μ ∈ W.eligible := EligibleSubclass.mem_source hT hμT
    obtain ⟨U0, incl0, hincl0, hnat, hcover, hub⟩ :=
      hU.union (hμ := hμW) (index := index) (obj := fun i => (obj i).base)
        (le := fun i j h => le i j h) (fun i j h => (le_arrow i j h).1) hid hcomp hcov
    obtain ⟨i0⟩ : Nonempty index := _inst
    let namesU : ι → Occurrence K S (W.asSystem hμW U0) :=
      fun j => (incl0 i0).mapOcc ((obj i0).names j)
    have hreal : W.DiagramEq X0 U0 c namesU :=
      W.diagram_trans X0 (obj i0).base U0 c (obj i0).names namesU (obj i0).realizes
        (W.diagram_preserved (obj i0).base U0 (incl0 i0) (hincl0 i0) (obj i0).names
          (named_index_lt_of_tail hι hTail hμT) (named_index_lt_of_tail hι hTail hμT))
    let U : NamedObject W X0 c μ hμW := ⟨U0, namesU, hreal⟩
    -- the names of a member pushed into the union, through a common upper member
    have hnames : ∀ i j, (incl0 i).mapOcc ((obj i).names j) = namesU j := by
      intro i j
      have key : ∀ a (h : a ≤ max i i0), (incl0 a).mapOcc ((obj a).names j) =
          (incl0 (max i i0)).mapOcc ((obj (max i i0)).names j) := by
        intro a h
        have hn := (le_arrow a (max i i0) h).2 j
        calc (incl0 a).mapOcc ((obj a).names j)
            = (SystemArrow.comp (le a (max i i0) h) (incl0 (max i i0))).mapOcc ((obj a).names j) :=
              (congrArg (fun f => f.mapOcc ((obj a).names j)) (hnat a (max i i0) h)).symm
          _ = (incl0 (max i i0)).mapOcc ((le a (max i i0) h).mapOcc ((obj a).names j)) :=
              SystemArrow.mapOcc_comp _ _ _
          _ = (incl0 (max i i0)).mapOcc ((obj (max i i0)).names j) :=
              congrArg (fun x => (incl0 (max i i0)).mapOcc x) hn.symm
      exact (key i (le_max_left _ _)).trans (key i0 (le_max_right _ _)).symm
    have hinclNamed : ∀ i, NamedPermitted (obj i) U (incl0 i) := by
      intro i
      refine ⟨hincl0 i, ?_⟩
      intro j
      exact (hnames i j).symm
    refine ⟨U, incl0, hinclNamed, ?_, hcover, ?_⟩
    · intro i j h
      exact hnat i j h
    · intro ν hν Z toZ htoZ hcocone hμν
      have hνT : ν ∈ T := hν
      let hνW : ν ∈ W.eligible := EligibleSubclass.mem_source hT hνT
      obtain ⟨toU, htoU, hfac⟩ :=
        hub hνW Z.base (fun i => toZ i) (fun i => (htoZ i).1) hcocone hμν
      refine ⟨toU, ⟨htoU, ?_⟩, hfac⟩
      intro j
      have hZ := (htoZ i0).2 j
      calc
        Z.names j = toU.mapOcc ((incl0 i0).mapOcc ((obj i0).names j)) := by
          rw [← SystemArrow.mapOcc_comp, hfac i0]; exact hZ
        _ = toU.mapOcc (namesU j) := rfl

/-- Working-package transfer (all clauses except the presentation clause of Definition 5.2(2))
for the named scheme of Proposition 5.7. -/
theorem isWorkingPackageCore_namedWorkingScheme
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W)
    {μ0 : Cardinal.{u}} {hμ0 : μ0 ∈ W.eligible} (X0 : W.Object μ0 hμ0)
    {ι : Type u} (c : ι → Occurrence K S (W.asSystem hμ0 X0))
    (T : Set Cardinal.{u}) (hT : EligibleSubclass W.eligible T)
    (hι : #ι < μ0) (hTail : ∀ μ ∈ T, μ0 ≤ μ) (hinf : ∀ μ ∈ T, aleph0 ≤ μ) :
    IsWorkingPackageCore (namedWorkingScheme W X0 c T hT hι hTail hinf) :=
  ⟨hasChainUnions_namedWorkingScheme W hpack.1 X0 c T hT hι hTail hinf,
    hasMixedDownward_namedWorkingScheme W hpack.2.1 X0 c T hT hι hTail hinf,
    isSaturated_namedWorkingScheme W hpack.2.2.1 X0 c T hT hι hTail hinf,
    satisfiesExhaustion_namedWorkingScheme W hpack.2.2.2.1 X0 c T hT hι hTail hinf⟩

end WorkingScheme

end
end AEC
