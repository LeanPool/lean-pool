/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.ThomDirectSumRepresentative

/-!
# Direct and iterated Thom symbol comparison

The actual exterior parity comparisons preserve the original tensor maps.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle.ContinuousHermitianMetric

open Bundle
open scoped TensorProduct unitInterval

attribute [local instance] sumTopology isFiniteRank_sum tensorTopology isFiniteRank_tensor
  exteriorTopology exteriorParityTopology isFiniteRank_exteriorParity isFiniteRank_pullback
  t2Space_totalSpace locallyCompactSpace_totalSpace

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
  {F : X → Type*} [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]

omit [LocallyCompactSpace X] [T2Space X] in
/-- The tensor sum with canonical exterior-parity topology has locally finite rank. -/
theorem isFiniteRank_exteriorTensorSum (A B : X → Type*)
    [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)]
    [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [TopologicalSpace (TotalSpace Unit A)] [IsFiniteRank A]
    [TopologicalSpace (TotalSpace Unit B)] [IsFiniteRank B] :
    let P (i : ZMod 2) (x : X) : Type _ :=
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (F x)) i
    letI := exteriorTensorSumTopology A B F
    IsFiniteRank (fun x ↦ (A x ⊗[ℂ] P 0 x) × (B x ⊗[ℂ] P 1 x)) := by
  intro P
  let (i : ZMod 2) : TopologicalSpace (TotalSpace Unit (P i)) :=
    exteriorParityTopology (E := F) i
  let (i : ZMod 2) : IsFiniteRank (P i) := isFiniteRank_exteriorParity (E := F) i
  let : IsFiniteRank (fun x ↦ A x ⊗[ℂ] P 0 x) := isFiniteRank_tensor (E := A) (F := P 0)
  let : IsFiniteRank (fun x ↦ B x ⊗[ℂ] P 1 x) := isFiniteRank_tensor (E := B) (F := P 1)
  exact isFiniteRank_sum (E := fun x ↦ A x ⊗[ℂ] P 0 x) (F := fun x ↦ B x ⊗[ℂ] P 1 x)

/-- Native parity comparisons intertwine the direct and iterated Thom symbols. -/
def SupportedThomSumComparison (hE : ContinuousHermitianMetric E)
    (hF : ContinuousHermitianMetric F) (a : SupportBundleTriple X) (ρ : C(X, I)) : Prop :=
    letI : ∀ x, NormedAddCommGroup (E x) := fun x ↦ (hE.toCore x).toNormedAddCommGroup
    letI : ∀ x, InnerProductSpace ℂ (E x) := fun x ↦
      InnerProductSpace.ofCore (hE.toCore x).toCore
    letI : ∀ x, NormedAddCommGroup (F x) := fun x ↦ (hF.toCore x).toNormedAddCommGroup
    letI : ∀ x, InnerProductSpace ℂ (F x) := fun x ↦
      InnerProductSpace.ofCore (hF.toCore x).toCore
    letI : ∀ x, NormedAddCommGroup ((E ×ᵇ F) x) :=
      fun x ↦ ((hE.sum hF).toCore x).toNormedAddCommGroup
    letI : ∀ x, SeminormedAddCommGroup ((E ×ᵇ F) x) :=
      fun x ↦ ((hE.sum hF).toCore x).toNormedAddCommGroup.toSeminormedAddCommGroup
    letI : ∀ x, InnerProductSpace ℂ ((E ×ᵇ F) x) := fun x ↦
      InnerProductSpace.ofCore ((hE.sum hF).toCore x).toCore
    let Y := TotalSpace Unit E
    let p : C(Y, X) := ⟨π Unit E, continuous_proj⟩
    let Fp := p *ᵖ F
    letI : IsFiniteRank Fp := isFiniteRank_pullback p
    let Z := TotalSpace Unit Fp
    let q : C(Z, Y) := ⟨π Unit Fp, continuous_proj⟩
    let s := sumTotalPullbackHomeomorph (E := E) (F := F)
    let r : C(Z, TotalSpace Unit (E ×ᵇ F)) := ⟨s.symm, s.symm.continuous⟩
    let P (i : ZMod 2) : X → Type _ := fun x ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) i
    let Qp (i : ZMod 2) : Y → Type _ :=
      p *ᵖ (fun x ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (F x)) i)
    let S (i : ZMod 2) : X → Type _ := fun x ↦
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ ((E ×ᵇ F) x)) i
    let A := fun x ↦ (a.source.Fiber x ⊗[ℂ] P 0 x) × (a.target.Fiber x ⊗[ℂ] P 1 x)
    let B := fun x ↦ (a.target.Fiber x ⊗[ℂ] P 0 x) × (a.source.Fiber x ⊗[ℂ] P 1 x)
    let D (y : Y) : (p *ᵖ A) y →ₗ[ℂ] (p *ᵖ B) y :=
      thomTensorSymbol (a.datum.cutoffLinearMap ρ y.proj)
        (a.datum.inverse.cutoffLinearMap ρ y.proj) y.snd
    let G (y : Y) : (p *ᵖ B) y →ₗ[ℂ] (p *ᵖ A) y :=
      thomTensorSymbolReverse (a.datum.cutoffLinearMap ρ y.proj)
        (a.datum.inverse.cutoffLinearMap ρ y.proj) y.snd
    let C₀ := fun x ↦ (a.source.Fiber x ⊗[ℂ] S 0 x) × (a.target.Fiber x ⊗[ℂ] S 1 x)
    let C₁ := fun x ↦ (a.target.Fiber x ⊗[ℂ] S 0 x) × (a.source.Fiber x ⊗[ℂ] S 1 x)
    let pS : C(TotalSpace Unit (E ×ᵇ F), X) := ⟨π Unit _, continuous_proj⟩
    let J₀ := fun y : Y ↦ ((p *ᵖ A) y ⊗[ℂ] Qp 0 y) × ((p *ᵖ B) y ⊗[ℂ] Qp 1 y)
    let J₁ := fun y : Y ↦ ((p *ᵖ B) y ⊗[ℂ] Qp 0 y) × ((p *ᵖ A) y ⊗[ℂ] Qp 1 y)
    let finalSymbol (z : Z) : J₀ (q z) →ₗ[ℂ] J₁ (q z) :=
      thomTensorSymbol (F := (p *ᵖ A) z.proj) (G := (p *ᵖ B) z.proj)
        (V := F (p z.proj)) (D z.proj) (-G z.proj) z.snd
    let direct (z : TotalSpace Unit (E ×ᵇ F)) : C₀ z.proj →ₗ[ℂ] C₁ z.proj :=
      thomTensorSymbol (a.datum.cutoffLinearMap ρ z.proj)
        (a.datum.inverse.cutoffLinearMap ρ z.proj) z.snd
    letI (i : ZMod 2) : TopologicalSpace (TotalSpace Unit (P i)) :=
      exteriorParityTopology (E := E) i
    letI (i : ZMod 2) : TopologicalSpace (TotalSpace Unit (Qp i)) :=
      exteriorParityTopology (E := Fp) i
    letI (i : ZMod 2) : TopologicalSpace (TotalSpace Unit (S i)) :=
      exteriorParityTopology (E := E ×ᵇ F) i
    letI : TopologicalSpace (TotalSpace Unit A) :=
      exteriorTensorSumTopology a.source.Fiber a.target.Fiber E
    letI : TopologicalSpace (TotalSpace Unit B) :=
      exteriorTensorSumTopology a.target.Fiber a.source.Fiber E
    let tJ₀ : TopologicalSpace (TotalSpace Unit J₀) :=
      inferInstanceAs (TopologicalSpace (TotalSpace Unit (fun y : Y ↦
        ((p *ᵖ A) y ⊗[ℂ] Qp 0 y) × ((p *ᵖ B) y ⊗[ℂ] Qp 1 y))))
    let tJ₁ : TopologicalSpace (TotalSpace Unit J₁) :=
      inferInstanceAs (TopologicalSpace (TotalSpace Unit (fun y : Y ↦
        ((p *ᵖ B) y ⊗[ℂ] Qp 0 y) × ((p *ᵖ A) y ⊗[ℂ] Qp 1 y))))
    let tC₀ : TopologicalSpace (TotalSpace Unit C₀) :=
      exteriorTensorSumTopology a.source.Fiber a.target.Fiber (E ×ᵇ F)
    let tC₁ : TopologicalSpace (TotalSpace Unit C₁) :=
      exteriorTensorSumTopology a.target.Fiber a.source.Fiber (E ×ᵇ F)
    letI := tJ₀
    letI := tJ₁
    letI := tC₀
    letI := tC₁
    Nonempty { maps : (Iso (q *ᵖ J₀) (r *ᵖ (pS *ᵖ C₀))) ×
      (Iso (q *ᵖ J₁) (r *ᵖ (pS *ᵖ C₁))) //
      ∀ (z : Z) (w : J₀ (q z)),
        direct (r z) (maps.1.linearEquiv z w) = maps.2.linearEquiv z (finalSymbol z w) }

private theorem exists_reassociated_parity_comparison
    {Base Intermediate Domain : Type*} [TopologicalSpace Base] [TopologicalSpace Intermediate]
    [TopologicalSpace Domain] {Source Target : Base → Type*} {Original : Domain → Type*}
    [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [∀ z, AddCommGroup (Original z)] [∀ z, Module ℂ (Original z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    [TopologicalSpace (TotalSpace Unit Original)]
    (p : C(Intermediate, Base)) (q : C(Domain, Intermediate))
    (base : C(Domain, Base)) (hbase : base = p.comp q)
    (includeFiber : ∀ z, Original z → Source (base z))
    (k : Iso Original (base *ᵖ Source))
    (hk : ∀ z w, k.linearEquiv z w = includeFiber z w)
    (e : Iso Source Target) :
    Nonempty { u : Iso Original (q *ᵖ (p *ᵖ Target)) // ∀ z w,
      u.linearEquiv z w = cast (congrArg (fun f : C(Domain, Base) ↦ Target (f z)) hbase)
        (e.linearEquiv (base z) (includeFiber z w)) } := by
  subst base
  let u := k.trans ((e.pullback (p.comp q)).trans (pullbackCompIso (E := Target) p q).symm)
  exact ⟨⟨u, fun z w ↦
    (pullbackCompIso_symm_apply p q z (e.linearEquiv (p (q z)) (k.linearEquiv z w))).trans
      (congrArg (e.linearEquiv (p (q z))) (hk z w))⟩⟩

private def ReassociatedThomParity
    {Base Intermediate Domain Total : Type*} [TopologicalSpace Base]
    [TopologicalSpace Intermediate] [TopologicalSpace Domain] [TopologicalSpace Total]
    (A B F Target : Base → Type*)
    [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)]
    [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [∀ x, AddCommGroup (Target x)] [∀ x, Module ℂ (Target x)]
    [TopologicalSpace (TotalSpace Unit A)]
    [TopologicalSpace (TotalSpace Unit B)]
    [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
    [TopologicalSpace (TotalSpace Unit Target)]
    (p : C(Intermediate, Base)) (q : C(Domain, Intermediate))
    (pS : C(Total, Base)) (r : C(Domain, Total)) (hbase : p.comp q = pS.comp r) : Prop :=
    let Parity (i : ZMod 2) (x : Base) : Type _ :=
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (F x)) i
    let Source (x : Base) := (A x ⊗[ℂ] Parity 0 x) × (B x ⊗[ℂ] Parity 1 x)
    let NativeParity (i : ZMod 2) : Intermediate → Type _ := p *ᵖ (Parity i)
    let Native (y : Intermediate) :=
      ((p *ᵖ A) y ⊗[ℂ] NativeParity 0 y) × ((p *ᵖ B) y ⊗[ℂ] NativeParity 1 y)
    let := isFiniteRank_pullback (E := F) p
    letI (i : ZMod 2) : TopologicalSpace (TotalSpace Unit (Parity i)) :=
      exteriorParityTopology (E := F) i
    letI (i : ZMod 2) : TopologicalSpace (TotalSpace Unit (NativeParity i)) :=
      exteriorParityTopology (E := p *ᵖ F) i
    ∀ e : Iso Source Target,
      Nonempty { u : Iso (q *ᵖ Native) (r *ᵖ (pS *ᵖ Target)) // ∀ (z : Domain) (w : Native (q z)),
        u.linearEquiv z w =
          cast (congrArg (fun f : C(Domain, Base) ↦ Target (f z)) hbase)
            (e.linearEquiv (p (q z)) w) }

private theorem exists_reassociatedThomParity
    {Base Intermediate Domain Total : Type*} [TopologicalSpace Base]
    [TopologicalSpace Intermediate] [TopologicalSpace Domain] [TopologicalSpace Total]
    (A B F Target : Base → Type*)
    [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)]
    [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [∀ x, AddCommGroup (Target x)] [∀ x, Module ℂ (Target x)]
    [TopologicalSpace (TotalSpace Unit A)] [IsFiniteRank A]
    [TopologicalSpace (TotalSpace Unit B)] [IsFiniteRank B]
    [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
    [TopologicalSpace (TotalSpace Unit Target)]
    (p : C(Intermediate, Base)) (q : C(Domain, Intermediate))
    (pS : C(Total, Base)) (r : C(Domain, Total)) (hbase : p.comp q = pS.comp r) :
    ReassociatedThomParity A B F Target p q pS r hbase := by
  delta ReassociatedThomParity
  intro Parity Source NativeParity Native rank e
  let (i : ZMod 2) : TopologicalSpace (TotalSpace Unit (Parity i)) :=
    exteriorParityTopology (E := F) i
  let (i : ZMod 2) : TopologicalSpace (TotalSpace Unit (NativeParity i)) :=
    exteriorParityTopology (E := p *ᵖ F) i
  let sourceGroup (x : Base) : AddCommGroup (Source x) :=
    inferInstanceAs (AddCommGroup ((A x ⊗[ℂ] Parity 0 x) × (B x ⊗[ℂ] Parity 1 x)))
  let sourceModule (x : Base) : Module ℂ (Source x) :=
    inferInstanceAs (Module ℂ ((A x ⊗[ℂ] Parity 0 x) × (B x ⊗[ℂ] Parity 1 x)))
  let nativeGroup (z : Domain) : AddCommGroup ((q *ᵖ Native) z) := sourceGroup (p (q z))
  let nativeModule (z : Domain) : Module ℂ ((q *ᵖ Native) z) := sourceModule (p (q z))
  let tSource : TopologicalSpace (TotalSpace Unit Source) :=
    inferInstanceAs (TopologicalSpace (TotalSpace Unit (fun x ↦
      (A x ⊗[ℂ] Parity 0 x) × (B x ⊗[ℂ] Parity 1 x))))
  let tInter : TopologicalSpace (TotalSpace Unit Native) :=
    inferInstanceAs (TopologicalSpace (TotalSpace Unit (fun y ↦
      ((p *ᵖ A) y ⊗[ℂ] NativeParity 0 y) × ((p *ᵖ B) y ⊗[ℂ] NativeParity 1 y))))
  let tNative := @Pullback.TotalSpace.topologicalSpace Intermediate Unit Native Domain q _ tInter
  obtain ⟨k, hk⟩ := exists_pullbackExteriorTensorSum p q A B F
  exact @exists_reassociated_parity_comparison Base Total Domain _ _ _
    Source Target (q *ᵖ Native) sourceGroup sourceModule _ _ nativeGroup nativeModule
    tSource _ tNative pS r (p.comp q) hbase (fun _ w ↦ w) k hk e


private theorem exists_reassociatedThomParities
    {Base Intermediate Domain Total : Type*} [TopologicalSpace Base]
    [TopologicalSpace Intermediate] [TopologicalSpace Domain] [TopologicalSpace Total]
    (A B F Even Odd : Base → Type*)
    [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)]
    [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [∀ x, AddCommGroup (Even x)] [∀ x, Module ℂ (Even x)]
    [∀ x, AddCommGroup (Odd x)] [∀ x, Module ℂ (Odd x)]
    [TopologicalSpace (TotalSpace Unit A)] [IsFiniteRank A]
    [TopologicalSpace (TotalSpace Unit B)] [IsFiniteRank B]
    [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
    [TopologicalSpace (TotalSpace Unit Even)] [TopologicalSpace (TotalSpace Unit Odd)]
    (p : C(Intermediate, Base)) (q : C(Domain, Intermediate))
    (pS : C(Total, Base)) (r : C(Domain, Total)) (hbase : p.comp q = pS.comp r) :
    ReassociatedThomParity A B F Even p q pS r hbase ∧
      ReassociatedThomParity B A F Odd p q pS r hbase :=
  ⟨exists_reassociatedThomParity A B F Even p q pS r hbase,
    exists_reassociatedThomParity B A F Odd p q pS r hbase⟩


private theorem exists_commutingThomComparisons {Base : Type*}
    {Source Target DirectSource DirectTarget : Base → Type*}
    [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [∀ z, AddCommGroup (DirectSource z)] [∀ z, Module ℂ (DirectSource z)]
    [∀ z, AddCommGroup (DirectTarget z)] [∀ z, Module ℂ (DirectTarget z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    [TopologicalSpace (TotalSpace Unit DirectSource)]
    [TopologicalSpace (TotalSpace Unit DirectTarget)]
    (direct : ∀ z, DirectSource z →ₗ[ℂ] DirectTarget z)
    (iterated : ∀ z, Source z →ₗ[ℂ] Target z)
    (sourceMap : ∀ z, Source z → DirectSource z)
    (targetMap : ∀ z, Target z → DirectTarget z)
    (sourceComparison : Nonempty { R : Iso Source DirectSource //
      ∀ z w, R.linearEquiv z w = sourceMap z w })
    (targetComparison : Nonempty { R : Iso Target DirectTarget //
      ∀ z w, R.linearEquiv z w = targetMap z w })
    (hcommutes : ∀ z w, direct z (sourceMap z w) = targetMap z (iterated z w)) :
    Nonempty { maps : Iso Source DirectSource × Iso Target DirectTarget //
      ∀ z w, direct z (maps.1.linearEquiv z w) = maps.2.linearEquiv z (iterated z w) } := by
  obtain ⟨⟨R₀, hR₀⟩⟩ := sourceComparison
  obtain ⟨⟨R₁, hR₁⟩⟩ := targetComparison
  exact ⟨⟨(R₀, R₁), fun z w ↦
    (congrArg (direct z) (hR₀ z w)).trans
      ((hcommutes z w).trans (hR₁ z (iterated z w)).symm)⟩⟩

omit [LocallyCompactSpace X] [T2Space X] in
/-- Reassociate both parity factors and compare the two prescribed Thom symbols. -/
theorem exists_supportedThomSumComparison (hE : ContinuousHermitianMetric E)
    (hF : ContinuousHermitianMetric F) (a : SupportBundleTriple X) (ρ : C(X, I)) :
    SupportedThomSumComparison hE hF a ρ := by
  delta SupportedThomSumComparison
  classical
  let : ∀ x, NormedAddCommGroup (E x) := fun x ↦ (hE.toCore x).toNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ (E x) := fun x ↦ InnerProductSpace.ofCore (hE.toCore x).toCore
  let : ∀ x, NormedAddCommGroup (F x) := fun x ↦ (hF.toCore x).toNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ (F x) := fun x ↦ InnerProductSpace.ofCore (hF.toCore x).toCore
  let : ∀ x, NormedAddCommGroup ((E ×ᵇ F) x) :=
    fun x ↦ ((hE.sum hF).toCore x).toNormedAddCommGroup
  let : ∀ x, SeminormedAddCommGroup ((E ×ᵇ F) x) :=
    fun x ↦ ((hE.sum hF).toCore x).toNormedAddCommGroup.toSeminormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ ((E ×ᵇ F) x) := fun x ↦
    InnerProductSpace.ofCore ((hE.sum hF).toCore x).toCore
  let native := Classical.choice (exists_thom_sum_symbol_iso hE hF a.source a.target)
  let r₀ := native.val.1
  let r₁ := native.val.2
  have hr := native.property
  intro Y p Fp Z q s r P Qp S A B D G C₀ C₁ pS J₀ J₁ finalSymbol direct tJ₀ tJ₁ tC₀ tC₁
  let : IsFiniteRank Fp := isFiniteRank_pullback p
  let (i : ZMod 2) : TopologicalSpace (TotalSpace Unit (P i)) := exteriorParityTopology (E := E) i
  let (i : ZMod 2) : TopologicalSpace (TotalSpace Unit (Qp i)) :=
    exteriorParityTopology (E := Fp) i
  let := tJ₀
  let := tJ₁
  let : TopologicalSpace (TotalSpace Unit (q *ᵖ J₀)) :=
    Pullback.TotalSpace.topologicalSpace Unit J₀ q
  let : TopologicalSpace (TotalSpace Unit (q *ᵖ J₁)) :=
    Pullback.TotalSpace.topologicalSpace Unit J₁ q
  let tA : TopologicalSpace (TotalSpace Unit A) :=
    exteriorTensorSumTopology a.source.Fiber a.target.Fiber E
  let tB : TopologicalSpace (TotalSpace Unit B) :=
    exteriorTensorSumTopology a.target.Fiber a.source.Fiber E
  let AGroup (x : X) : AddCommGroup (A x) := inferInstanceAs
    (AddCommGroup ((a.source.Fiber x ⊗[ℂ] P 0 x) × (a.target.Fiber x ⊗[ℂ] P 1 x)))
  let AModule (x : X) : Module ℂ (A x) := inferInstanceAs
    (Module ℂ ((a.source.Fiber x ⊗[ℂ] P 0 x) × (a.target.Fiber x ⊗[ℂ] P 1 x)))
  let BGroup (x : X) : AddCommGroup (B x) := inferInstanceAs
    (AddCommGroup ((a.target.Fiber x ⊗[ℂ] P 0 x) × (a.source.Fiber x ⊗[ℂ] P 1 x)))
  let BModule (x : X) : Module ℂ (B x) := inferInstanceAs
    (Module ℂ ((a.target.Fiber x ⊗[ℂ] P 0 x) × (a.source.Fiber x ⊗[ℂ] P 1 x)))
  let C₀Group (x : X) : AddCommGroup (C₀ x) := inferInstanceAs
    (AddCommGroup ((a.source.Fiber x ⊗[ℂ] S 0 x) × (a.target.Fiber x ⊗[ℂ] S 1 x)))
  let C₀Module (x : X) : Module ℂ (C₀ x) := inferInstanceAs
    (Module ℂ ((a.source.Fiber x ⊗[ℂ] S 0 x) × (a.target.Fiber x ⊗[ℂ] S 1 x)))
  let C₁Group (x : X) : AddCommGroup (C₁ x) := inferInstanceAs
    (AddCommGroup ((a.target.Fiber x ⊗[ℂ] S 0 x) × (a.source.Fiber x ⊗[ℂ] S 1 x)))
  let C₁Module (x : X) : Module ℂ (C₁ x) := inferInstanceAs
    (Module ℂ ((a.target.Fiber x ⊗[ℂ] S 0 x) × (a.source.Fiber x ⊗[ℂ] S 1 x)))
  have reassociate := @exists_reassociatedThomParities X Y Z (TotalSpace Unit (E ×ᵇ F)) _ _ _ _
    A B F C₀ C₁ AGroup AModule BGroup BModule _ _ C₀Group C₀Module C₁Group C₁Module
    tA _ tB _ _ _ tC₀ tC₁ p q pS r rfl
  -- Reassociate the three ordered factors and then apply ordered exterior multiplication.
  exact exists_commutingThomComparisons
    (Source := q *ᵖ J₀) (Target := q *ᵖ J₁)
    (DirectSource := r *ᵖ (pS *ᵖ C₀)) (DirectTarget := r *ᵖ (pS *ᵖ C₁))
    (fun z ↦ direct (r z)) finalSymbol
    (fun z w ↦ r₀.linearEquiv (p (q z)) w) (fun z w ↦ r₁.linearEquiv (p (q z)) w)
    (reassociate.1 r₀) (reassociate.2 r₁) (fun z w ↦ by
      let x := z.proj.proj
      exact (LinearMap.congr_fun (hr x (a.datum.cutoffLinearMap ρ x)
        (a.datum.inverse.cutoffLinearMap ρ x) z.proj.snd z.snd) w).symm)


end AtiyahSinger.ComplexBundle.ContinuousHermitianMetric
