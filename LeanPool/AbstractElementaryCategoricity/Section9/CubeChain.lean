/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.Infra9Part3Succ
public import LeanPool.AbstractElementaryCategoricity.Section9.Infra9Part3DeletionSucc

/-!
- result: Theorem 9.3 (Finite marked systems)
- source: source/openai-tex/build/sections/09-marked-boundaries.tex:190-200
- step: For each finite n, the n-fold marked increment construction gives a working scheme $ C_{n} $
  at sufficiently closed levels.
- note: Theorem 9.3 gives a separate existential for each `n`. Theorem 10.9 uses one sequence
  `C_0, C_1, …` in which each `C_{n+1}` is a marked increment of the given `C_n`. A `CubeChain`
  records such a sequence together with its increments, and `CubeChain.exists_of_zero` builds
  one from any marked zero stage by the successor step `infra_9_3_succ_step`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}}

namespace CubeScheme

/-- The kinds of the marks of a sequence of increments `C_0 → C_1 → …`: a mark of `C_0` is a
fixed name (its label), a layer mark keeps its kind, and a component of an axis mark has the kind
of its position (`kindSucc`). -/
def chainKind (C : ∀ n, CubeScheme K n) (p : ∀ n, StationaryPrescription K _ (C n).W)
    (step : ∀ n, Increment (C n) (C (n + 1)) (p n)) :
    ∀ n, MarkKinds (C n) ((C 0).markData.Label ⊕ ULift.{u} ℕ)
  | 0 => fun X i => Sum.inl ((C 0).markData.lab X i)
  | n + 1 => kindSucc (step n) (chainKind C p step n)

end CubeScheme

/-- **One compatible sequence of finite marked systems** (Theorem 9.3, used by Theorem 10.9:
"Write `C_n` for its `n`-fold marked iteration with the root prescription `r`"). Every stage is a
marked cube of the iteration over `W` and `r`, and `step n` presents `C_{n+1}` as the marked
increment of `C_n`. Every axis of `C_{n+1}` has an elementary deletion onto `C_n` (Theorem 9.3:
"Composing elementary axis deletions proves the assertion for every `P_s`"), carrying the marks
with their kinds. -/
structure CubeChain (W : WorkingScheme K oneVertexShape) (r : StationaryPrescription K _ W) where
  /-- The cube scheme at each dimension in the chain. -/
  C : ∀ n, CubeScheme K n
  /-- The stationary mark assignment at each dimension. -/
  p : ∀ n, StationaryPrescription K _ (C n).W
  marked : ∀ n, (C n).IsMarked
  iter : ∀ n, CubeScheme.IteratedIncrement W r n (C n) (p n)
  /-- The increment that adjoins the next axis to a scheme. -/
  step : ∀ n, CubeScheme.Increment (C n) (C (n + 1)) (p n)
  del : ∀ n (i : Fin (n + 1)), Nonempty (CubeScheme.AxisDeletion (C (n + 1)) (C n) i (p (n + 1))
    (p n) (CubeScheme.chainKind C p step (n + 1)) (CubeScheme.chainKind C p step n))

namespace CubeChain

variable [CategoricalUnbounded K] {W : WorkingScheme K oneVertexShape}
  {r : StationaryPrescription K _ W}

open CubeScheme

/-- A window of the construction of a chain: two consecutive marked stages of the iteration, the
increment between them, and an elementary deletion of every axis of the upper stage. The marks
of the lower stage carry kinds read off from their labels. -/
structure Window (W : WorkingScheme K oneVertexShape) (r : StationaryPrescription K _ W)
    (L : Type u) (n : ℕ) where
  /-- The lower-dimensional cube scheme of the comparison window. -/
  C₀ : CubeScheme K n
  /-- The mark prescription of the lower-dimensional cube. -/
  p₀ : StationaryPrescription K _ C₀.W
  /-- The cube scheme after adjoining one axis. -/
  C₁ : CubeScheme K (n + 1)
  /-- The mark prescription at the higher dimension. -/
  p₁ : StationaryPrescription K _ C₁.W
  marked₀ : C₀.IsMarked
  it₀ : IteratedIncrement W r n C₀ p₀
  marked₁ : C₁.IsMarked
  it₁ : IteratedIncrement W r (n + 1) C₁ p₁
  /-- The increment relating the two adjacent cube schemes. -/
  step : Increment C₀ C₁ p₀
  lift : step.lower.toSchemeProjection.LiftsPrescription p₁ p₀
  /-- The mark kinds already present in the lower-dimensional cube. -/
  kd₀ : MarkKinds C₀ (L ⊕ ULift.{u} ℕ)
  hkd₀ : MarkKinds.LabelDetermined kd₀
  /-- The projection obtained by deleting each possible axis from the higher-dimensional cube. -/
  del : ∀ i : Fin (n + 1), AxisDeletion C₁ C₀ i p₁ p₀ (kindSucc step kd₀) kd₀

/-- The next window: the successor of the upper stage is built at levels at which the deletions
of the old axes continue (`infra_9_3_deletion_succ`); its newest axis is deleted by the lower
layer of the increment. -/
noncomputable def Window.next {L : Type u} {n : ℕ} (w : Window W r L n) :
    Window W r L (n + 1) :=
  let h := infra_9_3_deletion_succ w.marked₀ w.it₀ w.marked₁ w.it₁ w.step w.lift w.kd₀ w.hkd₀
    w.del
  let s := Classical.choice (infra_9_3_succ_step_at K w.C₁ w.p₁ w.marked₁ w.it₁
    (Classical.choose h) (Classical.choose_spec h).1)
  { C₀ := w.C₁, p₀ := w.p₁, C₁ := s.D, p₁ := s.q, marked₀ := w.marked₁, it₀ := w.it₁,
    marked₁ := s.marked, it₁ := s.iter, step := s.step, lift := s.lift,
    kd₀ := kindSucc w.step w.kd₀, hkd₀ := kindSucc_labelDetermined w.step w.hkd₀,
    del := Fin.lastCases (AxisDeletion.ofLayer s.step s.lift _) fun i =>
      Classical.choice ((Classical.choose_spec h).2 s.D s.q s.step s.marked s.iter s.lift s.sub i) }

/-- The first window over a marked zero stage, whose marks are named by their labels. -/
noncomputable def Window.zero (C0 : CubeScheme K 0) (p0 : StationaryPrescription K _ C0.W)
    (h0 : C0.IsMarked) (it0 : IteratedIncrement W r 0 C0 p0) :
    Window W r C0.markData.Label 0 :=
  let s := Classical.choice (infra_9_3_succ_step_at K C0 p0 h0 it0 C0.W.eligible h0.eligible)
  { C₀ := C0, p₀ := p0, C₁ := s.D, p₁ := s.q, marked₀ := h0, it₀ := it0,
    marked₁ := s.marked, it₁ := s.iter, step := s.step, lift := s.lift,
    kd₀ := fun X i => Sum.inl (C0.markData.lab X i),
    hkd₀ := fun _ _ _ _ h => congrArg Sum.inl h,
    del := Fin.lastCases (AxisDeletion.ofLayer s.step s.lift _) fun i => i.elim0 }

/-- The windows obtained from a marked zero stage by repeated marked increments. -/
noncomputable def windows (C0 : CubeScheme K 0) (p0 : StationaryPrescription K _ C0.W)
    (h0 : C0.IsMarked) (it0 : IteratedIncrement W r 0 C0 p0) :
    ∀ n, Window W r C0.markData.Label n
  | 0 => Window.zero C0 p0 h0 it0
  | n + 1 => (windows C0 p0 h0 it0 n).next

/-- The kinds of a chain built from windows are the kinds carried by the windows. -/
theorem windows_kind (C0 : CubeScheme K 0) (p0 : StationaryPrescription K _ C0.W)
    (h0 : C0.IsMarked) (it0 : IteratedIncrement W r 0 C0 p0) : ∀ n,
    @Eq (MarkKinds (windows C0 p0 h0 it0 n).C₀ (C0.markData.Label ⊕ ULift.{u} ℕ))
      (chainKind (fun n => (windows C0 p0 h0 it0 n).C₀) (fun n => (windows C0 p0 h0 it0 n).p₀)
        (fun n => (windows C0 p0 h0 it0 n).step) n)
      (windows C0 p0 h0 it0 n).kd₀
  | 0 => rfl
  | n + 1 => congrArg (kindSucc (windows C0 p0 h0 it0 n).step) (windows_kind C0 p0 h0 it0 n)

/-- A chain built from a marked zero stage, retaining that stage definitionally. -/
noncomputable def ofZero (C0 : CubeScheme K 0) (p0 : StationaryPrescription K _ C0.W)
    (h0 : C0.IsMarked) (it0 : IteratedIncrement W r 0 C0 p0) :
    CubeChain W r :=
  let w := windows (W := W) (r := r) C0 p0 h0 it0
  { C := fun n => (w n).C₀, p := fun n => (w n).p₀, marked := fun n => (w n).marked₀,
    iter := fun n => (w n).it₀, step := fun n => (w n).step
    del := fun n i => ⟨by
      rw [windows_kind C0 p0 h0 it0 (n + 1), windows_kind C0 p0 h0 it0 n]
      exact (w n).del i⟩ }

@[simp] theorem ofZero_C_zero (C0 : CubeScheme K 0) (p0 : StationaryPrescription K _ C0.W)
    (h0 : C0.IsMarked) (it0 : CubeScheme.IteratedIncrement W r 0 C0 p0) :
    (ofZero (W := W) (r := r) C0 p0 h0 it0).C 0 = C0 := rfl


end CubeChain

end
end AEC
