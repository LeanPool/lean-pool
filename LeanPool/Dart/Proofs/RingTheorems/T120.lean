/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P89.Def
public import LeanPool.Dart.Proofs.RingProperties.P90.Def

/-! # Database of Ring Theory logic entry 000120 -/

@[expose] public section

namespace DartLean

namespace T120

variable {R : Type*} [Ring R]

/-- The right annihilator of a subset. -/
def rann (X : Set R) : Set R := {a : R | ∀ x ∈ X, x * a = 0}

/-- The left annihilator of a subset. -/
def lann (X : Set R) : Set R := {a : R | ∀ x ∈ X, a * x = 0}

theorem rann_anti {X Y : Set R} (h : X ⊆ Y) : rann Y ⊆ rann X := fun _ ha x hx => ha x (h hx)

theorem lann_anti {X Y : Set R} (h : X ⊆ Y) : lann Y ⊆ lann X := fun _ ha x hx => ha x (h hx)

theorem subset_lann_rann (X : Set R) : X ⊆ lann (rann X) := fun x hx _ hy => hy x hx

theorem subset_rann_lann (X : Set R) : X ⊆ rann (lann X) := fun x hx _ hy => hy x hx

/-- `r.ann` and `l.ann` form an antitone Galois connection, so `r.ann` is idempotent-up-to-`l.ann`.
This is what makes "is a right annihilator" and "is of the form `r.ann (l.ann _)`" agree. -/
theorem rann_lann_rann (X : Set R) : rann (lann (rann X)) = rann X :=
  Set.Subset.antisymm (rann_anti (subset_lann_rann X)) (subset_rann_lann (rann X))

theorem lann_rann_lann (X : Set R) : lann (rann (lann X)) = lann X :=
  Set.Subset.antisymm (lann_anti (subset_rann_lann X)) (subset_lann_rann (lann X))

/-- ACC on left annihilators, in the `ℕ`-chain form used by `P89`. -/
def AccLann (R : Type*) [Ring R] : Prop :=
  ∀ f : ℕ → Set R, (∀ n, ∃ X : Set R, f n = lann X) → (∀ n, f n ⊆ f (n + 1)) →
    ∃ n, f (n + 1) ⊆ f n

/-- DCC on left annihilators, in the `ℕ`-chain form used by `P90`. -/
def DccLann (R : Type*) [Ring R] : Prop :=
  ∀ f : ℕ → Set R, (∀ n, ∃ X : Set R, f n = lann X) → (∀ n, f (n + 1) ⊆ f n) →
    ∃ n, f n ⊆ f (n + 1)

/-- DCC on right annihilators, in the same `ℕ`-chain form. -/
def DccRann (R : Type*) [Ring R] : Prop :=
  ∀ g : ℕ → Set R, (∀ n, ∃ Y : Set R, g n = rann Y) → (∀ n, g (n + 1) ⊆ g n) →
    ∃ n, g n ⊆ g (n + 1)

theorem accLann_iff : P89.left R ↔ AccLann R := Iff.rfl

theorem dccLann_iff : P90.left R ↔ DccLann R := Iff.rfl

/-- **The mathematical content of `LOG_000120`.** ACC on left annihilators is equivalent to DCC
on right annihilators, via the mutually inverse antitone maps `X ↦ r.ann X` and `Y ↦ l.ann Y`
between the two posets. -/
theorem accLann_iff_dccRann : AccLann R ↔ DccRann R := by
  constructor
  · intro hacc g hg hmono
    -- Transport the descending chain of right annihilators to an ascending chain of left ones.
    obtain ⟨n, hn⟩ := hacc (fun n => lann (g n)) (fun n => ⟨g n, rfl⟩)
      (fun n => lann_anti (hmono n))
    refine ⟨n, ?_⟩
    obtain ⟨Y, hY⟩ := hg n
    obtain ⟨Y', hY'⟩ := hg (n + 1)
    calc g n = rann (lann (g n)) := by rw [hY, rann_lann_rann]
    _ ⊆ rann (lann (g (n + 1))) := rann_anti hn
    _ = g (n + 1) := by rw [hY', rann_lann_rann]
  · intro hdcc f hf hmono
    -- ... and symmetrically back.
    obtain ⟨n, hn⟩ := hdcc (fun n => rann (f n)) (fun n => ⟨f n, rfl⟩)
      (fun n => rann_anti (hmono n))
    refine ⟨n, ?_⟩
    obtain ⟨X, hX⟩ := hf n
    obtain ⟨X', hX'⟩ := hf (n + 1)
    calc f (n + 1) = lann (rann (f (n + 1))) := by rw [hX', lann_rann_lann]
    _ ⊆ lann (rann (f n)) := lann_anti hn
    _ = f n := by rw [hX, lann_rann_lann]

theorem op_mul_eq_zero_iff (x a : Rᵐᵒᵖ) : x * a = 0 ↔ a.unop * x.unop = 0 := by
  rw [← MulOpposite.unop_eq_zero_iff (x * a), MulOpposite.unop_mul]

/-- In `Rᵐᵒᵖ`, "left annihilator" is "right annihilator of `R`", transported along `op`. -/
theorem lann_op (Y : Set R) :
    (lann (MulOpposite.unop ⁻¹' Y) : Set Rᵐᵒᵖ) = MulOpposite.unop ⁻¹' rann Y := by
  ext a
  simp only [rann, lann, Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · intro h y hy
    have := (op_mul_eq_zero_iff a (MulOpposite.op y)).mp
      (h (MulOpposite.op y) (by simpa using hy))
    simpa using this
  · intro h x hx
    exact (op_mul_eq_zero_iff a x).mpr (h x.unop (by simpa using hx))

theorem rann_op (X : Set Rᵐᵒᵖ) :
    rann (MulOpposite.op ⁻¹' X) = MulOpposite.op ⁻¹' (lann X : Set Rᵐᵒᵖ) := by
  ext r
  simp only [rann, lann, Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · intro h x hx
    refine (op_mul_eq_zero_iff (MulOpposite.op r) x).mpr ?_
    simpa using h x.unop (by simpa using hx)
  · intro h y hy
    have := (op_mul_eq_zero_iff (MulOpposite.op r) (MulOpposite.op y)).mp
      (h (MulOpposite.op y) (by simpa using hy))
    simpa using this

/-- DCC on left annihilators of `Rᵐᵒᵖ` is literally DCC on right annihilators of `R`. -/
theorem dccLann_op_iff_dccRann : DccLann Rᵐᵒᵖ ↔ DccRann R := by
  constructor
  · intro hd g hg hmono
    obtain ⟨n, hn⟩ := hd (fun n => MulOpposite.unop ⁻¹' g n)
      (fun n => by
        obtain ⟨Y, hY⟩ := hg n
        exact ⟨MulOpposite.unop ⁻¹' Y, by rw [lann_op, hY]⟩)
      (fun n => Set.preimage_mono (hmono n))
    exact ⟨n, fun r hr => hn (show MulOpposite.op r ∈ _ from hr)⟩
  · intro hd G hG hmono
    obtain ⟨n, hn⟩ := hd (fun n => MulOpposite.op ⁻¹' G n)
      (fun n => by
        obtain ⟨X, hX⟩ := hG n
        exact ⟨MulOpposite.op ⁻¹' X, by rw [rann_op, hX]⟩)
      (fun n => Set.preimage_mono (hmono n))
    exact ⟨n, fun a ha => hn (show a.unop ∈ _ from ha)⟩

end T120

variable {R : Type*} [Ring R]

/-- DART `LOG_000120`: *"ring is ACC annihilator on the right `<==>` ring is DCC annihilator on
the left."*

**Sidedness.** DART gives `PROP_000089` (ACC annihilator) side code `3` ("on the right") and
`PROP_000090` (DCC annihilator) side code `2` ("on the left"): the two sides of the equivalence
sit on *opposite* sides, so this rule cannot be written with a uniform `.left`.

`.right := toPred Rᵐᵒᵖ` mechanically, so DART's side `3` ("on the right") is this repo's `.right`
and side `2` ("on the left") is `.left` directly (see the corrected note in `T417`'s docstring):

* `P89.right R` (`= P89.left Rᵐᵒᵖ`) is ACC on left annihilators of `Rᵐᵒᵖ`, i.e. ACC on *right*
  annihilators of `R` — DART's "ACC annihilator on the right";
* `P90.left R` is DCC on **left** annihilators of `R` — DART's "DCC annihilator on the left".

So `P89.right R ↔ P90.left R` is DART's sentence verbatim. The mirror image
`P89.left R ↔ P90.right R` (equally faithful, since mirroring an `↔` rule mirrors both sides at
once) is kept below as `T120_mirror`. It is important **not** to normalize both sides to `.left`
(as this repo does for rules whose properties all sit on one side): that would assert "ACC on left
annihilators `↔` DCC on left annihilators", a same-side statement which is *not* the classical
theorem and is not what DART claims.

**Proof.** The maps `X ↦ l.ann X` and `Y ↦ r.ann Y` are antitone and satisfy
`r.ann (l.ann (r.ann X)) = r.ann X` and `l.ann (r.ann (l.ann Y)) = l.ann Y`, so they restrict to a
mutually inverse antitone bijection between the poset of right annihilators and the poset of left
annihilators. An antitone bijection turns ascending chains into descending chains, giving the
equivalence. -/
theorem T120_mirror : P89.left R ↔ P90.right R :=
  T120.accLann_iff.trans (T120.accLann_iff_dccRann.trans T120.dccLann_op_iff_dccRann.symm)

@[dart_ring_theorem]
theorem T120 : P89.right R ↔ P90.left R :=
  (T120_mirror (R := Rᵐᵒᵖ)).trans (RingProperty.left_iff_right_op R).symm

end DartLean
