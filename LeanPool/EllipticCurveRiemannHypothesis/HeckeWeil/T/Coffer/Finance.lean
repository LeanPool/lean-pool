/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.T.Coffer.Boiler
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Schanuel.TensorPrice.Menu
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.T.Exact.Laws

/-!
# Finance a transaction

It suffices to finance a covering menu by price comparison after arbitrary site maps.
We absorb powers, spectators and restrictions, to apply the engine.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

open Tensor TensorPrice
open scoped Pointwise

variable {K S : Type} [Field K] [NumberField K] [Ports K]

open scoped Classical in
/-- Finance a lower target via an upper budget at arbitrarily
negative mass, via an extended menu. -/
def Facility (lo hi : Price K S → ℝ) : Prop :=
  ∀ a : ℝ,
    ∃ (J : ℕ) (_ : 0 < J),
    ∃ (T : Type) (_ : Finite T) (i : S → T) (_ : Function.Injective i),
    ∃ (P : Policy K T (Price K S)) (_ : ∀ p, (P.price p).pull i = p),
    ∃ U : Menu K T, Fund P U (J * a) (fun p => J * hi p) ∧
      ∀ q : Price K T, J * lo (q.pull i) ≤ q.pay U

open scoped Classical in
/-- Finance one menu within another's price budget. -/
def Finance (D Y : Menu K S) : Prop :=
  Facility (fun p => p.pay D) (fun p => p.pay Y)

universe u

open scoped Classical in
/-- Crude finance of a menu, with no discount. -/
theorem crude (d : Menu K S) :
    ∃ a, ∀ {T} {I : Type u} (P : Policy K T I) (i : S → T),
      Fund P (Menu.map i d) a (fun p => ((P.price p).pull i).pay d) := by
  choose mass h using fun x : d => Bond.crude.{u} x.val
  obtain ⟨y, hy⟩ := Finite.exists_max mass
  refine ⟨mass y, fun P i => ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (h ⟨x, hx⟩ P i).mono (hy _) (fun p => ((P.price p).pull i).le_pay hx)

namespace Finance

variable {D Y : Menu K S}

open scoped Classical in
lemma pow (h : Finance D Y) {n : ℕ} (hn : 0 < n) :
    Finance (D ^ n) (Y ^ n) := by
  intro a
  obtain ⟨J, hj, T, ft, i, hi, P, ext, U, fund, low⟩ := h (a / n)
  refine ⟨J, hj, T, ft, i, hi, P, ext, U ^ n, (fund.pow n).mono ?_ ?_, fun q => ?_⟩
  · rw [mul_left_comm, mul_div_cancel₀ _ (by positivity)]
  · intro p
    dsimp only
    rw [mul_left_comm, p.pay_pow]
  · dsimp only
    rw [Price.pay_pow, q.pay_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (low q) (Nat.cast_nonneg _)

open scoped Classical in
lemma credit (s : Menu K S)
    (h : Facility (fun p => p.pay D - p.pay s) (fun p => p.pay Y - p.pay s)) :
    Finance D Y := by
  obtain ⟨b, crude⟩ := crude.{1} s
  intro a
  obtain ⟨J, hj, T, ft, i, hi, P, ext, U, fund, low⟩ := h (a - b)
  refine ⟨J, hj, T, ft, i, hi, P, ext, (Menu.map i s) ^ J * U,
    (((crude P i).pow J).mul fund).mono (by linarith only) ?_, fun q => ?_⟩
  · intro p
    rw [ext]
    linarith only
  · rw [q.pay_mul, q.pay_pow, ← q.pay_pull]
    linarith only [low q]

open scoped Classical in
lemma spectator (h : Finance D Y) (s : Menu K S) :
    Finance (s * D) (s * Y) := by
  apply credit s
  simpa only [Finance, Price.pay_mul, add_sub_cancel_left] using h

open scoped Classical in
lemma buy [Finite S] [Nonempty S] (h : Finance D Y)
    {x z : Obj K S} (hx : x ∈ D) (rel : x.Res z) :
    AsymptoticSpan z Y := by
  apply engine z Y (fun p => p.pay Y) Y.live (Menu.finite_pow Y.finite)
  · intro p
    obtain ⟨y, hy, _, eq⟩ := p.pay_achieve Y
    exact ⟨y, hy, eq.le⟩
  · intro a
    obtain ⟨J, hj, T, ft, i, hi, P, ext, U, fund, low⟩ := h a
    have : Nonempty T := Nonempty.map i inferInstance
    refine ⟨J, hj, T, ft, i, hi, P, ext, U, fund,
      buy_of_prices inferInstance _ _ U.finite U.live (fun q => ?_)⟩
    obtain ⟨y, hy, _, eq⟩ := q.pay_achieve U
    refine ⟨y, hy, le_trans ?_ ((low q).trans eq.le)⟩
    rw [q.pow, ← q.pull_apply]
    exact mul_le_mul_of_nonneg_left (((q.pull i).res rel).trans
      ((q.pull i).le_pay hx)) (Nat.cast_nonneg _)

open scoped Classical in
lemma tx (h : ∀ {T} [Finite T] [Nonempty T] (f : S → T),
    Finance (Menu.map f D) (Menu.map f Y)) :
    AsymptoticOrder (D : Set (Obj K S)) Y := by
  intro T ft nt f m x hx s z rel
  rcases Nat.eq_zero_or_pos m with rfl | pos
  · rw [pow_zero] at hx ⊢
    exact AsymptoticSpan.res ⟨_, Set.mul_mem_mul (Set.mem_singleton _) hx, rel⟩
  by_cases hz : z = 0
  · rw [hz]
    exact AsymptoticSpan.zero _
  have hs := left_ne_zero_of_mul (rel.ne hz)
  exact (((h f).pow pos).spectator (Menu.single s hs)).buy
    (Menu.mul_mem (Menu.mem_single hs |>.mpr rfl) hx) rel

end Finance

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid
