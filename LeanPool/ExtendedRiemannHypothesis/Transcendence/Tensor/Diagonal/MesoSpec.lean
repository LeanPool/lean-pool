/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.SeparatorSpec
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.DSL
import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.DSLLogic
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Diagonal.Scale

/-!
# Local certification of a mesoscopic partition

After the first compression in the diagonal argument the graph summed over
is large, with low but nonzero genus (coming from hypercube wiring by
cables). Here we want a certificate as in the bounded-scale separator, now
with the test and key functions themselves of low bit complexity.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-! ### Environment codec -/

namespace Codec

/-- Codec for the bounded index of a port. -/
def port : Codec Port := Codec.fin 4

/-- Product codec for the central label and the neighboring labels and ports. -/
def env {α : Type} (c : Codec α) : Codec (Env α) :=
  (c.prod (Codec.pi fun _ => c.prod port)).equiv Env.equiv

variable {σ α β : Type} {c : Codec α} {w k : ℕ} {S : Signals σ} {z : σ → Env α}

@[simp] theorem len_port : port.len = 2 := by
  change Nat.card (Fin (Nat.clog 2 4)) = _
  rw [Nat.card_fin]
  decide

theorem fast_port : port.Fast w 3 := by
  simpa using Codec.fast_short (c := port) (w := w) (by rw [len_port]; omega)

theorem easy_env_iff :
    c.env.Easy w S k z ↔ c.Easy w S k (fun x => (z x).self) ∧
      ∀ i, (c.prod port).Easy w S k (fun x => (z x).nbr i) := by
  rw [env, easy_equiv_iff, easy_prod_iff, easy_pi_iff]
  rfl

theorem Easy.self (h : c.env.Easy w S k z) :
    c.Easy w S k (fun x => (z x).self) :=
  (easy_env_iff.mp h).1

theorem Easy.nbr (h : c.env.Easy w S k z) (i : Port) :
    (c.prod port).Easy w S k (fun x => (z x).nbr i) :=
  (easy_env_iff.mp h).2 i

theorem Fast.env (h : c.Fast w k) :
    c.env.Fast w (5*k+24) :=
  ((h.prod (.pi fun _ => h.prod fast_port)).equiv Env.equiv).mono (by rw [Nat.card_fin]; omega)

@[simp] theorem len_env : c.env.len = c.len + 4 * (c.len + 2) := by
  simp [env, len_pi]

end Codec

/-! ### Specification -/

namespace Scale

/-- Name space. -/
abbrev mesoNames (s : Scale) := 2 ^ s.B (10^20)
/-- Shrink goal. -/
abbrev mesoShrink (s : Scale) := s.B (2*gap)
/-- Block size cap. -/
abbrev mesoSize (s : Scale) := s.B (10^950)
/-- Bit budget for the scheme. -/
abbrev mesoBudget (s : Scale) := s.B (10^100)
/-- Bit-combination width for Phase A certificates. -/
abbrev mesoWidth (s : Scale) := s.B 1000

end Scale

/-- Certificate scheme for the mesoscopic construction at the chosen scale. -/
structure MesoScheme (s : Scale)
    extends SepScheme s.mesoNames s.mesoShrink s.mesoSize where
  /-- Codec for the certificate alphabet. -/
  codec : Codec alphabet
  fast : codec.Fast s.mesoWidth s.mesoBudget
  key_easy : (Codec.fin s.mesoNames).Easy s.mesoWidth codec.src s.mesoBudget key
  test_easy : Test s.mesoWidth (((Codec.fin s.mesoNames).prod codec).env.src) s.mesoBudget test

/-- Existence of a mesoscopic certificate scheme at every scale. -/
class HasMeso : Prop where
  scheme (s : Scale) : Nonempty (MesoScheme s)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
