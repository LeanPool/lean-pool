/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
module

public import LeanPool.Distance42.Distance42
public import LeanPool.Distance42.HeavySpectrum
meta import LeanPoolLinters.Challenge

/-!
The mass-six plane problem at length 48, its restricted length-42 quotient,
and the weight-28 frequency for length-42 codes of minimum distance at least 20.
-/

challenge_pair

open Finset

public theorem problem_flatplane_gap :
    ∀ (c : Fin 48 → FlatPlane.W)
      (_hw : ∀ x : FlatPlane.W, x ≠ 0 → FlatOrth.wt (fun j => FlatPlane.eval8 (c j)) x = 20 ∨
        FlatOrth.wt (fun j => FlatPlane.eval8 (c j)) x = 24 ∨
        FlatOrth.wt (fun j => FlatPlane.eval8 (c j)) x = 28)
      (t : ℕ) (_ht : FlatPlane.HasPlane c t),
      t ≤ 5 ∨ t = 7 :=
  FlatPlane.gap

public theorem problem_flatplane_both :
    ∃ c : Fin 48 → FlatPlane.W, (∀ j, c j ≠ 0) ∧
      (∀ x : FlatPlane.W, x ≠ 0 → FlatOrth.wt (fun j => FlatPlane.eval8 (c j)) x = 20 ∨
        FlatOrth.wt (fun j => FlatPlane.eval8 (c j)) x = 24 ∨
          FlatOrth.wt (fun j => FlatPlane.eval8 (c j)) x = 28) ∧
      FlatPlane.HasPlane c 7 ∧ FlatPlane.HasPlane c 5 :=
  FlatPlane.both

public theorem problem_flatgap_doubles :
    ∀ {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
      (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2)) (_hv : Fintype.card V = 64) (_hn : ∀ j, i j ≠ 0)
      (_hw : ∀ v, v ≠ 0 → FlatMoments.weight i v = 20 ∨ FlatMoments.weight i v = 24 ∨
        FlatMoments.weight i v = 28)
      [Fintype (V →ₗ[ZMod 2] ZMod 2)],
      (∀ a, FlatMoments.multiplicity i a ≤ 2) ∧
      (univ.filter fun a => FlatMoments.multiplicity i a = 2).card = FlatMoments.count i 28 ∧
      (FlatMoments.count i 28 ≤ 5 ∨ FlatMoments.count i 28 = 7) :=
  FlatGap.doubles

public theorem problem_flatgap_fano :
    ∀ {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
      (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2)) (_hv : Fintype.card V = 64) (_hn : ∀ j, i j ≠ 0)
      (_hw : ∀ v, v ≠ 0 → FlatMoments.weight i v = 20 ∨ FlatMoments.weight i v = 24 ∨
        FlatMoments.weight i v = 28)
      (_t : FlatMoments.count i 28 = 7),
      ∃ W : Submodule (ZMod 2) V, Module.finrank (ZMod 2) W = 3 ∧
        ∀ x, FlatMoments.weight i x = 24 ↔ x ∈ W ∧ x ≠ 0 :=
  FlatGap.fano

public theorem problem_flatgap_all_matched :
    ∀ {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
      (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2)) (_hv : Fintype.card V = 64) (_hn : ∀ j, i j ≠ 0)
      (_hw : ∀ v, v ≠ 0 → FlatMoments.weight i v = 20 ∨ FlatMoments.weight i v = 24 ∨
        FlatMoments.weight i v = 28)
      (_t : FlatMoments.count i 28 = 7) (a : V →ₗ[ZMod 2] ZMod 2)
      (_ha : FlatMoments.multiplicity i a = 2),
      FlatMoments.partialCount i a 24 = 3 ∧ FlatMoments.partialCount i a 28 = 1 :=
  FlatGap.all_matched

public theorem problem_flatplane_spectrum :
    ∀ (t : ℕ),
      (∃ c : Fin 48 → FlatPlane.W, (∀ j, c j ≠ 0) ∧
        (∀ x : FlatPlane.W, x ≠ 0 → FlatOrth.wt (fun j => FlatPlane.eval8 (c j)) x = 20 ∨
          FlatOrth.wt (fun j => FlatPlane.eval8 (c j)) x = 24 ∨
            FlatOrth.wt (fun j => FlatPlane.eval8 (c j)) x = 28) ∧
        FlatPlane.HasPlane c t) ↔ t ≤ 5 ∨ t = 7 :=
  FlatPlane.spectrum

public theorem problem_flatgap_high_weight_four :
    ∀ {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
      (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2)) (_hw : ∀ x, x ≠ 0 → 20 ≤ FlatMoments.weight i x) (u : V)
      (_hu : 32 ≤ FlatMoments.weight i u),
      FlatMoments.count i 28 ≤ 4 :=
  FlatGap.high_weight_four

public theorem problem_flatgap_four_attained :
    ∃ i : Fin 42 → ((Fin 5 → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      (∀ x, x ≠ 0 → 20 ≤ FlatMoments.weight i x) ∧ (∃ u, FlatMoments.weight i u = 32) ∧
        FlatMoments.count i 28 = 4 :=
  FlatGap.four_attained

public theorem problem_flatgap_four_attained_six :
    ∃ i : Fin 42 → ((Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      (∀ x, x ≠ 0 → 20 ≤ FlatMoments.weight i x) ∧ (∃ u, FlatMoments.weight i u = 32) ∧
        FlatMoments.count i 28 = 4 :=
  FlatGap.four_attained_six

public theorem problem_flatgap_rigidity :
    ∀ {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
      (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2)) (_hd : Fintype.card V = 64)
      (_hw : ∀ x, x ≠ 0 → 20 ≤ FlatMoments.weight i x) (_ht : 6 ≤ FlatMoments.count i 28),
      (∀ j, i j ≠ 0) ∧ FlatMoments.count i 20 = 49 ∧ FlatMoments.count i 24 = 7 ∧
        FlatMoments.count i 28 = 7 ∧
      (∀ x, x ≠ 0 → FlatMoments.weight i x = 20 ∨ FlatMoments.weight i x = 24 ∨
        FlatMoments.weight i x = 28) :=
  FlatGap.rigidity

public theorem problem_flatgap_distance_spectrum :
    ∀ (t : ℕ),
      (∃ i : Fin 42 → ((Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2),
        (∀ x, x ≠ 0 → 20 ≤ FlatMoments.weight i x) ∧ FlatMoments.count i 28 = t) ↔ t ≤ 5 ∨ t = 7 :=
  FlatGap.distance_spectrum

public theorem problem_heavyspectrum_spectrum :
    ∀ (k t h : ℕ) (_ht : 0 < t) (_hh : 32 ≤ h),
      (∃ i : Fin 42 → ((Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2),
        (∀ x, x ≠ 0 → 20 ≤ FlatMoments.weight i x) ∧ (∃ u, FlatMoments.weight i u = h) ∧
          FlatMoments.count i 28 = t) ↔
      (h = 32 ∧ 1 ≤ t ∧ t ≤ 4 ∧ t + 1 ≤ k ∧ k ≤ 6) ∨
      ((h = 33 ∨ h = 34) ∧ t = 1 ∧ 2 ≤ k ∧ k ≤ 5) ∨
      (h = 35 ∧ t = 1 ∧ 2 ≤ k ∧ k ≤ 4) ∨
      (h = 36 ∧ t = 1 ∧ 2 ≤ k ∧ k ≤ 6) :=
  HeavySpectrum.spectrum

public theorem problem_heavyspectrum_projected :
    ∀ (k t : ℕ) (_ht : 0 < t),
      (∃ i : Fin 42 → ((Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2),
        (∀ x, x ≠ 0 → 20 ≤ FlatMoments.weight i x) ∧ (∃ u, 32 ≤ FlatMoments.weight i u) ∧
          FlatMoments.count i 28 = t) ↔
      t ≤ 4 ∧ t + 1 ≤ k ∧ k ≤ 6 :=
  HeavySpectrum.projected

public theorem problem_heavyspectrum_unique :
    ∀ {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
      (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2)) (_hw : ∀ x, x ≠ 0 → 20 ≤ FlatMoments.weight i x)
      (_ht : 0 < FlatMoments.count i 28) (u v : V) (_hu : 32 ≤ FlatMoments.weight i u)
      (_hv : 32 ≤ FlatMoments.weight i v),
      u = v :=
  HeavySpectrum.unique
