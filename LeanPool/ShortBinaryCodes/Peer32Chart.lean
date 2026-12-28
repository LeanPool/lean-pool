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

public import LeanPool.ShortBinaryCodes.Peer32Neighbours

/-! Recognition of the two-step charts by normalized field coordinates. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32 Hyper32

namespace Squares
open Metric Group32
open scoped Fin.CommRing

/-- The charts at the two ends of the standard edge. -/
def A (j : X) := matchPerm * h j 0
/-- Two-step change of coordinates on returning to the first type. -/
def B (i : X) := matchPerm⁻¹ * (h i 0 * matchPerm)
/-- Endpoint of the first step on the left of the chart. -/
def left (j : X) := acted D5 (A j)
/-- Endpoint in the return chart on the right. -/
def right (i : X) := acted D3 (B i)

theorem B0 (i : X) : B i 0 = 0 := by
  change matchPerm⁻¹ (h i 0 (matchPerm 0)) = _
  rw [show matchPerm 0 = 0 from rfl,h_zero]
  rfl

/- Index 0 is also used for field zero. Only nonzero field elements occur
in the ratios. The lookup after taking a residue always checks the full key. -/
/-- Index of a nonzero field element, with index zero also assigned to zero. -/
def ix (x : I) : X :=
  ⟨(get 719976087585702537242947323940304841317326324736 x).val % 31,Nat.mod_lt _ (by decide)⟩

/-- Normalization multiplier for a difference of indices. -/
def scale (a : X) : X :=
  ⟨((23204105223722880367683320402626317470276829217 >>> (5*a.val)) &&& 31) % 31,
    Nat.mod_lt _ (by decide)⟩

open scoped Classical in
theorem ix_h (a : X) (b : Y) {x : I} (hx : x ≠ 0) :
    ix (h a b x) = a + doublePower b * ix x := by
  have e : Sep32.orbit (ix x) = x :=
    (by decide +kernel : ∀ u : I, u ≠ 0 → Sep32.orbit (ix u) = u) x hx
  conv_lhs => rw [← e,h_orbit]
  exact (by decide +kernel : ∀ v : X, ix (Sep32.orbit v) = v) _

open scoped Classical in
/-- Difference of the image index and the index at the reference point. -/
def delta (f : I → I) (x : I) := ix (f x) - ix (f 1)

/-- Index difference normalized using the image of the second basis vector. -/
def ratio (f : I → I) (x : I) := scale (delta f 2) * delta f x

/-- Packed tuple of four normalized differences. -/
def key (f : I → I) := (ratio f 2).val * 32768 + (ratio f 4).val * 1024 +
  (ratio f 8).val * 32 + (ratio f 16).val

open scoped Classical in
theorem ratio_h (p : P) (z : p 0 = 0) (a : X) (b : Y) (x : I) (hx : x ≠ 0) :
    ratio ⇑(h a b * p) x = ratio p x := by
  have nz (t : I) (ht : t ≠ 0) : p t ≠ 0 := fun e => ht (p.injective (e.trans z.symm))
  have d (t : I) (ht : t ≠ 0) : delta ⇑(h a b * p) t = doublePower b * delta p t := by
    change ix (h a b (p t)) - ix (h a b (p 1)) = _
    rw [ix_h _ _ (nz _ ht),ix_h _ _ (nz _ (by decide)),add_sub_add_left_eq_sub,
      ← mul_sub]
    rfl
  have n : delta p 2 ≠ 0 := by
    intro e
    have k := sub_eq_zero.mp e
    have u : ∀ i : I, i ≠ 0 → Sep32.orbit (ix i) = i := by decide +kernel
    exact (by decide : (2:I) ≠ 1) (p.injective
      ((u _ (nz 2 (by decide))).symm.trans ((congrArg Sep32.orbit k).trans
        (u _ (nz 1 (by decide))))))
  have m : ∀ v : Y, ∀ t : X, t ≠ 0 → scale (doublePower v*t) * doublePower v = scale t :=
    by decide +kernel
  rw [ratio,ratio,d _ (by decide),d _ hx,← mul_assoc,m b _ n]

open scoped Classical in
theorem key_h (p : P) (z : p 0 = 0) (a : X) (b : Y) :
    key ⇑(h a b * p) = key p := by
  unfold key
  rw [ratio_h p z a b _ (by decide),ratio_h p z a b _ (by decide),
      ratio_h p z a b _ (by decide),ratio_h p z a b _ (by decide)]

open scoped Classical in
/-- Look up a chart by its key and return 31 if the key does not match. -/
def find (k : ℕ) : ℕ :=
  let u := (((0x0000000000000000000000000000000000000000000000fc93ffd3ffffff7eff <<< 768) +
             (0xfffffffffffffffe0fff5fffffff87ffffffff9bffffffffffffffd5fffffffe <<< 512) +
             (0xfe3fb3ffffdabffe3fffffffffdf27dfffffffffcbfc7ffffffffffed9ffe7ff <<< 256) +
             0xbbfffffff87fe8fffff3ffffffffff8bf5ffffffffffffffffffffff3fffffff)
      >>> (5*(k % 168))) &&& 31
  if (((0x00000000000000000000000000000000000005b7c13ea0b2938e7e6f6389817a <<< 512) +
       (0xa681f10b0dfbc0ef193f1687d2da5df055ea9e29b192e9ab5a2bd0cd9a0c29d3 <<< 256) +
       0xe92a79ebc2da2d5ede55b4f83d53b5a6325d9d55998f2ab8c1dfd27965a08864)
      >>> (20*u)) &&& 1048575 = k then u else 31

/-- Coordinate evaluation of the return chart. -/
def bend (i : X) (x : I) := get ntab (fast i 0 (get mtab x))

theorem bend_eq (i : X) : bend i = ⇑(B i) := by
  funext x
  simp [bend,forward_correct,backward_correct,fast_correct,B]

open scoped Classical in
theorem found (i : X) : find (key (B i)) = i.val := by
  rw [← bend_eq]
  exact (by decide +kernel : ∀ u : X, find (key (bend u)) = u.val) i

end Squares

end
end LeanPool.ShortBinaryCodes.General.Peer32
