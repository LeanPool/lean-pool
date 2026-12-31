/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MovingModulusReturns.ReturnDefs

public section

/-!
# Integer shooting on a closed interval

The forcing term is indexed by the first of the three positions in a step.
Only offsets from the left endpoint are converted to natural numbers.
-/

namespace ReturnWindow
open CarryBridge

private def shotPair (g : Int → Int) (s a b : Int) : Nat → Int × Int
  | 0 => (a, b)
  | n+1 =>
    let p := shotPair g s a b n
    (p.2, p.1 + p.2 - g (s+(n:Int)))

/-- Solve the initial value problem with arbitrary integer forcing. -/
theorem initialShot (g : Int → Int) (s t a b : Int) :
    ∃ f : Int → Int, Rec s t f g ∧ f s = a ∧ f (s+1) = b := by
  let f := fun i : Int => (shotPair g s a b (i-s).toNat).1
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i lo _
    let n := (i-s).toNat
    have hi : s+(n:Int) = i := by dsimp only [n]; omega
    have h1 : (i+1-s).toNat = n+1 := by dsimp only [n]; omega
    have h2 : (i+2-s).toNat = n+2 := by dsimp only [n]; omega
    dsimp only [f]
    rw [h1, h2]
    let p := shotPair g s a b n
    change p.1 + p.2 - (p.1 + p.2 - g (s+(n:Int))) = g i
    rw [hi]
    omega
  · change (shotPair g s a b (s-s).toNat).1 = a
    rw [show (s-s).toNat = 0 by omega] <;> rfl
  · change (shotPair g s a b (s+1-s).toNat).1 = b
    rw [show (s+1-s).toNat = 1 by omega] <;> rfl

/-- Two solutions with the same forcing differ by a homogeneous solution.
The basis used here includes the left endpoint without a negative index. -/
theorem Rec.initialDifference {s t i : Int} {f y g : Int → Int}
    (hf : Rec s t f g) (hy : Rec s t y g) (lo : s ≤ i) (hi : i ≤ t) :
    f i - y i =
      (f s - y s) * F ((i-s).toNat+1) +
      (f (s+1) - y (s+1) - (f s - y s)) * F (i-s).toNat := by
  let d := fun j : Int => f j - y j
  let A := d s
  let B := d (s+1) - A
  let v := fun n : Nat => A * F (n+1) + B * F n
  have step : ∀ j, s ≤ j → j+2 ≤ t → d (j+2) = d j + d (j+1) := by
    intro j sj jt
    have h := hf j sj jt
    have k := hy j sj jt
    dsimp only [d]
    omega
  have v0 : d s = v 0 := by
    change d s = d s * 1 + B * 0
    rw [Int.mul_one, Int.mul_zero, Int.add_zero]
  have v1 : d (s+1) = v 1 := by
    change d (s+1) = d s * 1 + (d (s+1) - d s) * 1
    rw [Int.mul_one, Int.mul_one]
    omega
  have vs : ∀ n : Nat, v (n+2) = v n + v (n+1) := by
    intro n
    have f3 : F (n+3) = F (n+1) + F (n+2) := fstep (n+1)
    change A * F (n+3) + B * F (n+2) =
      (A * F (n+1) + B * F n) + (A * F (n+2) + B * F (n+1))
    rw [f3, fstep n]
    simp only [Int.mul_add]
    omega
  have pair : ∀ n : Nat, s+(n:Int) ≤ t →
      d (s+(n:Int)) = v n ∧
      (s+(n:Int)+1 ≤ t → d (s+(n:Int)+1) = v (n+1)) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [show s+((0:Nat):Int) = s by omega]
      exact ⟨v0, fun _ => v1⟩
    | succ n ih =>
      intro hn
      obtain ⟨h0, h1⟩ := ih (by omega)
      have hh := h1 (by omega)
      rw [show s+((n+1:Nat):Int) = s+(n:Int)+1 by omega]
      refine ⟨hh, ?_⟩
      intro ht
      rw [show s+(n:Int)+1+1 = s+(n:Int)+2 by omega,
          step (s+(n:Int)) (by omega) (by omega), h0, hh, vs n]
  have h := (pair (i-s).toNat (by omega)).1
  rw [show s+((i-s).toNat:Int) = i by omega] at h
  exact h

/-- Changing only the second initial value changes the value at distance
n by exactly the initial change times F n. -/
theorem Rec.headDelta {s t i : Int} {f y g : Int → Int}
    (hf : Rec s t f g) (hy : Rec s t y g) (same : f s = y s)
    (lo : s ≤ i) (hi : i ≤ t) :
    f i - y i = (f (s+1) - y (s+1)) * F (i-s).toNat := by
  have h := Rec.initialDifference hf hy lo hi
  have h0 : f s - y s = 0 := by omega
  rw [h0, Int.zero_mul, Int.zero_add, Int.sub_zero] at h
  exact h

/-- Multiply both endpoint data and the forcing by the Fibonacci
denominator. Starting the scaled orbit at the unscaled endpoint error
in its second position corrects the right endpoint exactly. -/
theorem shootScaled {s t r u : Int} (st : s < t) (g : Int → Int) :
    let W := F (t-s).toNat
    ∃ z : Int → Int, Rec s t z (fun i => g i * W) ∧ z s = r*W ∧ z t = u*W := by
  let W := F (t-s).toNat
  obtain ⟨f, hf, f0, f1⟩ := initialShot g s t r 0
  obtain ⟨z, hz, z0, z1⟩ :=
    initialShot (fun i => g i * W) s t (r*W) (u - f t)
  have scaled : Rec s t (fun i => f i * W) (fun i => g i * W) := by
    intro i lo hi
    change f i * W + f (i+1) * W - f (i+2) * W = g i * W
    rw [← Int.add_mul, ← Int.sub_mul, hf i lo hi]
  have same : z s = f s * W := by rw [z0, f0]
  have h := Rec.headDelta hz scaled same (i := t) (by omega) (by omega)
  change z t - f t * W = (z (s+1) - f (s+1) * W) * W at h
  rw [z1, f1, Int.zero_mul, Int.sub_zero, Int.sub_mul] at h
  refine ⟨z, hz, z0, ?_⟩
  change z t = u * W
  omega

theorem shoot {s t q r u : Int} (st : s < t) :
    let W := F (t-s).toNat
    ∃ z : Int → Int, Rec s t z (carry (q*W)) ∧ z s = r*W ∧ z t = u*W := by
  let W := F (t-s).toNat
  obtain ⟨z, hz, left, right⟩ := shootScaled (r := r) (u := u) st (carry q)
  refine ⟨z, ?_, left, right⟩
  intro i lo hi
  have h := hz i lo hi
  change z i + z (i+1) - z (i+2) = q * bit (i+2) * W at h
  change z i + z (i+1) - z (i+2) = q * W * bit (i+2)
  rw [h, Int.mul_assoc q (bit (i+2)) W, Int.mul_assoc q W,
      Int.mul_comm (bit (i+2)) W]

end ReturnWindow
