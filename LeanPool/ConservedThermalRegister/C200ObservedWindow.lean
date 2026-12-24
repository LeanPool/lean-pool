/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200CarryTail

/-! # What the decoder can read in the actual globally normalized charge -/

@[expose] public section

namespace C200.Coding
open U3 C200.Entropy.Pulse
noncomputable section

/-- The emitted low-prefix word is exactly normalization with the carry
produced by the high suffix. No encoder or decoder is given raw carries. -/
theorem prefix_law (a b : ℕ) (x : Fin (a + b) → ℤ) (c : Carry) :
    (fun i : Fin a => (normalize (a + b) x c).1 (i.castAdd b)) =
      (normalize a (fun i => x (i.castAdd b))
          (normalize b (fun j => x (Fin.natAdd a j)) c).2).1 :=
  by
  induction b generalizing c with
  | zero => rfl
  | succ b ih =>
    let y := fun i : Fin (a + b) => x i.castSucc
    let nc := carryStep (x (Fin.last (a + b))) c
    have h := ih y nc
    funext i
    change
      (Fin.snoc (α := fun _ => Bool) (normalize (a + b) y nc).1 _) (i.castAdd (b + 1)) = _
    rw [show i.castAdd (b + 1) = (i.castAdd b).castSucc by rfl, Fin.snoc_castSucc]
    exact congrFun h i

/-- The emitted suffix is its ordinary normalization, independent of the
lower-prefix digits. -/
theorem suffix_law (a b : ℕ) (x : Fin (a + b) → ℤ) (c : Carry) :
    (fun j : Fin b => (normalize (a + b) x c).1 (Fin.natAdd a j)) =
      (normalize b (fun j => x (Fin.natAdd a j)) c).1 :=
  by
  induction b generalizing c with
  | zero => funext i; exact i.elim0
  | succ b ih =>
    let y := fun i : Fin (a + b) => x i.castSucc
    let nc := carryStep (x (Fin.last (a + b))) c
    have h := ih y nc
    funext j
    refine Fin.lastCases ?_ (fun t => ?_) j
    · change
        (Fin.snoc (α := fun _ => Bool) (normalize (a + b) y nc).1 _)
            (Fin.natAdd (m := b + 1) a (Fin.last b)) =
          (Fin.snoc (α := fun _ => Bool) _ _) (Fin.last b)
      rw [show Fin.natAdd (m := b + 1) a (Fin.last b) = Fin.last (a + b) by rfl,
        Fin.snoc_last, Fin.snoc_last]
      rfl
    · change
        (Fin.snoc (α := fun _ => Bool) (normalize (a + b) y nc).1 _)
            (Fin.natAdd (m := b + 1) a t.castSucc) =
          (Fin.snoc (α := fun _ => Bool) _ _) t.castSucc
      rw [show Fin.natAdd (m := b + 1) a t.castSucc = (Fin.natAdd a t).castSucc by rfl,
        Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact congrFun h t

/-- Pull one window's canonical bits out of the actual exported group address.
The ideal normalized window equals the native local window with its actual signed
incoming carry, whether the cut aligns with any special global representation or not. -/
theorem observed_window (a L b : ℕ) (x : Fin (a + L + b) → ℤ) :
    let D := a + L + b
    let inside := fun i : Fin L => (Fin.natAdd a i).castAdd b
    let hi := fun i : Fin b => Fin.natAdd (a + L) i
    let incoming := (normalize b (fun i => x (hi i)) (0, 0)).2
    U3.addr (fun i : Fin L => (addressEquiv D).symm (Q x) (inside i)) =
      Q (fun i => x (inside i)) + residual L L incoming :=
  by
  let xx := fun i : Fin (a + L) => x (i.castAdd b)
  let c := (normalize b (fun i => x (Fin.natAdd (a + L) i)) (0, 0)).2
  have address : (addressEquiv (a + L + b)).symm (Q x) = (normalize (a + L + b) x (0, 0)).1 :=
    by
    apply (addressEquiv _).injective
    rw [Equiv.apply_symm_apply]; exact (local_address _ x).symm
  have lo := prefix_law (a + L) b x (0, 0)
  have cut := suffix_law a L xx c
  change U3.addr _ = _
  rw [address]
  have eq :
    (fun i : Fin L => (normalize (a + L + b) x (0, 0)).1 ((Fin.natAdd a i).castAdd b)) =
      (normalize L (fun i => xx (Fin.natAdd a i)) c).1 :=
    by funext i; exact (congrFun lo (Fin.natAdd a i)).trans (congrFun cut i)
  rw [eq, local_address_with_carry]

/-- Exactly the window of K observable exports (not latent raw rows). -/
def readWindowOutput (a L b k : ℕ) (y : Fin (k + 1) → G (a + L + b)) : Bundle L k := fun j =>
  addr (fun i : Fin L => (addressEquiv _).symm (y j) ((Fin.natAdd a i).castAdd b))

/-- The window extracted from the observed K global charges really is the
claimed diagonal command address + joint raw block noise + native carry shift.
The two coordinates of the shift are the normalization of the actual suffix. -/
theorem observed_block_form (a L b k R : ℕ) (blank : Fin R) (read : Fin (k + 1) → Fin R)
    (cmd : Fin (a + L + b) → Bool) (x : Fin (a + L + b) → Fin R → ℤ) :
    let inside := fun i : Fin L => (Fin.natAdd a i).castAdd b
    let zz := fun (j : Fin (k + 1)) (i : Fin (a + L + b)) =>
      bit (cmd i) + (x i blank - x i (read j))
    let nv := fun (j : Fin (k + 1)) =>
      Q (fun i : Fin L => x (inside i) blank - x (inside i) (read j))
    let c := fun (j : Fin (k + 1)) =>
      (normalize b (fun i => zz j (Fin.natAdd (a + L) i)) (0, 0)).2
    readWindowOutput a L b k (fun j => Q (zz j)) =
      diagonal (addr (cmd ∘ inside)) + nv + fun j => residual L L (c j) :=
  by
  dsimp only
  funext j
  unfold readWindowOutput
  rw [observed_window]
  let u := fun i : Fin L => bit (cmd ((Fin.natAdd a i).castAdd b))
  let v := fun i : Fin L =>
    x ((Fin.natAdd a i).castAdd b) blank - x ((Fin.natAdd a i).castAdd b) (read j)
  change Q (u + v) + _ = Q u + Q v + _
  rw [Q_add]

end
end C200.Coding
