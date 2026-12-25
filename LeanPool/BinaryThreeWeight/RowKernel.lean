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

public import LeanPool.BinaryThreeWeight.PrefixRows
import all LeanPool.BinaryThreeWeight.Layers
import all LeanPool.BinaryThreeWeight.Moments
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Executable checks for necessary conditions on a four-layer prefix.
The bucket table can overapproximate, but must contain every signed row.
The lookup index never has to be injective. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Joint.Check
open Finset

/-- An index for one of the 64 low vectors. -/
abbrev Ix := Fin 64
/-- Read the bits of the index as a six-coordinate binary vector. -/
def vec (i : Ix) : K := fun j => if i.val.testBit j.val then 1 else 0
/-- Encode the low vector with its first coordinate least significant. -/
def code (x : K) : ℕ := (x 0).val + 2*(x 1).val + 4*(x 2).val +
    8*(x 3).val + 16*(x 4).val + 32*(x 5).val
theorem code_vec : ∀ i : Ix, code (vec i) = i.val := by decide +kernel
/-- The equivalence enumerating all low vectors by their six-bit indices. -/
noncomputable def enumK : Ix ≃ K :=
  Equiv.ofBijective vec (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by rw [Fintype.card_fun,ZMod.card,Fintype.card_fin,Fintype.card_fin]; decide⟩
    intro a b h
    exact Fin.ext ((code_vec _).symm.trans ((congrArg code h).trans (code_vec _))))

/-- Projection onto the first high coordinate. -/
def p : Tag := LinearMap.proj 0
/-- Projection onto the second high coordinate. -/
def q : Tag := LinearMap.proj 1
/-- Projection onto the third high coordinate. -/
def u : Tag := LinearMap.proj 2

/-- Four integer entries forming the head or tail of a row. -/
structure Q where
  /-- Row value at tag `0` in `head`, or at `p + q` in `rest`. -/
  a : ℤ
  /-- Row value at tag `p` in `head`, or at `p + u` in `rest`. -/
  b : ℤ
  /-- Row value at tag `q` in `head`, or at `q + u` in `rest`. -/
  c : ℤ
  /-- Row value at tag `u` in `head`, or at `p + q + u` in `rest`. -/
  d : ℤ
  deriving DecidableEq, Repr

/-- Row entries at the zero tag and the three coordinate tags. -/
def head (r : Row) : Q := ⟨r 0,r p,r q,r u⟩
/-- Row entries at the three pairwise tag sums and the sum of all three tags. -/
def rest (r : Row) : Q := ⟨r (p+q),r (p+u),r (q+u),r (p+q+u)⟩

/-- Encode the entries shifted by eight in base seventeen, then convert to a natural number. -/
def Q.key (v : Q) : ℕ :=
  (v.a + 8 + 17 * (v.b + 8 + 17 * (v.c + 8 + 17 * (v.d + 8)))).toNat

/-- A total binary search tree. Validity is checked even for unordered trees. -/
inductive Index where
  | empty
  | node (k : ℕ) (v : List Q) (l r : Index)
/-- Search for the bucket at key `k`, returning the empty list if no matching node is reached. -/
def Index.find (k : ℕ) : Index → List Q
  | .empty => []
  | .node i v l r => if k = i then v else if k < i then find k l else find k r

/-- Combine the mask and the encoded head into a lookup key. -/
def key (m : ℕ) (h : Q) := 90000*m + h.key

/-- The byte indicating which of the eight model values differ from one at `z`. -/
def mask (z : Ix) : ℕ := (masks64 >>> (8*z.val)) &&& 255
where
  /-- All 64 model masks packed into one natural number in increasing byte order. -/
  masks64 :=
    13407807664593970260933393751225071949888214004464485894861776452427578857173384 * 10 ^ 75 +
      576384463091143255487749609682325341239819479990709722930991898314309123222

/-- The mask values used by the completeness check. -/
def types : List ℕ := [0,15,51,60,85,90,102,150,153,165,170,195,204,240,255]

theorem mask_types : ∀ z : Ix, mask z ∈ types := by decide +kernel

private theorem mask_model : ∀ (z : Ix) (j : Fin 8),
    (mask z).testBit j.val = true ↔ model (low (vec z) + high (octet j)) ≠ 1 := by
  decide +kernel

/-- The two signs for a set mask bit and only zero for a clear bit. -/
def options (m i : ℕ) : List ℤ := if m.testBit i then [1,-1] else [0]

/-- All assignments to the specified number of mask bits, in descending bit order. -/
def choices (m : ℕ) : ℕ → List (List ℤ)
  | 0 => [[]]
  | n+1 => (options m n).flatMap fun x => (choices m n).map (x :: ·)

/-- Compute the row head and tail from eight entries, using zeros for other list lengths. -/
def build : List ℤ → Q × Q
  | [h,g,f,e,d,c,b,a] =>
    (⟨a+b+c+d+e+f+g+h,a-b+c-d+e-f+g-h,a+b-c-d+e+f-g-h,a+b+c+d-e-f-g-h⟩,
     ⟨a-b-c+d+e-f-g+h,a-b+c-d-e+f-g+h,a+b-c-d-e-f+g+h,a-b-c+d-e+f+g-h⟩)
  | _ => (⟨0,0,0,0⟩,⟨0,0,0,0⟩)

/-- Check that every enumerated assignment has its tail in the bucket for its head. -/
def complete (idx : Index) : Bool :=
  types.all fun m => (choices m 8).all fun v =>
    let w := build v
    decide (w.2 ∈ idx.find (key m w.1))

private noncomputable def firstN (a : B → ℤ) : ℕ → List ℤ
  | 0 => []
  | n+1 => a (octet ⟨n%8,by omega⟩) :: firstN a n

private theorem built (r : Row) (a : B → ℤ) (hr : ∀ b, r b = ∑ t, a t * bitSign (b t)) :
    build (firstN a 8) = (head r, rest r) := by
  let A := a 0
  let B₁ := a e₁
  let C := a e₂
  let D := a (e₁+e₂)
  let E := a e₃
  let F := a (e₁+e₃)
  let G := a (e₂+e₃)
  let H := a (e₁+e₂+e₃)
  change build [H,G,F,E,D,C,B₁,A] = _
  simp only [build,head,rest,hr,eight]
  apply Prod.ext <;> dsimp only <;> congr 1
  all_goals
    simp +decide [e₁,e₂,e₃,bitSign,A,B₁,C,D,E,F,G,H]
  all_goals ring

theorem from_row {s : ℤ} {z : Ix} (nz : z ≠ 0) {r : Row}
    (adm : admissible s (vec z) r) :
    ∃ v ∈ choices (mask z) 8, build v = (head r, rest r) := by
  have e0 : vec 0 = 0 := by funext i; simp [vec]
  have ne : vec z ≠ 0 := fun h => nz (enumK.injective (show vec z = vec 0 from h.trans e0.symm))
  rw [admissible,ite_eq_right ne] at adm
  obtain ⟨a,ha,hr⟩ := adm
  have mem (n : ℕ) (hn : n ≤ 8) : firstN a n ∈ choices (mask z) n := by
    induction n with
    | zero => exact List.mem_singleton_self _
    | succ n ih =>
      rw [choices,firstN]
      refine List.mem_flatMap.mpr ⟨_,?_,List.mem_map.mpr ⟨_,ih (by omega),rfl⟩⟩
      let i : Fin 8 := ⟨n,by omega⟩
      rw [show (⟨n%8,by omega⟩ : Fin 8) = i from Fin.ext (Nat.mod_eq_of_lt (by omega))]
      have h := ha (octet i)
      have e := mask_model z i
      change (mask z).testBit n = true ↔ _ at e
      by_cases k : model (low (vec z) + high (octet i)) = 1
      · have : (mask z).testBit n = false := Bool.eq_false_iff.mpr (fun y => e.mp y k)
        rw [ite_eq_left k] at h
        simp only [options,this,Bool.false_eq_true,ite_false,List.mem_singleton]
        exact h
      rw [ite_eq_right k] at h
      simp only [options,e.mpr k,ite_true,List.mem_cons,List.not_mem_nil,or_false]
      exact h
  exact ⟨_,mem 8 le_rfl,built r a hr⟩

theorem lookup {idx : Index} (valid : complete idx = true) {s : ℤ}
    {z : Ix} (nz : z ≠ 0) {r : Row} (adm : admissible s (vec z) r) :
    rest r ∈ idx.find (key (mask z) (head r)) := by
  obtain ⟨v,hv,he⟩ := from_row nz adm
  have b := List.all_eq_true.mp (List.all_eq_true.mp valid _ (mask_types z)) _ hv
  simpa only [he,decide_eq_true_eq] using b

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Check
