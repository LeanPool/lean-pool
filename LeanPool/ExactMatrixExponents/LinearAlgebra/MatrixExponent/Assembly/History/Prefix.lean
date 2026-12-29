/-
Copyright (c) 2026 the original authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
/- Modified by Lean Pool contributors for this port. -/
module

public import LeanPool.ExactMatrixExponents.LinearAlgebra.MatrixExponent.Spectral.Path
public import Mathlib.Data.Fintype.EquivFin
public import LeanPool.ExactMatrixExponents.LinearAlgebra.MatrixExponent.Spectral.Rule
public import Mathlib.Data.Nat.Log
public import LeanPool.ExactMatrixExponents.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
public import LeanPool.ExactMatrixExponents.LinearAlgebra.MatrixExponent.Assembly.History.Dense
public import LeanPool.ExactMatrixExponents.LinearAlgebra.MatrixExponent.Assembly.History.Entry
public import LeanPool.ExactMatrixExponents.LinearAlgebra.MatrixExponent.Transcript.Match.Reciprocal
public import LeanPool.ExactMatrixExponents.LinearAlgebra.MatrixExponent.Assembly.History.Checks

/-! # Eliminating the private join variables of a routed wire -/

@[expose] public section

noncomputable section
namespace MatrixMultiplicationAllFields.MatrixExponent.Spectral.Packet.Rule

variable {K S E X Y : Type} [Field K] [Fintype S] [Fintype E] [Fintype X] [Fintype Y]

open Classical in
/-- If nonzero contributions force a single setting of every local
joining bit, the serial sum is the product at that setting. -/
theorem series_eval {a b c : E → S} {W : X → S × S} {U : Y → S × S}
    (hf : Rule K (fun e => (a e, b e)) (fun _ : Unit => W))
    (hg : Rule K (fun e => (b e, c e)) (fun _ : Unit => U))
    (v : S) (x y : E → Bool) (u : X ⊕ Y → Bool) (k : E → Bool)
    (hp : ∀ t, hf.entry () v x t (u ∘ Sum.inl) ≠ 0 → hg.entry () v t y (u ∘ Sum.inr) ≠ 0 →
      ∀ e, b e = v → t e = k e) :
    (hf.series hg).entry () v x y u =
      hf.entry () v x k (u ∘ Sum.inl) * hg.entry () v k y (u ∘ Sum.inr) := by
  let T := {e // b e = v}
  let fill (t : T → Bool) (e : E) := if h : b e = v then t ⟨e, h⟩ else false
  let z (e : T) := k e.val
  change (∑ t, hf.entry () v x (fill t) (u ∘ Sum.inl) * hg.entry () v (fill t) y (u ∘ Sum.inr)) = _
  rw [Fintype.sum_eq_single z]
  · have he (e) (h : b e = v) : fill z e = k e := by simp [fill, h, z]
    apply congrArg₂ (· * ·)
    · exact hf.local' _ _ _ _ _ _ _ _ (fun _ _ => rfl) he (fun _ _ => rfl)
    · exact hg.local' _ _ _ _ _ _ _ _ he (fun _ _ => rfl) (fun _ _ => rfl)
  · intro t ht
    by_contra hn
    apply ht
    funext e
    have hh := hp (fill t) (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn) e.val e.property
    simpa only [fill, dite_eq_left e.property] using hh

open Classical in
theorem path_entry (D : ℕ → E → S) (n : ℕ) (v : S) (x y : E → Bool) (z : Fin n × E → Bool) :
    (Rule.path K D n).entry () v x y z =
      if ∀ (i : Fin (n + 1)) e, D i.val e = v →
        Fin.cons (α := fun _ => E → Bool) x (Function.curry z) i e =
          Fin.snoc (α := fun _ => E → Bool) (Function.curry z) y i e then 1 else 0 := rfl

open Classical in
theorem path_head (D : ℕ → E → S) {n : ℕ} (v : S) (x y : E → Bool) (z : Fin (n + 1) × E → Bool)
    (hn : (Rule.path K D (n + 1)).entry () v x y z ≠ 0) (e : E) (he : D 0 e = v) :
    x e = z (0, e) := by
  rw [path_entry] at hn
  split at hn
  · rename_i h
    simpa [Fin.snoc] using h 0 e he
  · contradiction

end MatrixMultiplicationAllFields.MatrixExponent.Spectral.Packet.Rule
end

/-
# Products of trivalent tables on named bits

Collect all factors with the same ordered triple of inputs by
pointwise multiplication. Over a finite field the resulting table
of coefficients has a cubic description length.
-/

noncomputable section
namespace MatrixMultiplicationAllFields.MatrixExponent.Assembly.History.Reset

open Finset
variable (F J : Type) [Field F] [Fintype J]

open Classical in
/-- The indexing data represented by `Fin 3 → Option J`. -/
abbrev Triple := Fin 3 → Option J
open Classical in
/-- The indexing data represented by `Triple J → (Fin 3 → Bool) → F`. -/
abbrev Tables := Triple J → (Fin 3 → Bool) → F
open Classical in
/-- Computes the read bit by the application `s.elim false x`. -/
def readBit (x : J → Bool) (s : Option J) : Bool := s.elim false x

open Classical in
/-- The product of `c j (readBit J x ∘ j)` indexed by `j`. -/
def evaluate (c : Tables F J) (x : J → Bool) := ∏ j, c j (readBit J x ∘ j)

open Classical in
/-- Builds `Submonoid ((J → Bool) → F) where carrier` with the specified `carrier`, `one_mem'`,
`mul_mem'`. -/
def simple : Submonoid ((J → Bool) → F) where
  carrier := Set.range (evaluate F J)
  one_mem' := ⟨1, by ext; simp [evaluate]⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, by ext; simp [evaluate, prod_mul_distrib]⟩

open Classical in
/-- The quantity computed by `(Fintype.card J + 1) ^ 3 * 8 * Nat.clog 2 (Fintype.card F)`. -/
def tripleCost [Fintype F] := (Fintype.card J + 1) ^ 3 * 8 * Nat.clog 2 (Fintype.card F)

omit [Field F] in
open Classical in
theorem triple_bound [Fintype F] : Fintype.card (Tables F J) ≤ 2 ^ tripleCost F J := by
  simp only [Tables, Triple, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
    Fintype.card_bool]
  unfold tripleCost
  rw [mul_comm _ (Nat.clog _ _), pow_mul (2 : ℕ), ← pow_mul]
  rw [mul_comm (2 ^ 3)]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _

variable {F J}

open Classical in
theorem one_table (j : Triple J) (g : (Fin 3 → Bool) → F) :
    (fun x => g (readBit J x ∘ j)) ∈ simple F J := by
  refine ⟨fun k z => if k = j then g z else 1, ?_⟩
  ext x
  simp [evaluate]

open Classical in
theorem local_table {I : Type} [Fintype I] (f : (J → Bool) → F) (a : I → Option J)
    (hb : Fintype.card I ≤ 3)
    (hf : ∀ x y, (∀ j, readBit J x (a j) = readBit J y (a j)) → f x = f y) :
    f ∈ simple F J := by
  obtain ⟨e⟩ : Nonempty (I ↪ Fin 3) := Function.Embedding.nonempty_of_card_le (by simpa using hb)
  let addr := Function.extend e a (fun _ => none)
  let pull (x : J → Bool) := readBit J x ∘ addr
  have he (x y : J → Bool) (h : pull x = pull y) : f x = f y := by
    apply hf
    intro i
    simpa only [pull, Function.comp_apply, addr, e.injective.extend_apply] using congrFun h (e i)
  let k (t : Fin 3 → Bool) := f (Function.invFun pull t)
  have h := one_table addr k
  convert h using 1
  funext x
  exact he _ _ (Function.invFun_eq ⟨x, rfl⟩).symm

open Classical in
theorem prod_simple {I : Type} (S : Finset I) (f : I → (J → Bool) → F)
    (hf : ∀ i ∈ S, f i ∈ simple F J) :
    (fun x => ∏ i ∈ S, f i x) ∈ simple F J := by
  convert (simple F J).prod_mem hf using 1
  ext
  exact (Finset.prod_apply ..).symm

open Classical in
theorem check_simple (a b : Option J) :
    (fun x => if readBit J x a = readBit J x b then (1 : F) else 0) ∈ simple F J :=
  one_table ![a, b, none] (fun t => if t 0 = t 1 then 1 else 0)

end MatrixMultiplicationAllFields.MatrixExponent.Assembly.History.Reset
end

/- # A local description of a reset station -/

noncomputable section
namespace MatrixMultiplicationAllFields.MatrixExponent.Assembly.History.Reset

open Coloring
variable {F : Type} [Field F]

open scoped Classical in
/-- Indexes the addr by the coordinates of `B e ⊕ B e`. -/
abbrev Addr (e : ℕ) := B e ⊕ B e
open scoped Classical in
/-- Indexes the control by the coordinates of `Bool × B S.k × (B S.e → Addr e)`. -/
abbrev Control (S : Scheme F) (e : ℕ) := Bool × B S.k × (B S.e → Addr e)
open scoped Classical in
/-- Indexes the shape by the coordinates of `Fin (2 ^ e + 1) × (B e → Control S e) × Tables F
(Addr e)`. -/
abbrev Shape (S : Scheme F) (e : ℕ) := Fin (2 ^ e + 1) × (B e → Control S e) × Tables F (Addr e)
open scoped Classical in
/-- Indexes the recipe by the coordinates of `Shape S e × (B e → B S.ℓ)`. -/
abbrev Recipe (S : Scheme F) (e : ℕ) := Shape S e × (B e → B S.ℓ)

variable {S : Scheme F} {e : ℕ}

open scoped Classical in
/-- In the case `.inl i, j`, this construction gives `x i j`. -/
def fetch {n u : ℕ} (x : B e → ℕ → Bool) (y : Fin n × Fin u → Bool) : Addr e → ℕ → Bool
  | .inl i, j => x i j
  | .inr i, j => if h : i.val < n ∧ j < u then y (⟨i, h.1⟩, ⟨j, h.2⟩) else false

open scoped Classical in
/-- Returns `(S.decode (o.symm t)).value c.2.1 (fun i j => f (c.2.2 i) j.val)` when `c.1` holds,
and `1` otherwise. -/
def prior (o : B S.ℓ ≃ B S.ℓ) (c : Control S e) (t : B S.ℓ) (f : Addr e → ℕ → Bool) : F :=
  if c.1 then (S.decode (o.symm t)).value c.2.1 (fun i j => f (c.2.2 i) j.val) else 1

open scoped Classical in
/-- The run of type `F` for the given inputs. -/
def run (o : B S.ℓ ≃ B S.ℓ) (u : ℕ) (r : Recipe S e) (x : B e → ℕ → Bool) : F :=
  ∑ y : Fin r.1.1.val × Fin u → Bool,
    (∏ i : B e, prior o (r.1.2.1 i) (r.2 i) (fetch x y)) *
      ∏ j : Fin u, evaluate F (Addr e) r.1.2.2 (fun i => fetch x y i j.val)

end MatrixMultiplicationAllFields.MatrixExponent.Assembly.History.Reset
end

/-
# Canonical labels for reset tables

A recipe stores fixed-size controls and the old labels at their actual
bit lengths. Choosing the least label for a function makes the emitted
record independent of the recipe witnessing its length bound.
-/

noncomputable section
namespace MatrixMultiplicationAllFields.MatrixExponent.Assembly.History.Reset

open Coloring

variable {F : Type} [Fintype F] (S : Scheme F) (e : ℕ)

open scoped Classical in
/-- The quantity computed by `e + 1 + 2 ^ e * (1 + S.k + 2 ^ S.e * (e + 1)) + tripleCost F (Addr
e)`. -/
def shapeWidth := e + 1 + 2 ^ e * (1 + S.k + 2 ^ S.e * (e + 1)) + tripleCost F (Addr e)
open scoped Classical in
/-- The quantity computed by `shapeWidth S e + 2 ^ e * Dense.used S.ℓ`. -/
def overhead := shapeWidth S e + 2 ^ e * Dense.used S.ℓ

open scoped Classical in
private theorem card_addr : Fintype.card (Addr e) = 2 ^ (e + 1) := by
  simp only [Addr, B, Fintype.card_sum, Fintype.card_fin, pow_succ, mul_two]

omit [Fintype F] in
open scoped Classical in
private theorem card_control : Fintype.card (Control S e) = 2 ^ (1 + S.k + 2 ^ S.e * (e + 1)) := by
  simp only [Control, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, card_addr, B,
    Fintype.card_fin]
  rw [← pow_mul, mul_comm (e + 1), pow_add, pow_add, pow_one, mul_assoc]

omit [Fintype F] in
open scoped Classical in
private theorem card_controls : Fintype.card (B e → Control S e) = 2 ^ (2 ^ e * (1 + S.k
    + 2 ^ S.e * (e + 1))) := by
  rw [Fintype.card_fun, card_control, ← pow_mul, mul_comm]
  simp only [B, Fintype.card_fin]

open scoped Classical in
private theorem prod_bound (A B C : Type) [Fintype A] [Fintype B] [Fintype C] (a b c : ℕ)
    (ha : Fintype.card A ≤ 2 ^ a) (hb : Fintype.card B ≤ 2 ^ b) (hc : Fintype.card C ≤ 2 ^ c) :
    Fintype.card (A × B × C) ≤ 2 ^ (a + b + c) := by
  rw [Fintype.card_prod, Fintype.card_prod, pow_add, pow_add, mul_assoc]
  exact Nat.mul_le_mul ha (Nat.mul_le_mul hb hc)

open scoped Classical in
private theorem tables_bound (J : Type) [Fintype J] (I : Fintype (Tables F J)) :
    @Fintype.card _ I ≤ 2 ^ tripleCost F J := by
  convert! triple_bound F J using 2

open scoped Classical in
theorem shape_bound : Fintype.card (Shape S e) ≤ 2 ^ shapeWidth S e := by
  have hn : Fintype.card (Fin (2 ^ e + 1)) ≤ 2 ^ (e + 1) := by
    rw [Fintype.card_fin, pow_succ, mul_two]
    exact Nat.add_le_add_left (Nat.two_pow_pos _) _
  exact prod_bound _ _ _ _ _ _ hn (card_controls S e).le (tables_bound (Addr e) inferInstance)

open scoped Classical in
/-- Embeds `Shape S e` into `B (shapeWidth S e)`. -/
def shapeCode : Shape S e ↪ B (shapeWidth S e) :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (shape_bound S e))

variable {S e}

open scoped Classical in
/-- The value specified by `Dense.pack (shapeCode S e r.1, r.2)`. -/
def recipeCode (r : Recipe S e) := Dense.pack (shapeCode S e r.1, r.2)

open scoped Classical in
private theorem recipeCode_inj : Function.Injective (recipeCode (S := S) (e := e)) := by
  intro r s h
  obtain ⟨ha, hb⟩ := Prod.mk.inj (Dense.injective h)
  exact Prod.ext ((shapeCode S e).injective ha) hb

open scoped Classical in
theorem recipe_length (r : Recipe S e) :
    Dense.used (recipeCode r) ≤ overhead S e + Dense.cost r.2 := by
  simpa only [recipeCode, overhead, Dense.header, B, Fintype.card_fin] using
    Dense.length (shapeCode S e r.1, r.2)

variable [Field F] (o : B S.ℓ ≃ B S.ℓ) (u cap : ℕ)

open scoped Classical in
/-- The value specified by `run o u (Function.invFun (recipeCode (S := S) (e := e)) c.val)`. -/
def decoder (c : B cap) : (B e → ℕ → Bool) → F :=
  run o u (Function.invFun (recipeCode (S := S) (e := e)) c.val)

variable (target : (B e → ℕ → Bool) → F)

open scoped Classical in
/-- The subset of all indices on which the defining predicate holds. -/
def candidates := Finset.univ.filter (fun c : B cap => decoder o u cap c = target)

open scoped Classical in
/-- Returns `(candidates o u cap target).min' h` when `h : (candidates o u cap target).Nonempty`
holds, and `0` otherwise. -/
def canonical : B cap :=
  if h : (candidates o u cap target).Nonempty then (candidates o u cap target).min' h else 0

variable {o u cap target}

open scoped Classical in
theorem canonical_spec (r : Recipe S e) (hr : run o u r = target)
    (hc : overhead S e + Dense.cost r.2 ≤ cap) :
    decoder o u cap (canonical o u cap target) = target ∧
      Dense.used (canonical o u cap target).val ≤ overhead S e + Dense.cost r.2 := by
  let c : B cap := ⟨recipeCode r, Dense.used_le.mp ((recipe_length r).trans hc)⟩
  let t := candidates o u cap target
  have ht : c ∈ t := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change run o u (Function.invFun recipeCode (recipeCode r)) = target
    rw [Function.leftInverse_invFun recipeCode_inj r]
    exact hr
  have hn : t.Nonempty := ⟨c, ht⟩
  have he : canonical o u cap target = t.min' hn := dite_eq_left hn
  rw [he]
  refine ⟨(Finset.mem_filter.mp (t.min'_mem hn)).2, Dense.used_le.mpr ?_⟩
  exact lt_of_le_of_lt (t.min'_le c ht) (Dense.used_le.mp (recipe_length r))

end MatrixMultiplicationAllFields.MatrixExponent.Assembly.History.Reset
end

/-
# Short tags for a contracted table

Keep the short pointer rows intact. Only the recursively generated
labels need variable-length packing. Unoccupied slots use the zero
tag and so consume no tag bits.
-/

noncomputable section
namespace MatrixMultiplicationAllFields.MatrixExponent.Assembly.History
open Coloring
variable {F A T : Type} {m e l s d : ℕ}

namespace Dense

open scoped Classical in
/-- The indexed operation `((code m e 0 s d).serial (c.1, fun i => ((c.2 i).1, 0, (c.2 i).2.2)),
fun i => (c.2 i).2.1)`. -/
def split (c : (code m e l s d).obj) : B (code m e 0 s d).width × (B m → B l) :=
  ((code m e 0 s d).serial (c.1, fun i => ((c.2 i).1, 0, (c.2 i).2.2)), fun i => (c.2 i).2.1)

open scoped Classical in
private theorem split_inj : Function.Injective (split (m := m) (e := e) (l := l) (s := s) (d := d))
    := by
  intro x y h
  obtain ⟨a, b⟩ := Prod.mk.inj h
  obtain ⟨u, v⟩ := Prod.mk.inj ((code m e 0 s d).serial.injective a)
  refine Prod.ext u (funext fun i => ?_)
  have he := congrFun v i
  exact Prod.ext (Prod.mk.inj he).1 (Prod.ext (congrFun b i) (Prod.mk.inj (Prod.mk.inj he).2).2)

open scoped Classical in
/-- Computes the index by the application `pack (split c)`. -/
def index (c : (code m e l s d).obj) := pack (split c)

open scoped Classical in
theorem index_inj : Function.Injective (index (m := m) (e := e) (l := l) (s := s) (d := d)) :=
  injective.comp split_inj

open scoped Classical in
/-- The quantity computed by `(code m e 0 s d).width + 2 ^ m * used l`. -/
def overhead (m e l s d : ℕ) := (code m e 0 s d).width + 2 ^ m * used l

open scoped Classical in
theorem index_length (c : (code m e l s d).obj) :
    used (index c) ≤ overhead m e l s d + ∑ i, used ((c.2 i).2.1).val := by
  simpa only [index, overhead, header, cost, split, B, Fintype.card_fin] using length (split c)

open scoped Classical in
/-- Only tags below the chosen limit are requested. On other inputs
the computation may return a dummy value. -/
def encode (q : ℕ) (c : (code m e l s d).obj) : B q :=
  if h : index c < 2 ^ q then ⟨index c, h⟩ else 0

open scoped Classical in
/-- Computes the unpack by the application `Function.invFun index v.val`. -/
def unpack (q : ℕ) (v : B q) : (code m e l s d).obj :=
  Function.invFun index v.val

open scoped Classical in
theorem encode_val {q : ℕ} {c : (code m e l s d).obj} (h : used (index c) ≤ q) :
    (encode q c).val = index c := by simp [encode, used_le.mp h]

open scoped Classical in
theorem unpack_encode {q : ℕ} {c : (code m e l s d).obj} (h : used (index c) ≤ q) :
    unpack q (encode q c) = c := by
  rw [unpack, encode_val h]
  exact Function.leftInverse_invFun index_inj c

end Dense

namespace Packed
variable [Fintype A] (p : Packed A T e l s d) (g : A ↪ B m) (f : T ↪ B e)

open scoped Classical in
theorem index_length :
    Dense.used (Dense.index (p.encode g f)) ≤
      Dense.overhead m e l s d + ∑ i, Dense.used (p.tag i).val := by
  refine (Dense.index_length _).trans_eq (congrArg _ ?_)
  symm
  refine Fintype.sum_of_injective g g.injective _ _ ?_ ?_
  · intro j hj
    simp only [encode, Function.extend_apply' _ _ _ hj]
    exact Dense.used_zero
  · intro i
    rw [store]

open scoped Classical in
theorem unpack_encode {q : ℕ} (h : Dense.overhead m e l s d + (∑ i, Dense.used (p.tag i).val) ≤ q) :
    Dense.unpack q (Dense.encode q (p.encode g f)) = p.encode g f :=
  Dense.unpack_encode ((p.index_length g f).trans h)

end Packed
end MatrixMultiplicationAllFields.MatrixExponent.Assembly.History
end

/-
# Local records for a wire-saving step

The decoder reads only the block record. Global names appear in the
host's common neighbor array. The vacant record has no arguments
and weight one, including in positive characteristic.
-/

noncomputable section
namespace MatrixMultiplicationAllFields.MatrixExponent.Assembly.History.Post
open Coloring

open scoped Classical in
/-- Extend a record to a padded position, using its vacant value outside the original range. -/
def extendRecord {A X Y T : Type*} (vertex : A → X × Y × B 0)
    (localRecord : A → T) (vacant : T) (x : X) (y : Y) : T :=
  Function.extend vertex localRecord (fun _ => vacant) (x, y, 0)

private theorem paddedVertex {X Y : Type*} (v : X × Y × B 0) :
    (v.1, v.2.1, (0 : B 0)) = v :=
  Prod.ext rfl (Prod.ext rfl (Fin.eq_zero _).symm)

theorem extendRecord_at {A X Y T : Type*} (vertex : A ↪ X × Y × B 0)
    (localRecord : A → T) (vacant : T) (v : A) :
    extendRecord vertex localRecord vacant (vertex v).1 (vertex v).2.1 = localRecord v := by
  classical
  unfold extendRecord
  rw [paddedVertex]
  exact vertex.injective.extend_apply _ _ v

theorem extendRecord_vacant {A X Y T : Type*} (vertex : A → X × Y × B 0)
    (localRecord : A → T) (vacant : T) (v : X × Y × B 0) (outside : v ∉ Set.range vertex) :
    extendRecord vertex localRecord vacant v.1 v.2.1 = vacant := by
  classical
  unfold extendRecord
  rw [paddedVertex]
  exact Function.extend_apply' _ _ _ outside

/-- Length index, direction, attached flag, neighbor slot, peer slot. -/
abbrev field (d e ℓ : ℕ) : Format :=
  .pair (.addr ℓ) (.pair .bit (.pair .bit (.pair (.addr d) (.addr e))))

/-- The value specified by `.pair .bit (.pair (.vec e (field d e ℓ)) Y)`. -/
abbrev record (d e ℓ : ℕ) (Y : Format) : Format :=
  .pair .bit (.pair (.vec e (field d e ℓ)) Y)

theorem width_record (d e ℓ : ℕ) (Y : Format) :
    (record d e ℓ Y).width = 1 + (2 ^ e * (ℓ + (1 + (1 + (d + e)))) + Y.width) := by
  simp [record, field]

variable {F : Type} [Field F] {m d h e l s ℓ a : ℕ} {Y : Format}

/-- The value specified by `(0, false, false, 0, 0)`. -/
abbrev unused : (field d e ℓ).obj := (0, false, false, 0, 0)

/-- The indexed operation `(false, fun _ => unused, Y.serial.symm 0)`. -/
def vacant : (record d e ℓ Y).obj := (false, fun _ => unused, Y.serial.symm 0)

/-- Builds `Pattern F d 0 e where width _ t` with the specified `width`, `direction`, `peer`,
`value`. -/
def pattern (M : Menu F l s ℓ) (unpack : Y.obj → (code a e l s ℓ).obj)
    (r : (record d e ℓ Y).obj) : Pattern F d 0 e where
  width _ t := M.length (r.2.1 t).1
  direction _ t := (r.2.1 t).2.1
  peer _ t := if (r.2.1 t).2.2.1 then some ((r.2.1 t).2.2.2.1, 0, (r.2.1 t).2.2.2.2) else none
  value _ x := if r.1 then M.decode (fun t => M.length (r.2.1 t).1) (unpack r.2.2) (fun i
    => x i.1 i.2) else 1

/-- Uses `⟨m, d, h, 0, e, (record d e ℓ Y).width, pattern M unpack ∘ (record d e ℓ
Y).serial.symm⟩` as the representation. -/
abbrev scheme (m d h e : ℕ) (Y : Format) (M : Menu F l s ℓ)
    (unpack : Y.obj → (code a e l s ℓ).obj) : Scheme F :=
  ⟨m, d, h, 0, e, (record d e ℓ Y).width, pattern M unpack ∘ (record d e ℓ Y).serial.symm⟩

/-- Evaluates `(nav v, (record d e ℓ Y).serial ∘ R v)` at the input `v`. -/
def write (M : Menu F l s ℓ) (unpack : Y.obj → (code a e l s ℓ).obj)
    (nav : B m → B d → B m) (R : B m → B h → (record d e ℓ Y).obj) :
    (scheme m d h e Y M unpack).format.obj :=
  fun v => (nav v, (record d e ℓ Y).serial ∘ R v)

theorem read_write (M : Menu F l s ℓ) (unpack : Y.obj → (code a e l s ℓ).obj)
    (nav : B m → B d → B m) (R : B m → B h → (record d e ℓ Y).obj)
    (v : (scheme m d h e Y M unpack).Vtx) :
    (scheme m d h e Y M unpack).pattern (write M unpack nav R) v = pattern M unpack (R v.1 v.2.1) :=
  congrArg (pattern M unpack) ((record d e ℓ Y).serial.symm_apply_apply (R v.1 v.2.1))

theorem table_eq (M : Menu F l s ℓ) (unpack : Y.obj → (code a e l s ℓ).obj)
    (out : (scheme m d h e Y M unpack).format.obj)
    (v : (scheme m d h e Y M unpack).Vtx) (r : (record d e ℓ Y).obj)
    (hr : (scheme m d h e Y M unpack).pattern out v = pattern M unpack r)
    (x : (scheme m d h e Y M unpack).LocalPin out v → Bool) :
    (scheme m d h e Y M unpack).table out v x = if r.1 then
      M.decode (fun t => (scheme m d h e Y M unpack).width out (v, t)) (unpack r.2.2) x else 1 := by
  have eq (P : Pattern F d 0 e) (he : P = pattern M unpack r) (j : B 0)
      (x : Positions (P.width j) → Bool) :
      P.value j (fun s i => x ⟨s, i⟩) =
        if r.1 then M.decode (P.width j) (unpack r.2.2) x else 1 := by
    subst P
    rfl
  exact eq _ hr _ x

end MatrixMultiplicationAllFields.MatrixExponent.Assembly.History.Post
end

/-
# Putting the long part of an occurrence label at the high end

A fixed bijection translates between the physical serialization and
the ordering used to measure label lengths. The same ordering is
used when an old station becomes an atom at the next stage.
-/

noncomputable section
namespace MatrixMultiplicationAllFields.MatrixExponent.Assembly.History
open Coloring

namespace Dense

open scoped Classical in
/-- Computes the concat by the application `finProdFinEquiv.trans (finCongr (pow_add 2 h
l).symm)`. -/
def concat (h l : ℕ) : B h × B l ≃ B (h + l) :=
  finProdFinEquiv.trans (finCongr (pow_add 2 h l).symm)

open scoped Classical in
theorem concat_length {h l : ℕ} (a : B h) (b : B l) :
    used (concat h l (a, b)).val ≤ used a.val + l := by
  rw [used_le, pow_add 2 (used a.val) l]
  change b.val + 2 ^ l * a.val < _
  calc
    _ < 2 ^ l + 2 ^ l * a.val := Nat.add_lt_add_right b.isLt _
    _ = (a.val + 1) * 2 ^ l := by rw [add_mul, one_mul, mul_comm a.val, add_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ (used_le.mp le_rfl)

end Dense

namespace Post

open scoped Classical in
/-- Computes the header fmt by the application `Format.pair .bit (.vec e (field d e n))`. -/
abbrev headerFmt (d e n : ℕ) := Format.pair .bit (.vec e (field d e n))
open scoped Classical in
/-- The value specified by `(record d e n (.addr l)).width`. -/
abbrev width (d e n l : ℕ) := (record d e n (.addr l)).width

open scoped Classical in
theorem width_eq (d e n l : ℕ) : l + (headerFmt d e n).width = width d e n l := by
  simp only [width, headerFmt, record, Format.width_pair, Format.width_addr]
  omega

open scoped Classical in
/-- Reindexes `B (width d e n l)` and `B (width d e n l)` by an equivalence. -/
def order (d e n l : ℕ) : B (width d e n l) ≃ B (width d e n l) :=
  (record d e n (.addr l)).serial.symm |>.trans ((Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.prodComm _ _).trans (((Equiv.refl _).prodCongr (headerFmt d e n).serial).trans
      ((Dense.concat _ _).trans (finCongr (congrArg (2^·) (width_eq d e n l)))))))

open scoped Classical in
theorem order_length {d e n l : ℕ} (c : (record d e n (.addr l)).obj) :
    Dense.used (order d e n l ((record d e n (.addr l)).serial c)).val ≤
      Dense.used c.2.2.val + (headerFmt d e n).width := by
  simp only [order, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact Dense.concat_length c.2.2 ((headerFmt d e n).serial (c.1, c.2.1))

end Post

namespace Kind
variable {F : Type} [Field F] (S : Scheme F) (P : Packing.Gadget F) (c : ℕ)

open scoped Classical in
/-- Indexes the small by the coordinates of `B S.k ⊕ Role P ⊕ B c`. -/
abbrev Small := B S.k ⊕ Role P ⊕ B c

open scoped Classical in
/-- Computes the width by the application `Dense.used (Fintype.card (Small S P c))`. -/
def width := Dense.used (Fintype.card (Small S P c))

open scoped Classical in
/-- Embeds `Small S P c` into `B (width S P c)`. -/
def tags : Small S P c ↪ B (width S P c) :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (le_of_lt (Dense.used_le.mp le_rfl)))

variable (o : B S.ℓ ≃ B S.ℓ)

open scoped Classical in
/-- In the case `.inl x`, this construction gives `(o x.1, .inl x.2)`. -/
def parts : Kind S P c → B S.ℓ × Small S P c
  | .inl x => (o x.1, .inl x.2)
  | .inr x => (0, .inr x)

open scoped Classical in
theorem parts_inj : Function.Injective (parts S P c o) := by
  rintro (⟨x, i⟩ | x) (⟨y, j⟩ | y) h <;>
    simp only [parts, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, Equiv.apply_eq_iff_eq,
      reduceCtorEq,
      true_and, and_false] at h ⊢ <;> exact h

open scoped Classical in
/-- Embeds `Kind S P c` into `B (S.ℓ + width S P c)`. -/
def names : Kind S P c ↪ B (S.ℓ + width S P c) :=
  (⟨parts S P c o, parts_inj S P c o⟩ : Kind S P c ↪ _).trans
    (((Function.Embedding.refl _).prodMap (tags S P c)).trans (Dense.concat _ _).toEmbedding)

open scoped Classical in
/-- Computes the carried by the application `Dense.used (parts S P c o j).1.val`. -/
def carried (j : Kind S P c) := Dense.used (parts S P c o j).1.val

open scoped Classical in
theorem names_length (j : Kind S P c) :
    Dense.used (names S P c o j).val ≤ carried S P c o j + width S P c :=
  Dense.concat_length _ _

open scoped Classical in
@[simp] theorem carried_old (x : B S.ℓ) (i : B S.k) :
    carried S P c o (.inl (x, i)) = Dense.used (o x).val := rfl

open scoped Classical in
@[simp] theorem carried_new (i : Role P ⊕ B c) : carried S P c o (.inr i) = 0 :=
  Dense.used_zero

end Kind

namespace Post

variable {F A T : Type} [Field F] [Fintype A]
    {m e d s n c : ℕ} (S : Scheme F) (P : Packing.Gadget F) (o : B S.ℓ ≃ B S.ℓ)
    (p : Packed A T e (S.ℓ + Kind.width S P c) s n)
    (g : A ↪ B m) (f : T ↪ B e)

open scoped Classical in
/-- Header cost includes role names, widths and pointers. It depends
on the previous label bound only through its logarithm. -/
def bookkeeping (m e s n old role : ℕ) :=
  Dense.overhead m e (old + role) s n + 2 ^ m * role

open scoped Classical in
theorem packed_length (t : A → Kind S P c) (ht : p.tag = Kind.names S P c o ∘ t) :
    Dense.used (Dense.index (p.encode g f)) ≤
      bookkeeping m e s n S.ℓ (Kind.width S P c) + ∑ i, Kind.carried S P c o (t i) := by
  refine (p.index_length g f).trans ?_
  have ha : Fintype.card A ≤ 2 ^ m := by simpa using Fintype.card_le_of_injective g g.injective
  have h : (∑ i, Dense.used (p.tag i).val) ≤ ∑ i, (Kind.carried S P c o (t i) + Kind.width S P c)
    := by
    rw [ht]
    exact Finset.sum_le_sum fun i _ => Kind.names_length S P c o (t i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] at h
  have h' := Nat.mul_le_mul_right (Kind.width S P c) ha
  unfold bookkeeping
  omega

open scoped Classical in
/-- The receipt need only retain the effective lengths of its
ancestors. In particular the maximum old length is not multiplied
by the number of candidate ports or atoms. -/
theorem stored_length {l bound : ℕ} (t : A → Kind S P c)
    (ht : p.tag = Kind.names S P c o ∘ t)
    (hb : (∑ i, Kind.carried S P c o (t i)) ≤ bound)
    (hl : bookkeeping m e s n S.ℓ (Kind.width S P c) + bound ≤ l)
    (v : (record d e n (.addr l)).obj) (hv : v.2.2 = Dense.encode l (p.encode g f)) :
    Dense.unpack l v.2.2 = p.encode g f ∧
    Dense.used (order d e n l ((record d e n (.addr l)).serial v)).val ≤
      (headerFmt d e n).width + bookkeeping m e s n S.ℓ (Kind.width S P c) + bound := by
  have h := (packed_length S P o p g f t ht).trans (Nat.add_le_add_left hb _)
  refine ⟨by rw [hv]; exact Dense.unpack_encode (h.trans hl), ?_⟩
  have he := order_length v
  rw [hv, Dense.encode_val (h.trans hl)] at he
  omega

end Post
end MatrixMultiplicationAllFields.MatrixExponent.Assembly.History
end

/- # Decoding the emitted span records -/

noncomputable section
namespace MatrixMultiplicationAllFields.MatrixExponent.Assembly.History.Subround.Allocation
open Coloring Packing

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z a : ℕ}
  {P : Gadget F} {G : HostNet F L h (P.b * z)}
  {Δ D k : ℕ} {B' : ℝ} {g : Grouping G.N G.C Δ D k B' G.load}
  {m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix} {i : g.Choice m P}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r G.diagram}
  {q : G.Projection Δ D a}
  {m' d h' e ℓ n l s : ℕ} {Y : Format} {M : Menu F l s ℓ}
  {u : Y.obj → (code n e l s ℓ).obj}

local notation "U" => Post.scheme m' d h' e Y M u
local notation "Face'" => Face g m P i p
local notation "Host" => endHost (p := p) (q := q)

variable (A : Allocation P G g m i p q (Post.scheme m' d h' e Y M u))

open scoped Classical in
/-- The header used in the `Allocation` construction. -/
def header (A : Allocation P G g m i p q U) (size : Face' → B ℓ) : Face' → (Post.field d e ℓ).obj
  | .inl j => (size (.inl j), S.direction r (p.vertex j.val.1, j.val.2), false, 0, 0)
  | .inr (b, t) =>
    (size (.inr (b, t)), t, true, A.index (Host b t) (Host b (!t)), A.unitSeat b (!t))

variable {nav : B m' → B d → B m'} {R : B m' → B h' → (Post.record d e ℓ Y).obj}
  {size : Face g m P i p → B ℓ}

local notation "out" => Post.write M u nav R

open scoped Classical in
/-- The active record fields are indexed only by the local seats.
Unused argument seats have zero length and no peer. -/
structure Emitted (A : Allocation P G g m i p q U) (size : Face' → B ℓ) (nav : B m' → B d → B m')
    (R : B m' → B h' → (Post.record d e ℓ Y).obj) : Prop where
  zero : M.length 0 = 0
  length : ∀ j, M.length (size j) = visibleWidth g m P i p z j
  active : ∀ v, (R (A.vertex v).1 (A.vertex v).2.1).1 = true
  vacant : ∀ v : (U).Vtx, v ∉ Set.range A.vertex → (R v.1 v.2.1).1 = false
  used : ∀ j : Face', let t : (U).Span := A.span j
    (R t.1.1 t.1.2.1).2.1 t.2 = A.header size j
  idle : ∀ t : (U).Span, t ∉ Set.range A.span → (R t.1.1 t.1.2.1).2.1 t.2 = Post.unused
  hop : ∀ (b : g.Survivors m P i) t, let v := Host b t
    let w := Host b (!t)
    nav (A.host v) (A.index v w) = A.host w

namespace Emitted
variable {A} (H : A.Emitted size nav R)

include H in
open scoped Classical in
theorem lengths : A.Lengths out where
  used j := by
    rw [Scheme.width, Post.read_write]
    change M.length ((R _ _).2.1 _).1 = _
    rw [H.used j]
    rcases j with j|⟨b, t⟩ <;> exact H.length _
  idle t ht := by
    rw [Scheme.width, Post.read_write]
    change M.length ((R _ _).2.1 _).1 = _
    rw [H.idle t ht]
    exact H.zero

include H in
open scoped Classical in
theorem exposed_direction (j : p.BorderSpan) :
    (U).direction out (A.span (.inl j)) = S.direction r (p.vertex j.val.1, j.val.2) := by
  rw [Scheme.direction, Post.read_write]
  change ((R _ _).2.1 _).2.1 = _
  rw [H.used]
  rfl

open scoped Classical in
theorem agrees (hz : 0 < z)
    (hs : ∀ v t, M.decode (fun a => (U).width out (A.vertex v, a))
        (u (R (A.vertex v).1 (A.vertex v).2.1).2.2) t =
      Transcript.sample ((g.contract m P G.units hz i).table v) (t ∘ A.pin H.lengths hz v)) :
    A.Agrees H.lengths hz where
  sample v t := by
    rw [Post.table_eq M u out _ _ (Post.read_write _ _ _ _ _), H.active]
    exact hs v t
  vacant v hv t := by
    rw [Post.table_eq M u out _ _ (Post.read_write _ _ _ _ _), H.vacant v hv]
    rfl
  outside j := by
    rw [Scheme.peer, Post.read_write]
    simp only [Post.pattern, H.used, header, Bool.false_eq_true, ↓reduceIte, Option.map_none]
  idle t ht := by
    rw [Scheme.peer, Post.read_write]
    simp only [Post.pattern, H.idle t ht, Post.unused, Bool.false_eq_true, ↓reduceIte,
      Option.map_none]
  dir b t := by
    rw [Scheme.direction, Post.read_write]
    simp only [Post.pattern, H.used, header]
  link b t := by
    dsimp only
    rw [Post.read_write]
    simp only [Post.pattern, H.used, header, ↓reduceIte]
  nav b t := H.hop b t

open scoped Classical in
/-- Every original exterior offset retains its span length and orientation. -/
theorem boundary (hz : 0 < z) (hA : A.Agrees H.lengths hz) (t : slots x ⊕ slots y) :
    let p' := A.presentation H.lengths hz hA
    let b := p.toSeating.ends (boundaryEnd _ t)
    let b' := p'.toSeating.ends (boundaryEnd _ t)
    (U).width out b'.1 = S.width r b.1 ∧ (U).direction out b'.1 = S.direction r b.1 ∧
      b'.2.val = b.2.val := by
  obtain ⟨j, rfl⟩ := p.exteriorBits.surjective t
  dsimp only [presentation]
  rw [p.border_pin, A.exposed_pin]
  exact ⟨H.lengths.used (.inl j.1), H.exposed_direction j.1, rfl⟩

open scoped Classical in
theorem floor (hz : 0 < z) (hA : A.Agrees H.lengths hz) {w : ℕ}
    (hw : ∀ b, w ≤ p.borderWidth b) :
    ∀ b, w ≤ (A.presentation H.lengths hz hA).borderWidth b := by
  let p' := A.presentation H.lengths hz hA
  intro b
  let j : p'.BorderBit := ⟨b, ⟨0, b.property.1⟩⟩
  obtain ⟨t, ht⟩ := p.exteriorBits.surjective (p'.exteriorBits j)
  have h := (H.boundary hz hA (p'.exteriorBits j)).1
  rw [p'.border_pin, ← ht, p.border_pin] at h
  exact (hw _).trans_eq h.symm

end Emitted
end MatrixMultiplicationAllFields.MatrixExponent.Assembly.History.Subround.Allocation
end

/- # Constructing the visible span records -/

noncomputable section
namespace MatrixMultiplicationAllFields.MatrixExponent.Assembly.History.Subround.Allocation
open Coloring Packing

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z a : ℕ}
  {P : Gadget F} {G : HostNet F L h (P.b * z)}
  {Δ D k : ℕ} {B' : ℝ} {g : Grouping G.N G.C Δ D k B' G.load}
  {m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix} {i : g.Choice m P}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r G.diagram}
  {q : G.Projection Δ D a}
  {m' d h' e ℓ n l s : ℕ} {Y : Format} {M : Menu F l s ℓ}
  {u : Y.obj → (code n e l s ℓ).obj}

local notation "U" => Post.scheme m' d h' e Y M u
local notation "Face'" => Face g m P i p
local notation "Host" => endHost (p := p) (q := q)

variable (A : Allocation P G g m i p q (Post.scheme m' d h' e Y M u))

variable (size : Face g m P i p → B ℓ) (data : Site G.V h → Y.obj)

open scoped Classical in
/-- Extends the specified values along the indexing map, using a default elsewhere. -/
def fields (v : Site G.V h) : B e → (Post.field d e ℓ).obj :=
  Function.extend (A.seat v) (fun j => A.header size j.val) (fun _ => Post.unused)

open scoped Classical in
/-- The value specified by `(true, A.fields size v, data v)`. -/
def localRecord (v : Site G.V h) : (Post.record d e ℓ Y).obj :=
  (true, A.fields size v, data v)

open scoped Classical in
/-- Extends the specified values along the indexing map, using a default elsewhere. -/
def records (x : B m') (y : B h') : (Post.record d e ℓ Y).obj :=
  Post.extendRecord A.vertex (A.localRecord size data) Post.vacant x y

open scoped Classical in
theorem record_at (v : Site G.V h) :
    A.records size data (A.vertex v).1 (A.vertex v).2.1 = A.localRecord size data v :=
  Post.extendRecord_at A.vertex (A.localRecord size data) _ v

open scoped Classical in
theorem record_vacant (v : (U).Vtx) (hv : v ∉ Set.range A.vertex) :
    A.records size data v.1 v.2.1 = Post.vacant :=
  Post.extendRecord_vacant A.vertex (A.localRecord size data) _ v hv

variable (nav : B m' → B d → B m')

open scoped Classical in
theorem emitted (h₀ : M.length 0 = 0) (hsize : ∀ j, M.length (size j) = visibleWidth g m P i p z j)
    (hop : ∀ (b : g.Survivors m P i) t, nav (A.host (Host b t))
      (A.index (Host b t) (Host b (!t))) = A.host (Host b (!t))) :
    A.Emitted size nav (A.records size data) where
  zero := h₀
  length := hsize
  active v := by rw [record_at]; rfl
  vacant v hv := by rw [record_vacant _ _ _ _ hv]; rfl
  used j := by
    let v := whereAt g m P G.units i p j
    change (A.records size data (A.vertex v).1 (A.vertex v).2.1).2.1 (A.slot j) = _
    rw [record_at]
    let e : Visible g m P G.units i p v := ⟨j, rfl⟩
    change A.fields size v (A.seat v e) = A.header size e.val
    rw [fields, (A.seat v).injective.extend_apply]
  idle t ht := by
    rcases t with ⟨v, j⟩
    by_cases hv : v ∈ Set.range A.vertex
    · obtain ⟨w, rfl⟩ := hv
      rw [record_at]
      have hn : j ∉ Set.range (A.seat w) := by
        rintro ⟨e, rfl⟩
        exact ht ⟨e.val, Prod.ext (congrArg A.vertex e.property) (A.slot_eq w e)⟩
      change A.fields size w j = _
      rw [fields, Function.extend_apply' _ _ _ hn]
    · rw [record_vacant _ _ _ _ hv]
      rfl
  hop := hop

end MatrixMultiplicationAllFields.MatrixExponent.Assembly.History.Subround.Allocation
end

/- # A finite length table with zero at the reserved address -/

noncomputable section
namespace MatrixMultiplicationAllFields.MatrixExponent.Assembly.History

open Coloring

/-- The address width for a set with space for three additional lengths. -/
abbrev lengthBits (lengths : Finset ℕ) := Nat.clog 2 (lengths.card + 3)

open scoped Classical in
/-- Encode a bounded finite set of lengths with a decoder that sends the reserved
address to zero and recovers every length in the set. -/
theorem length_dictionary (lengths : Finset ℕ) {d : ℕ}
    (zero_mem : 0 ∈ lengths) (capacity : lengths.card ≤ 2 ^ d) :
    ∃ table : (ℕ → B d) × (B d → ℕ),
      table.2 0 = 0 ∧ ∀ n ∈ lengths, table.2 (table.1 n) = n := by
  obtain ⟨embed⟩ : Nonempty (↥lengths ↪ B d) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_coe, Fintype.card_fin] using capacity)
  let zero : ↥lengths := ⟨0, zero_mem⟩
  let address := embed.trans (Equiv.swap (embed zero) 0).toEmbedding
  have reserved : address zero = 0 := Equiv.swap_apply_left _ _
  let decode := Function.extend address Subtype.val (fun _ => 0)
  let encode (n : ℕ) := if h : n ∈ lengths then address ⟨n, h⟩ else 0
  refine ⟨(encode, decode), ?_, fun n hn => ?_⟩
  · change decode 0 = 0
    rw [← reserved]
    exact address.injective.extend_apply Subtype.val (fun _ => 0) zero
  · simp only [encode, dite_eq_left hn, decode, address.injective.extend_apply]

end MatrixMultiplicationAllFields.MatrixExponent.Assembly.History
end
