/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module
public import LeanPool.AldousLyons.MIPRE.Foundations.CL.DetypingProgParse
public import LeanPool.AldousLyons.MIPRE.Foundations.CL.DetypingProgBits
public import LeanPool.AldousLyons.MIPRE.Foundations.CL.DetypingProgCall
public import LeanPool.AldousLyons.MIPRE.Foundations.Cost.BinaryCompare

/-! # Executable routing of detyped queries

The fixed finite graph is compiled into a table. The variable content is
processed by list operations and at most one call to the original typed
sampler. Padding follows the supplied content vector, so malformed queries
never cause an unbounded dimension allocation.
-/

@[expose] public section

noncomputable section

namespace MIPRE.CL.Detyping.Program

open Cost Cost.PolyTimeFun

variable {T : Type*} [Fintype T] [DecidableEq T] [SizedEncoding T]

/-- Player, first-stage flag, and the graph prefixes of the two input vectors. -/
abbrev GraphArgs (T : Type*) [Fintype T] :=
  Bool × Bool × (Fin (graphDim T) → 𝔽₂) × (Fin (graphDim T) → 𝔽₂)
/-- Graph marginal bits, linear image bits, factor indicator bits and optional chosen type. -/
abbrev GraphResult := BitStr × BitStr × BitStr × Data

/-- Evaluate the graph prefix operations and encode the selected edge endpoint if one exists. -/
def graphResult (E : T → T → Prop) [DecidableRel E] (a : GraphArgs T) : GraphResult :=
  let g := pull graphEquiv.toEmbedding a.2.2.1
  let y := pull graphEquiv.toEmbedding a.2.2.2
  let L := Graph.presentation E a.1
  ((if a.2.1 then graphBits ((L.truncate 1).eval g) else graphBits (L.eval g)),
   graphBits (L.mapOfPrefix (if a.2.1 then 0 else 1) g y),
   indicatorBits ((L.factorOfPrefix (if a.2.1 then 0 else 1) g).map graphEquiv.toEmbedding),
   match select E a.1 g with
   | none => .nil
   | some t => .cons (encode t) .nil)

/-- Package the graph-prefix computation as a finite-table program. -/
def graphAction (E : T → T → Prop) [DecidableRel E] : PolyTimeFun (GraphArgs T) GraphResult :=
  finiteFunction (graphResult E)

/-- The encoded index carried through the parsed sampler query. -/
def pIndex : PolyTimeFun Parsed Data := fst
/-- The operation tag in a parsed sampler query. -/
def pKind : PolyTimeFun Parsed ℕ := fst.comp snd
/-- The player's side of the graph presentation. -/
def pPlayer : PolyTimeFun Parsed Bool := fst.comp (snd.comp snd)
/-- The stage number in the detyped sampler query. -/
def pLevel : PolyTimeFun Parsed ℕ := fst.comp (snd.comp (snd.comp snd))
/-- The first bit vector in the parsed query. -/
def pU : PolyTimeFun Parsed BitStr := fst.comp (snd.comp (snd.comp (snd.comp snd)))
/-- The second bit vector in the parsed query. -/
def pY : PolyTimeFun Parsed BitStr := snd.comp (snd.comp (snd.comp (snd.comp snd)))

/-- Extract the two bounded graph vectors and the flags needed by the graph computation. -/
def graphArgs : PolyTimeFun Parsed (GraphArgs T) :=
  pPlayer.pair ((ap₂ SAT.ArrayProg.eqNat pLevel (const 1)).pair
    ((readVector (graphDim T)).comp pU |>.pair ((readVector (graphDim T)).comp pY)))

/-- The parsed query paired with its computed graph-prefix data. -/
abbrev Context := Parsed × GraphResult

/-- Drop the graph coordinates to recover a vector's content coordinates. -/
def content (g : ℕ) (u : BitStr) : BitStr := u.drop g
/-- Fill a vector of the same length as the input with the given bit. -/
def pad (b : Bool) (u : BitStr) : BitStr := u.map (fun _ => b)
/-- Encode a bit-vector response that requires no call to the typed sampler. -/
def directResult (u : BitStr) : Bool × Data := (false, encode u)
/-- Encode the graph prefix to prepend to the typed sampler's answer. -/
def withPrefix (preBits : BitStr) : Data := .cons .nil (encode preBits)
/-- Encode the typed sampler's argument and context for processing its response. -/
def callResult (arg ctx : Data) : Bool × Data := (true, .cons arg ctx)

/-- Pack the original index, selected type, operation, player, local stage and input vectors. -/
def typedRequest (n typ : Data) (kind : ℕ) (w : Bool) (j : ℕ) (u y : BitStr) : Data :=
  .cons n (.cons typ (encode (kind, w, j, u, y)))

/-- Select direct output or one typed-sampler call from the parsed query and graph state. -/
def routeResult (g : ℕ) (p : Parsed) (a : GraphResult) : Bool × Data :=
  let n := p.1
  let k := p.2.1
  let w := p.2.2.1
  let j := p.2.2.2.1
  let u := content g p.2.2.2.2.1
  let y := content g p.2.2.2.2.2
  let zeros := List.replicate g false
  let typ := treeHead a.2.2.2
  if k = 0 then callResult (.cons n .nil) .nil
  else if k = 1 then
    if j ≤ 2 then directResult (a.1 ++ pad false u)
    else if rawTruth a.2.2.2 then
      callResult (typedRequest n typ 1 w (j - 2) u []) (withPrefix a.1)
    else directResult (a.1 ++ pad false u)
  else if k = 2 then
    if j ≤ 2 then directResult (a.2.1 ++ pad false y)
    else if rawTruth a.2.2.2 then
      callResult (typedRequest n typ 2 w (j - 2) u y) (withPrefix zeros)
    else directResult (zeros ++ pad false y)
  else if k = 3 then
    if j ≤ 2 then directResult (a.2.2.1 ++ pad false u)
    else if rawTruth a.2.2.2 then
      callResult (typedRequest n typ 3 w (j - 2) u []) (withPrefix zeros)
    else directResult (zeros ++ pad (decide (j = 3)) u)
  else (false, .nil)

/-- Compile a direct-output branch in the one-call router. -/
def directP (u : PolyTimeFun Context BitStr) : PolyTimeFun Context (Bool × Data) :=
  (const false).pair (encoded.comp u)

/-- Compile a branch that forwards an argument and retains response context. -/
def callP (arg ctx : PolyTimeFun Context Data) : PolyTimeFun Context (Bool × Data) :=
  (const true).pair (ap₂ treePair arg ctx)

/-- Compile an encoded graph prefix from its bit-vector program. -/
def prefixP (u : PolyTimeFun Context BitStr) : PolyTimeFun Context Data :=
  ap₂ treePair (const Data.nil) (encoded.comp u)

/-- Implement the reference router in the polynomial-time program representation. -/
def routeParsed (g : ℕ) : PolyTimeFun Context (Bool × Data) :=
  let n := pIndex.comp fst
  let k := pKind.comp fst
  let w := pPlayer.comp fst
  let j := pLevel.comp fst
  let u := ap₂ drop (pU.comp fst) (const (unary g))
  let y := ap₂ drop (pY.comp fst) (const (unary g))
  let zeros := const (List.replicate g false)
  let zu := (map (const false)).comp u
  let zy := (map (const false)).comp y
  let marg := fst.comp snd
  let lin := fst.comp (snd.comp snd)
  let fac := fst.comp (snd.comp (snd.comp snd))
  let sel := snd.comp (snd.comp (snd.comp snd))
  let typ := treeHead.comp sel
  let chosen := rawTruthProg.comp sel
  let early := ap₂ leNat j (const 2)
  let r := ap₂ subUnary j (const (unary 2))
  let req := fun (kind : ℕ) (v : PolyTimeFun Context BitStr) =>
    ap₂ treePair n (ap₂ treePair typ
      (encoded.comp ((const kind).pair (w.pair (r.pair (u.pair v))))))
  ite (ap₂ SAT.ArrayProg.eqNat k (const 0))
    (callP (ap₂ treePair n (const Data.nil)) (const Data.nil))
    (ite (ap₂ SAT.ArrayProg.eqNat k (const 1))
      (ite early (directP (ap₂ append marg zu))
        (ite chosen (callP (req 1 (const [])) (prefixP marg)) (directP (ap₂ append marg zu))))
      (ite (ap₂ SAT.ArrayProg.eqNat k (const 2))
        (ite early (directP (ap₂ append lin zy))
          (ite chosen (callP (req 2 y) (prefixP zeros)) (directP (ap₂ append zeros zy))))
        (ite (ap₂ SAT.ArrayProg.eqNat k (const 3))
          (ite early (directP (ap₂ append fac zu))
            (ite chosen (callP (req 3 (const [])) (prefixP zeros))
              (directP (ap₂ append zeros
                (ite (ap₂ SAT.ArrayProg.eqNat j (const 3)) ((map (const true)).comp u) zu)))))
          (const (false, Data.nil)))))

theorem routeParsed_apply (g : ℕ) (p : Parsed) (a : GraphResult) :
    routeParsed g (p, a) = routeResult g p a := by
  have hf : (const false : PolyTimeFun Bool Bool).toFun = fun _ => false := rfl
  have ht : (const true : PolyTimeFun Bool Bool).toFun = fun _ => true := rfl
  simp only [routeParsed, routeResult, pIndex, pKind, pPlayer, pLevel, pU, pY,
    directP, callP, prefixP, directResult, callResult, typedRequest, withPrefix,
    ap₂_apply, PolyTimeFun.ite_apply, pair_apply, comp_apply, fst_apply, snd_apply, const_apply,
    treePair_apply, encoded_apply, SAT.ArrayProg.eqNat_apply, leNat_apply,
    subUnary_apply, drop_apply, length_unary, map_apply, append_apply,
    rawTruthProg, decide_eq_true_eq, content, pad, hf, ht]
  split_ifs <;> simp_all

/-- Parse the raw query, compute graph data and choose the one-call route. -/
def route (E : T → T → Prop) [DecidableRel E] : PolyTimeFun Data (Bool × Data) :=
  (routeParsed (graphDim T)).comp
    ((PolyTimeFun.id Parsed).pair ((graphAction E).comp graphArgs) |>.comp parse)

/-- Prepend saved graph bits to an answer, or add the graph dimension to a dimension response. -/
def post (g : ℕ) : PolyTimeFun (Data × Data) Data :=
  ite (rawTruthProg.comp fst)
    (encoded.comp (ap₂ append (readBits.comp (treeTail.comp fst)) (readBits.comp snd)))
    (encoded.comp (ap₂ addUnary (readNat.comp snd) (const (unary g))))

theorem post_dimension (g s : ℕ) : post g (.nil, encode s) = encode (s + g) := by
  change encode (readNat (encode s) + (unary g).length) = _
  rw [readNat_encode, length_unary]

theorem post_prefix (g : ℕ) (preBits result : BitStr) :
    post g (withPrefix preBits, encode result) = encode (preBits ++ result) := by
  change encode (readBits (encode preBits) ++ readBits (encode result)) = _
  rw [readBits_encode, readBits_encode]

theorem routeResult_preserves (g : ℕ) (p : Parsed) (a : GraphResult) (payload : Data)
    (h : routeResult g p a = (true, payload)) :
    ∃ d ctx, payload = .cons (.cons p.1 d) ctx := by
  dsimp only [routeResult] at h
  split_ifs at h <;> simp only [callResult, directResult, typedRequest, Prod.mk.injEq,
    Bool.false_eq_true, false_and, true_and] at h
  all_goals (subst payload; exact ⟨_, _, rfl⟩)

theorem route_preserves (E : T → T → Prop) [DecidableRel E] (n : ℕ) (q payload : Data)
    (h : route E (.cons (encode n) q) = (true, payload)) :
    ∃ d ctx, payload = .cons (.cons (encode n) d) ctx := by
  simp only [route, comp_apply, pair_apply, id_apply, routeParsed_apply] at h
  exact routeResult_preserves _ _ _ _ h

end MIPRE.CL.Detyping.Program

end
