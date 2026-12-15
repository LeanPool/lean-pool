/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.TernaryGoldbach.CertificateGeneration.Format
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailNumCore
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Core

/-! # Regeneration of the two quadratic-form replays

The checked integer transitions generate the checkpoint states. Persistent trie nodes
are interned so that adjacent states can share common branches in the resulting Lean modules.
-/

public section

namespace TernaryGoldbach.CertificateGeneration

open TernaryGoldbach.MinorArcs.T2K (Tr)

private structure NodePool (α : Type) [BEq α] [Hashable α] where
  nodes : Array (α × Nat × Nat)
  ids : Std.HashMap (α × Nat × Nat) Nat
  sizes : Array Nat

private def NodePool.empty [BEq α] [Hashable α] (defaultValue : α) : NodePool α :=
  ⟨#[(defaultValue, 0, 0)], {}, #[0]⟩

private def NodePool.intern [BEq α] [Hashable α] (pool : NodePool α) (value : α)
    (left right : Nat) : Nat × NodePool α :=
  let key := (value, left, right)
  match pool.ids[key]? with
  | some index => (index, pool)
  | none =>
    let next := pool.nodes.size
    (next, ⟨pool.nodes.push key, pool.ids.insert key next,
      pool.sizes.push (1 + pool.sizes[left]! + pool.sizes[right]!)⟩)

private def NodePool.update [Inhabited α] [BEq α] [Hashable α] (index : Nat) (value : α) :
    Nat → Nat → StateM (NodePool α) Nat
  | 0, node => pure node
  | fuel + 1, node => do
    let (stored, left, right) := (← get).nodes[node]!
    let (stored, left, right) ← if index == 0 then pure (value, left, right)
      else if index % 2 == 1 then do
        let next ← NodePool.update (index / 2) value fuel left
        pure (stored, next, right)
      else do
        let next ← NodePool.update (index / 2) value fuel right
        pure (stored, left, next)
    let (result, pool) := (← get).intern stored left right
    set pool
    return result

private def NodePool.encode [BEq α] [Hashable α] : Tr α → StateM (NodePool α) Nat
  | .nil => pure 0
  | .node value left right => do
    let left ← NodePool.encode left
    let right ← NodePool.encode right
    let (result, pool) := (← get).intern value left right
    set pool
    return result

private abbrev Dependencies := Std.HashMap String Unit

private def sortedDependencies (dependencies : Dependencies) : List String :=
  (dependencies.toArray.map Prod.fst).qsort (· < ·) |>.toList

private def replayModule (output : System.FilePath) (directory name description scope body : String)
    (dependencies : Dependencies) : IO Unit :=
  emit output ("MinorArcs/" ++ directory ++ "/" ++ name)
    (render (sortedDependencies dependencies) ("/-! # " ++ description ++ " -/") scope body)

private def openTrie : String := "open TernaryGoldbach.MinorArcs.T2K (Tr)\n\n"

private def updateImports (source modulePrefix : String) (modules : List String) : IO String := do
  let lines := source.splitOn "\n"
  let prefixText := (importLine modulePrefix).trimAsciiEnd.toString
  let matching := fun (line : String) => line.startsWith prefixText
  let leading := lines.takeWhile (!matching ·)
  let imports := lines.drop leading.length
  require (!imports.isEmpty) s!"Missing replay imports for {modulePrefix}"
  let rest := imports.dropWhile matching
  let generated := modules.map fun name => (importLine (modulePrefix ++ name)).trimAsciiEnd.toString
  return String.intercalate "\n" (leading ++ generated ++ rest)

private def updateProof (source start finish replacement : String) : IO String := do
  match source.splitOn start with
  | [head, tail] =>
    match tail.splitOn finish with
    | (_ :: rest@(_ :: _)) =>
      pure (head ++ start ++ replacement ++ finish ++ String.intercalate finish rest)
    | _ => throw (IO.userError s!"Missing end of replay proof after {start}")
  | _ => throw (IO.userError s!"Missing or repeated replay proof at {start}")

private def joinedChecks (points : List Nat) (pointName : Nat → String)
    (evidence join proofName : String) : List String :=
  (points.zip (points.drop 1)).zipIdx.map fun ((start, finish), index) =>
    let result := proofName ++ pointName finish
    let next := evidence ++ pointName start
    let proof := if index == 0 then next else
      join ++ " " ++ proofName ++ pointName start ++ " " ++ next
    s!"  have {result} := {proof}"

open TernaryGoldbach.MinorArcs.SmallG2 (SA stepA S0) in
private def smallCheckpoints : IO (Array (Nat × SA)) := do
  let mut state : SA := ⟨.nil, 0, 0, 0, .nil, .nil, .nil, 0, 0⟩
  let mut states := #[(0, state)]
  for index in [:10000] do
    let some stateAfter := stepA index state
      | throw (IO.userError s!"Small quadratic-form check failed at {index}")
    state := stateAfter
    let n := index + 1
    if (n ≤ S0 && n % 25 == 0) || (S0 < n && (n - S0) % 200 == 0) || n == 10000 then
      states := states.push (n, state)
  require (state.I == 1442305043071741356929337106029717587029646414197648482569251 &&
    state.J == 9218553783470309560072038260070108962893361103201224033363762)
    "The small quadratic-form endpoints changed"
  return states

private structure SmallTreeBranch where
  value : Int
  source : String
  references : List Nat

private structure SmallBranches where
  pool : NodePool Int := .empty 0
  names : Std.HashMap Nat Nat := {}
  definitions : Array SmallTreeBranch := #[]

private def smallTreeExpression (node depth : Nat) :
    Nat → StateM SmallBranches (String × List Nat)
  | 0 => pure (".nil", [])
  | fuel + 1 => do
    if node == 0 then return (".nil", [])
    if depth == 0 then
      if let some branch := (← get).names[node]? then
        return (s!"branch{branch}", [branch])
      let (source, references) ← smallTreeExpression node 4 fuel
      let (value, _, _) := (← get).pool.nodes[node]!
      let branch := (← get).definitions.size
      modify fun state => ⟨state.pool, state.names.insert node branch,
        state.definitions.push ⟨value, source, references⟩⟩
      return (s!"branch{branch}", [branch])
    let (value, left, right) := (← get).pool.nodes[node]!
    let (lhs, lrefs) ← smallTreeExpression left (depth - 1) fuel
    let (rhs, rrefs) ← smallTreeExpression right (depth - 1) fuel
    return (s!"(Tr.node ({value}) {lhs} {rhs})", lrefs ++ rrefs)

private def smallTree (tree : Tr Int) : StateM SmallBranches (String × List Nat) := do
  let (node, pool) := (NodePool.encode tree).run (← get).pool
  modify fun state => { state with pool := pool }
  smallTreeExpression node 0 32

private def smallState (index : Nat) (state : MinorArcs.SmallG2.SA) :
    StateM SmallBranches (String × List Nat) := do
  let fields := [("t", state.t), ("td", state.td), ("ta", state.ta), ("tc", state.tc)]
  let trees ← fields.mapM fun (name, tree) => do
    let (source, references) ← smallTree tree
    return (s!"  {name} := {source}", references)
  let header := s!"/-- The replay state after processing integers up to `{index}`. -/\n" ++
    s!"def checkpoint{index} : SA where\n"
  let tail := s!"\n  G := {state.G}\n  I := {state.I}\n  J := {state.J}\n" ++
    s!"  a := {state.a}\n  c := {state.c}"
  return (header ++ String.intercalate "\n" (trees.map Prod.fst) ++ tail, trees.flatMap Prod.snd)

private def smallScope : String := "TernaryGoldbach.MinorArcs.SmallG2"
private def smallPrefix : String := "MinorArcs.SmallG2Replay."
private def smallTreeGroup (index : Nat) : String := "TreeGroup" ++ padded 3 (index / 540)
private def smallStateGroup (index : Nat) : String := "States" ++ padded 3 (index / 8)

private def renderSmallBranches (output : System.FilePath) (branches : Array SmallTreeBranch) :
    IO Unit := do
  for (group, i) in (blocks 540 branches).zipIdx do
    let first := 540 * i
    let mut dependencies : Dependencies := ({} : Dependencies).insert "MinorArcs.T2Kernel" ()
    let mut declarations := #[]
    for (branch, offset) in group.zipIdx do
      for number in branch.references do
        if number < first then
          dependencies := dependencies.insert (smallPrefix ++ smallTreeGroup number) ()
      let number := first + offset
      declarations := declarations.push
        ("/-- Shared subtree of a scaled quadratic-form checkpoint.\n" ++
        s!"Its root entry is `{branch.value}`. -/\ndef branch{number} : Tr ℤ :=\n" ++
        wrap branch.source "  " "    " 97)
    replayModule output "SmallG2Replay" (smallTreeGroup first)
      "Concrete trie branches shared by replay states" smallScope
      (openTrie ++ String.intercalate "\n\n" declarations.toList) dependencies

private def renderSmallStates (output : System.FilePath) (states : Array (String × List Nat)) :
    IO Unit := do
  for (group, i) in (blocks 8 states).zipIdx do
    let mut dependencies : Dependencies := ({} : Dependencies).insert "MinorArcs.SmallG2Core" ()
    for (_, references) in group do
      for index in references do
        dependencies := dependencies.insert (smallPrefix ++ smallTreeGroup index) ()
    replayModule output "SmallG2Replay" (smallStateGroup (8 * i))
      "Concrete states for the quadratic-form replay" smallScope
      (String.intercalate "\n\n" (group.map Prod.fst).toList) dependencies

private def renderSmallAssembly (output : System.FilePath) (points : List Nat) : IO Unit := do
  let source ← IO.FS.readFile "LeanPool/TernaryGoldbach/MinorArcs/SmallG2.lean"
  let imports := (points.dropLast).map fun n => "Part" ++ padded 5 n
  let source ← updateImports source smallPrefix imports
  let start := "  change walkA 10000 0 checkpoint0 = some (Ifin, Jfin)\n"
  let finish := "\n  rw [walkA_eq_map_state, state10000]"
  let steps := joinedChecks points toString "replay" "walkAState_join" "state"
  let source ← updateProof source start finish (String.intercalate "\n" steps)
  emit output "MinorArcs/SmallG2" source

/-- Compute the short quadratic-form replay, share trie branches, and emit a
kernel witness for each consecutive pair of checkpoints. -/
def generateSmallReplay (output : System.FilePath) : IO Unit := do
  let states ← smallCheckpoints
  let (definitions, branches) := (states.mapM fun (index, state) => smallState index state).run {}
  renderSmallBranches output branches.definitions
  renderSmallStates output definitions
  for i in [:states.size - 1] do
    let (start, _) ← element states i "small replay start"
    let (finish, _) ← element states (i + 1) "small replay finish"
    let dependencies := Std.HashMap.ofList
      [(smallPrefix ++ smallStateGroup i, ()), (smallPrefix ++ smallStateGroup (i + 1), ())]
    let body := s!"theorem replay{start} :\n" ++
      s!"    walkAState {finish - start} {start} checkpoint{start} " ++
      s!"= some checkpoint{finish} := by\n" ++
      "  decide +kernel"
    replayModule output "SmallG2Replay" ("Part" ++ padded 5 start)
      s!"Kernel check for the quadratic-form interval `[{start}, {finish})`"
      smallScope body dependencies
  renderSmallAssembly output (states.toList.map Prod.fst)

private abbrev TailState := MinorArcs.G2TailNum.SV
private abbrev TailPool := NodePool (Nat × Nat)

open TernaryGoldbach.MinorArcs.G2TailNum (XX KK stepV cP) in
private def tailCheckpoints : IO (TailPool × Array (Nat × Nat × TailState)) := do
  let mut state : TailState := ⟨0, 0, 0, 0, .nil, []⟩
  let mut pool := NodePool.empty (1, 0)
  let mut root := 0
  let mut checkpoints := #[(0, 0, state)]
  for index in [1:KK] do
    state := stepV index state
    if index ≤ XX then
      let (updated, next) := (NodePool.update index (state.tv.get (1, 0) index) 17 root).run pool
      root := updated
      pool := next
    if index % 500 == 0 || index + 1 == KK then
      checkpoints := checkpoints.push (index, root, state)
  require (state.Phi == cP && state.dl.length == XX) "The tail replay endpoint changed"
  return (pool, checkpoints)

private def collectTailBranches (pool : TailPool) (node : Nat) :
    Nat → StateM (Std.HashMap Nat Unit) Unit
  | 0 => pure ()
  | fuel + 1 => do
    unless node == 0 || (← get).contains node do
      let (_, left, right) := pool.nodes[node]!
      if pool.sizes[node]! ≥ 12 then modify (·.insert node ())
      collectTailBranches pool left fuel
      collectTailBranches pool right fuel

private def tailPrefix : String := "MinorArcs.G2TailReplay."
private def tailScope : String := "TernaryGoldbach.MinorArcs.G2TailNum"
private def tailCore : String := "MinorArcs.G2TailNumCore"
private def tailTreeModule (index : Nat) : String := "Trie" ++ padded 3 (index / 400)
private def tailStateGroup (index : Nat) : String := "States" ++ padded 3 (index / 4)
private def denominatorName (index : Nat) : String := "tailDenominators" ++ padded 5 index
private def tailStateName (index : Nat) : String := "state" ++ padded 5 index

private def tailTreeExpression (pool : TailPool) (locations : Std.HashMap Nat String)
    (moduleName : String) (node : Nat) : Nat → StateM Dependencies String
  | 0 => pure ".nil"
  | fuel + 1 => do
    if node == 0 then return ".nil"
    if let some location := locations[node]? then
      if location != moduleName then modify (·.insert (tailPrefix ++ location) ())
      return s!"tailBranch{node}"
    let ((a, b), left, right) := pool.nodes[node]!
    let lhs ← tailTreeExpression pool locations moduleName left fuel
    let rhs ← tailTreeExpression pool locations moduleName right fuel
    return s!"(Tr.node ({a}, {b}) {lhs} {rhs})"

private def renderTailBranches (output : System.FilePath) (pool : TailPool)
    (ids : Array Nat) (locations : Std.HashMap Nat String) : IO Unit := do
  for (group, i) in (blocks 400 ids).zipIdx do
    let name := tailTreeModule (400 * i)
    let mut dependencies : Dependencies := ({} : Dependencies).insert "MinorArcs.T2Kernel" ()
    let mut declarations := #[]
    for node in group do
      let ((a, b), left, right) := pool.nodes[node]!
      let (lhs, dependenciesAfterLeft) :=
        (tailTreeExpression pool locations name left 24).run dependencies
      let (rhs, dependenciesAfterRight) :=
        (tailTreeExpression pool locations name right 24).run dependenciesAfterLeft
      dependencies := dependenciesAfterRight
      declarations := declarations.push ("/-- Shared subtree of the rounded tail-weight table.\n" ++
        s!"Its root entry is `({a}, {b})`. -/\n" ++
        s!"def tailBranch{node} : Tr (ℕ × ℕ) :=\n" ++
        wrap (s!"Tr.node ({a}, {b}) {lhs} {rhs}") "  " "    " 98)
    replayModule output "G2TailReplay" name "Shared branches of the rounded tail weights"
      tailScope (openTrie ++ String.intercalate "\n\n" declarations.toList) dependencies

private def denominatorBlocks (start finish : Nat) : List String :=
  (List.range ((finish - start) / 100)).reverse.map fun index =>
    denominatorName (start + 100 * index)

private def denominatorText (start finish : Nat) : String :=
  if start == finish then "[]" else String.intercalate " ++ " (denominatorBlocks start finish)

private def renderDenominators (output : System.FilePath) (denominators : Array Nat) :
    IO Unit := do
  let mut declarations := #[]
  for (group, i) in (blocks 100 denominators).zipIdx do
    let start := 100 * i
    let values := String.intercalate ", " (group.toList.reverse.map toString)
    declarations := declarations.push ("/-- Exact denominators for indices " ++
      s!"`[{start + 1}, {start + group.size}]`, in decreasing order. -/\n" ++
      s!"def {denominatorName start} : List ℕ :=\n" ++ wrap ("[" ++ values ++ "]") "  " "    " 98)
  replayModule output "G2TailReplay" "Denominators" "Blocks of exact denominators in reverse order"
    tailScope (String.intercalate "\n\n" declarations.toList) (Std.HashMap.ofList [(tailCore, ())])

private def renderTailState (index node : Nat) (state : TailState) (pool : TailPool)
    (locations : Std.HashMap Nat String) (name : String) : StateM Dependencies String := do
  let tree ← tailTreeExpression pool locations name node 24
  let denominator := denominatorText 0 (min index 10000)
  let header := s!"/-- Complete tail-walk state after processing index `{index}`. -/\n" ++
    s!"def {tailStateName index} : SV :="
  if index == 0 then return header ++ " ⟨0, 0, 0, 0, .nil, []⟩"
  let fields := s!"⟨{state.P}, {state.Q}, {state.Plo}, {state.Phi}, {tree}, {denominator}⟩"
  return header ++ "\n" ++ wrap fields "  " "    " 98

private def renderTailStates (output : System.FilePath) (states : Array (Nat × Nat × TailState))
    (pool : TailPool) (locations : Std.HashMap Nat String) : IO Unit := do
  for (group, i) in (blocks 4 states).zipIdx do
    let name := tailStateGroup (4 * i)
    let base := Std.HashMap.ofList [(tailCore, ()), (tailPrefix ++ "Denominators", ())]
    let (definitions, imports) :=
      (group.mapM fun (index, node, state) =>
        renderTailState index node state pool locations name).run base
    replayModule output "G2TailReplay" name "Checkpoints of the rounded Möbius tail walk"
      tailScope (String.intercalate "\n\n" definitions.toList) imports

private def renderTailSteps (output : System.FilePath) (states : Array (Nat × Nat × TailState)) :
    IO Unit := do
  for i in [:states.size - 1] do
    let (start, _, _) ← element states i "tail replay start"
    let (finish, _, _) ← element states (i + 1) "tail replay end"
    let dependencies := Std.HashMap.ofList [(tailPrefix ++ "DenominatorAppend", ()),
      (tailPrefix ++ tailStateGroup i, ()), (tailPrefix ++ tailStateGroup (i + 1), ())]
    let first := tailStateName start
    let last := tailStateName finish
    let simplifier := if start == 0 then "List.append_nil"
      else if start ≥ 10000 then "List.nil_append" else "List.append_assoc"
    let denominators := denominatorText (min start 10000) (min finish 10000)
    let body := s!"theorem tailReplay{padded 5 start} :\n" ++
      s!"    walkV {finish - start} {start + 1} {first} = {last} := by\n" ++
      "  apply replay_with_denominator_suffix (new :=\n" ++
      wrap (denominators ++ ")") "    " "      " 98 ++ "\n" ++
      s!"  · decide +kernel\n  · simp only [{first}, {last}, {simplifier}]"
    replayModule output "G2TailReplay" ("Walk" ++ padded 5 start)
      s!"Kernel replay of the Möbius tail interval `[{start + 1}, {finish + 1})`"
      tailScope body dependencies

private def renderForwardDenominators (output : System.FilePath) (states : Nat) : IO Unit := do
  let names := String.intercalate ", " (denominatorBlocks 0 10000)
  let suffix := "
/-- The denominator list in increasing index order. -/
def tailForwardDenominators : List ℕ := (denominatorBlocks.map List.reverse).reverse.flatten

theorem tailForwardDenominators_eq : state11814.dl.reverse = tailForwardDenominators := by
  have h : state11814.dl = denominatorBlocks.flatten := by
    simp only [state11814, denominatorBlocks, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.append_assoc]
  rw [h, List.reverse_flatten]
  rfl"
  let body := "/-- The fixed-size pieces of the certified denominator list. -/\n" ++
    "def denominatorBlocks : List (List ℕ) :=\n" ++
    wrap ("[" ++ names ++ "]") "  " "    " 98 ++ "\n" ++ suffix
  replayModule output "G2TailReplay" "ForwardDenominators"
    "Denominator blocks in the order used by the outer sum" tailScope body
    (Std.HashMap.ofList [(tailPrefix ++ tailStateGroup (states - 1), ())])

private def outerBoundaries : Array Nat :=
  #[0, 1] ++ (Array.range 20).map (fun index => 125 + 250 * index) ++ #[5000]

private def renderTailAssembly (output : System.FilePath) (points : List Nat) : IO Unit := do
  let source ← IO.FS.readFile "LeanPool/TernaryGoldbach/MinorArcs/G2TailNum.lean"
  let outerImports := outerBoundaries.toList.dropLast.map fun n => "Outer" ++ padded 4 n
  let walkImports := points.dropLast.map fun n => "Walk" ++ padded 5 n
  let source ← updateImports source tailPrefix (outerImports ++ walkImports)
  let walkStart := "  change walkV 11814 1 state00000 = state11814\n"
  let walkFinish := "\n  exact checked11814"
  let walk := joinedChecks points (padded 5) "tailReplay" "tail_walk_join" "checked"
  let source ← updateProof source walkStart walkFinish (String.intercalate "\n" walk)
  let outerStart := "  rw [tailForwardDenominators_eq, outerC_eq_from]\n"
  let outerFinish := "\n  exact checked5000"
  let outer := joinedChecks outerBoundaries.toList (padded 4)
    "tailOuter" "tail_outer_join" "checked"
  let source ← updateProof source outerStart outerFinish (String.intercalate "\n" outer)
  emit output "MinorArcs/G2TailNum" source

open TernaryGoldbach.MinorArcs.G2TailNum (Macc termC) in
private def renderOuter (output : System.FilePath) (state : TailState) : IO Unit := do
  let boundaries := outerBoundaries
  let denominators := state.dl.reverse
  let mut total := 0
  for i in [:boundaries.size - 1] do
    let start ← element boundaries i "outer range start"
    let finish ← element boundaries (i + 1) "outer range finish"
    let mut value := 0
    for j in [start:finish] do
      value := value + termC state.tv denominators (2 * j + 1)
    let offset := padded 4 start
    let body := s!"theorem tailOuter{offset} :\n" ++
      s!"    outerCFrom state11814.tv tailForwardDenominators {start} {finish - start} =\n" ++
      s!"      {value} := by\n  decide +kernel"
    emit output ("MinorArcs/G2TailReplay/Outer" ++ offset)
      (render [tailPrefix ++ "OuterCore", tailPrefix ++ "ForwardDenominators"]
        s!"/-! # The exact outer tail sum on `[{start}, {finish})` -/" tailScope body)
    total := total + value
  require (total == Macc) "The outer quadratic-form sum did not reproduce its pinned endpoint"

/-- Rebuild the tail replay and its denominator tables directly from the
integer walk, then regenerate the exact disjoint outer-sum checks. -/
def generateTailReplay (output : System.FilePath) : IO Unit := do
  let (pool, states) ← tailCheckpoints
  let (_, _, final) ← element states (states.size - 1) "final tail checkpoint"
  let collect : StateM (Std.HashMap Nat Unit) Unit := do
    for (_, node, _) in states do
      collectTailBranches pool node 24
  let (_, branches) := collect.run {}
  let ids := (branches.toArray.map Prod.fst).qsort (· < ·)
  let locations := Std.HashMap.ofList (ids.zipIdx.toList.map fun (node, index) =>
    (node, tailTreeModule index))
  renderDenominators output final.dl.reverse.toArray
  renderTailBranches output pool ids locations
  renderTailStates output states pool locations
  renderTailSteps output states
  renderForwardDenominators output states.size
  renderOuter output final
  renderTailAssembly output (states.toList.map Prod.fst)

end TernaryGoldbach.CertificateGeneration
