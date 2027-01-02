/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

import Init.System.IO
import Std.Data.HashMap

/-! # Reproducing the four-prime certificates

Use an isolated checkout of [A273568-Lean](https://github.com/RuochengYan20/A273568-Lean) at
`3ae44d695ee00216584bd90606d9c9e5c5cc5c6b`. Generate the raw input in that checkout.

```sh
(cd "$upstream/src" && for family in 1 2 3 5 6 8; do
  node ../scripts/generate-quad-geo.js "$family" &&
  node ../scripts/generate-quad-prune-lite.js "$family" || exit 1
done)
work=$(mktemp -d)
cat LeanPool/SunFourSquareCubic/RegenerateCertificates.lean > "$work/Regenerate.lean"
cat >> "$work/Regenerate.lean" <<'RUN'

public def main : List String → IO Unit
  | [upstream, output] => Sun273568.CertificateRegeneration.regenerate ⟨upstream⟩ ⟨output⟩
  | _ => throw (IO.userError "Expected the upstream checkout and a new output directory")
RUN
lake env lean --root="$work" -c "$work/Regenerate.c" "$work/Regenerate.lean"
lake env leanc -O2 -o "$work/regenerate" "$work/Regenerate.c"
"$work/regenerate" "$upstream" "$output"
```

The committed Lean files supply the proof and formatting templates. The converter pairs
data declarations by name, restores the ordered numeric fields from the upstream output,
and builds the balanced cut trees from the original lists. The packing pass encodes runs
of at least ten zeroes or hexadecimal `f` digits. It fills both inline strings and named
masks with the same encoding. It also checks that every ordered cut alias names its own batch.

The six four-prime families use the JavaScript inputs generated above. Each of their 34
pruning layers is restored from its upstream family declaration. The converter rebuilds the
layer import facades from the layer counts and preserves the split row checks for families 6 and 8.

For the other families, the converter uses the checked-in upstream Lean sources. Panel
subtrees follow their addresses in the original four-child subdivision. The converter emits
the split proof from one template and restores the geometry used by each subtree checker.
Three-prime face proofs are emitted with the checked direction-table evaluator. Their
direction masks are recomputed from the pinned direction tables. Pruning rows restore the
original ordered records, divide them into the groups used by the port, and recompute the
numeric masks for the group and batch checks. The range replay computes the radial and
row masks and emits the interval checks and joins. The strip and witness partitions restore
the ordered upstream records.

The command writes reconstructed modules into a new directory and fails on byte drift.
It also expands every generated ordered join against the pinned source records. This
independent comparison rejects a swapped tree child, cut group, chunk, or witness group
even when the resulting certificate has the same shape and cardinality. The range replay
validates the named `computed`, `packed1_checked` through `packed7_checked`, and `check0`
through `check3` declarations from the upstream data module. The radial, row, and packed
files are regenerated, while the four interval checks remain checked-in Lean proofs whose
source statements are verified before they are retained.
Use the Lean Pool checkout for the proof layouts. A regular Lean build checks the emitted
certificates.
-/

namespace Sun273568.CertificateRegeneration

private def commit := "3ae44d695ee00216584bd90606d9c9e5c5cc5c6b"

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def wordCharacter (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '-'

private def lexemes (source : String) : Array String := Id.run do
  let mut pieces := #[]
  let mut current := ""
  let mut word := false
  for c in source do
    let nextWord := wordCharacter c
    if nextWord != word && !current.isEmpty then
      pieces := pieces.push current
      current := ""
    current := current.push c
    word := nextWord
  return if current.isEmpty then pieces else pieces.push current

private inductive Fragment where
  | text (value : String)
  | number (value : String)
  | reference (name : String)
  | packed (layout : String)

private def numeric (value : String) : Bool :=
  value.startsWith "0x" || value.toInt?.isSome

private def classify (token : String) : Fragment :=
  if numeric token then .number token
  else if token.startsWith "certificate" then .reference token
  else .text token

private def fragments (source : String) : IO (Array Fragment) := do
  let first :: rest := source.splitOn "sunMask%" | return #[]
  let mut result := (lexemes first).map classify
  for tail in rest do
    let layout :: next :: more := tail.splitOn "]"
      | throw (IO.userError "Unclosed packed mask")
    result := result.push (.packed layout)
    result := result ++ (lexemes (String.intercalate "]" (next :: more))).map classify
  return result

private def words (source : String) : List String :=
  source.splitToList fun c => !wordCharacter c

private def originalNumbers (source : String) : Array String :=
  ((words source).filter numeric).toArray

private def treeShape (source : String) : Array String :=
  ((words source).filter fun token => token == "leaf" || token == "node").toArray

private def spaces (n : Nat) : String := String.ofList (List.replicate n ' ')

private def encodeRun (digit : Char) (count : Nat) : String :=
  if count ≥ 10 && (digit == '0' || digit == 'f') then
    (if digit == '0' then "z" else "g") ++ toString count ++ "/"
  else String.ofList (List.replicate count digit)

private def pack (hexadecimal : String) : String := Id.run do
  let mut parts := #[]
  let mut digit := ' '
  let mut count := 0
  for c in hexadecimal do
    let lower := c.toLower
    if lower != digit then
      parts := parts.push (encodeRun digit count)
      digit := lower
      count := 0
    count := count + 1
  return String.join (parts.push (encodeRun digit count)).toList

private def renderMask (layout value : String) : IO String := do
  require (value.startsWith "0x") s!"Packed mask is not hexadecimal: {value.take 24}"
  let mut encoded := pack (value.drop 2).toString
  let pieces := (layout.splitOn "\"").toArray
  require (pieces.size ≥ 3 && pieces.size % 2 == 1) "Invalid packed mask layout"
  let mut result := #[]
  for index in [:pieces.size] do
    let piece := pieces[index]!
    if index % 2 == 0 then
      result := result.push piece
    else
      let width := if index + 2 == pieces.size then encoded.length else piece.length
      result := result.push (encoded.take width).toString
      encoded := (encoded.drop width).toString
  return "sunMask%" ++ String.intercalate "\"" result.toList ++ "]"

private def wrapped (words : Array String) (indentation width : Nat) : String := Id.run do
  let mut lines := #[]
  let mut line := ""
  for word in words do
    if !line.isEmpty && line.length + word.length + 1 > width then
      lines := lines.push (spaces indentation ++ line)
      line := ""
    line := if line.isEmpty then word else line ++ " " ++ word
  return String.intercalate "\n" (lines.push (spaces indentation ++ line)).toList

private def cutTree (fuel indentation : Nat) (cuts : Array String) : String :=
  match fuel with
  | 0 => ""
  | remaining + 1 =>
    let startText := spaces indentation
    if cuts.size ≤ 28 then
      let fields := cuts.mapIdx fun index cut => if index + 1 < cuts.size then cut ++ "," else cut
      startText ++ "(.leaf [\n" ++ wrapped fields (indentation + 2) (92 - indentation) ++ "])"
    else
      let middle := cuts.size / 2
      startText ++ "(.branch\n" ++ cutTree remaining (indentation + 2) (cuts.extract 0 middle) ++
        "\n" ++ cutTree remaining (indentation + 2) (cuts.extract middle cuts.size) ++ ")"

private def fitCutLine (line : String) : String :=
  if line.length ≤ 100 then line
  else
    let (padding, contents) := line.toList.span (· == ' ')
    let fields := (String.ofList contents).splitOn " "
    match fields.reverse with
    | last :: previous =>
      String.ofList padding ++ String.intercalate " " previous.reverse ++ "\n" ++
        spaces (padding.length + 2) ++ last
    | [] => line

private def renderCuts (cuts : Array String) : String :=
  String.intercalate "\n" (((cutTree 32 2 cuts).splitOn "\n").map fitCutLine)

private def bindingName (line : String) : Option String :=
  let words := line.splitToList Char.isWhitespace
  match words.dropWhile fun word => word == "private" || word == "noncomputable" ||
      word == "public" with
  | "def" :: name :: _ | "abbrev" :: name :: _ => some name
  | _ => none

private def boundary (line : String) : Bool :=
  (bindingName line).isSome || line.isEmpty ||
    ["theorem ", "private theorem ", "lemma ", "private lemma ", "end ", "/-", "--",
      "set_option ", "#", "open "].any (fun command => line.startsWith command)

private inductive Section where
  | plain (line : String)
  | binding (name contents : String)
  | proof (name contents : String)

private def blockStart (line : String) : Option (String × Bool) :=
  if let some name := bindingName line then some (name, false)
  else
    let words := (line.splitToList Char.isWhitespace).dropWhile (· == "private")
    match words with
    | "theorem" :: name :: _ | "lemma" :: name :: _ => some (name, true)
    | _ => none

private def finishBlock (name : String) (isProof : Bool) (lines : Array String) : Section :=
  let text := String.intercalate "\n" lines.toList
  if isProof then .proof name text else .binding name text

private def sections (source : String) : Array Section := Id.run do
  let mut result := #[]
  let mut active := none
  let mut body := #[]
  for line in source.splitOn "\n" do
    if boundary line then
      if let some (name, isProof) := active then
        result := result.push (finishBlock name isProof body)
      active := blockStart line
      body := #[]
    if active.isSome then
      body := body.push line
    else
      result := result.push (.plain line)
  if let some (name, isProof) := active then
    result := result.push (finishBlock name isProof body)
  return result

private def bindingParts (contents : String) : IO (String × String) :=
  match contents.splitOn ":=" with
  | header :: body :: rest => pure (header ++ ":=", String.intercalate ":=" (body :: rest))
  | _ => throw (IO.userError s!"Missing data body after {contents.take 60}")

private def bindingDefinitions (sections : Array Section) : IO (Std.HashMap String String) := do
  let mut result := {}
  for block in sections do
    if let .binding name contents := block then
      let (_, body) ← bindingParts contents
      result := result.insert name body
  return result

private def expandDefinition (definitions : Std.HashMap String String) (root : String) : IO (Array String) := do
  let rec visit (fuel : Nat) (name : String) (active : Std.HashMap String Unit) : IO (Array String) := do
    match fuel with
    | 0 => throw (IO.userError s!"Reference cycle while expanding {root}")
    | fuel + 1 =>
      require (!active.contains name) s!"Reference cycle while expanding {name}"
      let some body := definitions[name]? | throw (IO.userError s!"Missing generated binding {name}")
      let mut result := #[]
      for token in words body do
        if definitions.contains token then
          result := result ++ (← visit fuel token (active.insert name ()))
        else if numeric token then
          result := result.push token
      return result
  visit definitions.size root {}

private def validateOrderedJoin (label : String) (definitions : Std.HashMap String String)
    (root : String) (expected : Array String) : IO Unit := do
  let actual ← expandDefinition definitions root
  require (actual == expected) s!"Changed ordered join in {label}.{root}"

private def camel (source : String) : String :=
  match source.splitOn "_" with
  | [] => source
  | first :: rest => first ++ String.join (rest.map fun piece =>
    if (piece.toList.headD ' ').isDigit then "x" ++ piece else piece.capitalize)

private def normalizeResidualName (source : String) : String :=
  if source.startsWith "geoUnion" || source.startsWith "geoFlag" then
    camel source
  else if source.startsWith "gPool" && source.contains "_pool" then
    camel source
  else if source.startsWith "layer" && source.contains "_" && source.contains "Part" then
    camel source
  else source

private def normalizeGeneratedText (source : String) : String :=
  Id.run do
    let mut parts := #[]
    let mut current := ""
    for character in source do
      if wordCharacter character then
        current := current.push character
      else
        if !current.isEmpty then
          parts := parts.push (normalizeResidualName current)
          current := ""
        parts := parts.push character.toString
    if !current.isEmpty then
      parts := parts.push (normalizeResidualName current)
    String.join parts.toList

private def generatedSuffix (source : String) : Bool :=
  match source.toList with
  | character :: _ => character.isDigit
  | [] => false

private def restoreGeneratedSeparator (source pattern replacement : String) : String :=
  let pieces := source.splitOn pattern
  match pieces with
  | [_] => source
  | _ :: rest =>
      if rest.all generatedSuffix then String.intercalate replacement pieces else source
  | [] => source

private def restoreGeneratedName (source : String) : String :=
  restoreGeneratedSeparator
    (restoreGeneratedSeparator (restoreGeneratedSeparator source "Part" "_part_")
      "Entry" "_entry_") "Hex" "_hex_"

private def localName (moduleName name : String) : String :=
  let startText := (moduleName.drop 7).toString.decapitalize
  if name.startsWith startText then
    let remainder := (name.drop startText.length).toString
    if (remainder.toList.headD ' ').isUpper then remainder.decapitalize else name
  else name

private def upstreamBindings (source : String) : IO (Std.HashMap String String) := do
  let mut result := {}
  for block in sections source do
    if let .binding name contents := block then
      let (_, body) ← bindingParts contents
      result := result.insert (camel name) body
  return result

private def takeNumber (numbers : Array String) (index : Nat) (name : String) : IO String :=
  match numbers[index]? with
  | some value => pure value
  | none => throw (IO.userError s!"Extra numeric field at {index} in {name}")

private def numberFor (layout value : String) : IO String := do
  if (layout.startsWith "0x") == (value.startsWith "0x") then return value
  if value == "0x0" then return "0"
  if value == "0" then return "0x0"
  throw (IO.userError s!"Changed number notation from {value.take 25} to {layout.take 25}")

private def renderBody (name source template : String) (initial : Std.HashMap String String) :
    IO (String × Std.HashMap String String) := do
  require (treeShape source == treeShape template) s!"Changed tree shape in {name}"
  let numbers := originalNumbers source
  let mut index := 0
  let mut masks := initial
  let mut output := #[]
  for part in ← fragments template do
    match part with
    | .text value => output := output.push value
    | .number layout =>
      output := output.push (← numberFor layout (← takeNumber numbers index name))
      index := index + 1
    | .packed layout =>
      output := output.push (← renderMask layout (← takeNumber numbers index name))
      index := index + 1
    | .reference key =>
      let value ← takeNumber numbers index name
      if let some earlier := masks[key]? then
        require (value == earlier) s!"Two upstream values assigned to {key}"
      masks := masks.insert key value
      output := output.push key
      index := index + 1
  require (index == numbers.size) s!"Missing numeric fields in {name}: {index}/{numbers.size}"
  return (String.join output.toList, masks)

private structure ConvertedModule where
  file : System.FilePath
  sections : Array Section

private def cutPartRoot (name : String) : Option String :=
  match (restoreGeneratedName name).splitOn "_part_" with
  | [batch, suffix] =>
      if suffix.toNat?.isSome && batch.endsWith "Batch" then
        some (batch.dropEnd 5).toString
      else none
  | _ => none

private def generatedHelper (name : String) : Bool :=
  let patterns := ["_part_", "_entry_", "_hex_"]
  patterns.any fun pattern =>
    name.contains pattern ||
      (words name).any fun token => (restoreGeneratedName token).contains pattern

private def generatedPrefixFromTokens : List String → Option String
  | [] => none
  | token :: rest =>
      let canonical := restoreGeneratedName token
      if generatedHelper canonical then
        (if canonical.contains "_part_" then canonical.splitOn "_part_"
        else if canonical.contains "_entry_" then canonical.splitOn "_entry_"
        else canonical.splitOn "_hex_").head?
      else generatedPrefixFromTokens rest

private def generatedPrefix (source : String) : Option String :=
  generatedPrefixFromTokens (words source)

private def cutPartSource (numbers : Array String) : String :=
  "leaf " ++ String.intercalate " " numbers.toList

private def treeLexemes (source : String) : Array String :=
  Id.run do
    let mut result := #[]
    let mut current := ""
    for character in source do
      if wordCharacter character then
        current := current.push character
      else
        if !current.isEmpty then
          result := result.push current
          current := ""
        if character == '(' || character == ')' || character == '[' ||
            character == ']' || character == '⟨' || character == '⟩' ||
            character == '.' then
          result := result.push character.toString
    if !current.isEmpty then result := result.push current
    result

private def observeGenerated (name source : String) (parts : Array Fragment)
    (hexHelpers : Std.HashMap String Unit) (initial : Std.HashMap String String) :
    IO (Std.HashMap String String) := do
  let numbers := originalNumbers source
  let mut index := 0
  let mut masks := initial
  for part in parts do
    match part with
    | .text text =>
      for token in words text do
        if hexHelpers.contains token then
          let value ← takeNumber numbers index name
          masks := masks.insert token value
          index := index + 1
    | .number layout =>
      let value ← takeNumber numbers index name
      discard (numberFor layout value)
      index := index + 1
    | .packed layout =>
      let value ← takeNumber numbers index name
      let rendered ← renderMask layout value
      let key := String.intercalate " " (treeLexemes rendered).toList
      masks := masks.insert ("( " ++ key ++ " )") value
      index := index + 1
    | .reference key =>
      let value ← takeNumber numbers index name
      if let some earlier := masks[key]? then
        require (value == earlier) s!"Two upstream values assigned to {key}"
      masks := masks.insert key value
      index := index + 1
  require (index == numbers.size) s!"Missing generated values in {name}: {index}/{numbers.size}"
  return masks

private def payload (tokens : Array String) (index : Nat) :
    Except String (String × Nat) := do
  let some first := tokens[index]? | throw "Missing tree leaf payload"
  if first == "[" || first == "⟨" then
    let closing := if first == "[" then "]" else "⟩"
    let mut current := index + 1
    let mut values := #[]
    while true do
      let some token := tokens[current]? | throw "Unclosed tree leaf payload"
      if token == closing then
        return (String.intercalate " " values.toList, current + 1)
      values := values.push token
      current := current + 1
    throw "Unclosed tree leaf payload"
  if first == "(" then
    let mut current := index
    let mut depth := 0
    let mut values := #[]
    while true do
      let some token := tokens[current]? | throw "Unclosed parenthesized tree leaf payload"
      values := values.push token
      if token == "(" then depth := depth + 1
      if token == ")" then
        depth := depth - 1
        if depth == 0 then
          return (String.intercalate " " values.toList, current + 1)
      current := current + 1
    throw "Unclosed parenthesized tree leaf payload"
  return (first, index + 1)

private partial def treeFingerprintAt (tokens : Array String) (index : Nat)
    (helpers : Std.HashMap String String) (masks : Std.HashMap String String) :
    Except String (Array String × Nat) := do
  let some first := tokens[index]? | throw s!"Missing tree expression at {index}/{tokens.size}"
  if first != "(" then
    let some helper := helpers[first]? | throw s!"Unknown generated tree helper {first}"
    let helperTokens := treeLexemes helper
    let (result, after) ← treeFingerprintAt helperTokens 0 helpers masks
    if after != helperTokens.size then throw "Unparsed generated tree helper"
    return (result, index + 1)
  let mut current := index + 1
  if tokens[current]? == some "." then current := current + 1
  let some constructor := tokens[current]? | throw "Missing tree constructor"
  current := current + 1
  match constructor with
  | "leaf" =>
      let (value, next) ← payload tokens current
      let value := masks[value]?.getD value
      let some closing := tokens[next]? | throw "Missing tree leaf closing parenthesis"
      if closing != ")" then
        throw s!"Malformed tree leaf at {next}: {closing} after {tokens[next - 1]?.getD "?"}"
      pure (#[("leaf" : String), value], next + 1)
  | "node" =>
      let (firstTree, afterFirst) ← treeFingerprintAt tokens current helpers masks
      let (secondTree, afterSecond) ← treeFingerprintAt tokens afterFirst helpers masks
      let some closing := tokens[afterSecond]? | throw "Missing tree node closing parenthesis"
      if closing != ")" then throw "Malformed tree node"
      pure (#[("node" : String)] ++ firstTree ++ secondTree, afterSecond + 1)
  | "split" =>
      let (entries, afterEntries) ← payload tokens current
      let (firstTree, afterFirst) ← treeFingerprintAt tokens afterEntries helpers masks
      let (secondTree, afterSecond) ← treeFingerprintAt tokens afterFirst helpers masks
      let (thirdTree, afterThird) ← treeFingerprintAt tokens afterSecond helpers masks
      let (fourthTree, afterFourth) ← treeFingerprintAt tokens afterThird helpers masks
      let some closing := tokens[afterFourth]? | throw "Missing tree split closing parenthesis"
      if closing != ")" then throw "Malformed tree split"
      pure (#[("split" : String), entries] ++ firstTree ++ secondTree ++ thirdTree ++ fourthTree,
        afterFourth + 1)
  | _ => throw s!"Unknown tree constructor {constructor}"

private def treeFingerprintResult (source : String) (helpers masks : Std.HashMap String String) :
    Except String (Array String) := do
  let tokens := treeLexemes source
  let (result, index) ← treeFingerprintAt tokens 0 helpers masks
  if index != tokens.size then throw s!"Unparsed tree tokens after {index}/{tokens.size}"
  pure result

private def treeFingerprint (source : String) (helpers masks : Std.HashMap String String) :
    IO (Array String) := do
  IO.ofExcept (treeFingerprintResult source helpers masks)

private def treeExpression (source : String) : Bool :=
  match treeLexemes source |>.toList with
  | "(" :: "." :: constructor :: _ =>
      constructor == "leaf" || constructor == "node" || constructor == "split"
  | _ => false

private def generatedAliasTarget (source : String) : Option String :=
  match words source with
  | [target] => some (restoreGeneratedName target)
  | _ => none

private def hexDigit (character : Char) : Option Nat :=
  if character.isDigit then some (character.toNat - '0'.toNat)
  else if character ≥ 'a' && character ≤ 'f' then some (10 + character.toNat - 'a'.toNat)
  else if character ≥ 'A' && character ≤ 'F' then some (10 + character.toNat - 'A'.toNat)
  else none

private def parseNatural (token : String) : Option Nat :=
  if token.startsWith "0x" then
    token.drop 2 |>.toString.toList |>.mapM hexDigit |>.map (List.foldl (fun value digit => 16 * value + digit) 0)
  else token.toNat?

private def helperValue (layout : String) : Option Nat := Id.run do
  let numbers := originalNumbers layout
  if numbers.size < 3 || (numbers.size - 1) % 2 != 0 then return none
  let some initial := parseNatural numbers[0]! | return none
  let mut value := initial
  let mut index := 1
  while index < numbers.size do
    let some shift := parseNatural numbers[index]! | return none
    let some chunk := parseNatural numbers[index + 1]! | return none
    value := (value <<< shift) ||| chunk
    index := index + 2
  return some value

private def validateHelperValues (name : String)
    (helpers masks : Std.HashMap String String) : IO Unit := do
  for (helper, expectedText) in masks.toArray do
    let some layout := helpers[helper]? | continue
    let some expected := parseNatural expectedText | continue
    let some actual := helperValue layout | continue
    require (actual == expected) s!"Changed generated helper body in {name}: {helper}"

private def validateHelperReferences (name : String) (fuel : Nat) (source : String)
    (helpers : Std.HashMap String String) : IO Unit := do
  match fuel with
  | 0 => throw (IO.userError s!"Generated helper expansion exceeded its bound in {name}")
  | fuel + 1 =>
    for token in treeLexemes source do
      let canonical := camel token
      if generatedHelper canonical then
        if let some helper := helpers[token]? then
          validateHelperReferences name fuel helper helpers
        else if let some helper := helpers[canonical]? then
          validateHelperReferences name fuel helper helpers
        else
          throw (IO.userError s!"Unknown generated helper in {name}: {canonical}")

private def expandTreeTokens (fuel : Nat) (source : String)
    (helpers : Std.HashMap String String) : IO (Array String) := do
  match fuel with
  | 0 => throw (IO.userError "Generated tree expansion exceeded its bound")
  | fuel + 1 =>
    let mut result := #[]
    for token in treeLexemes source do
      let canonical := camel token
      if let some helper := helpers[canonical]? then
        result := result ++ (← expandTreeTokens fuel helper helpers)
      else
        result := result.push canonical
    return result

private def compareExpandedTree (name source layout : String)
    (helpers : Std.HashMap String String) : IO Unit := do
  require (treeExpression source) s!"Expected a generated tree in {name}"
  let expected ← expandTreeTokens 100000 source {}
  let actual ← expandTreeTokens 100000 layout helpers
  require (actual == expected) s!"Generated tree order differs in {name}"

private def compareGeneratedTree (name source layout : String)
    (helpers knownHelpers masks : Std.HashMap String String) (strict : Bool := false) : IO Unit := do
  validateHelperReferences name 100000 layout knownHelpers
  if !treeExpression source then
    return
  match treeFingerprintResult source {} {}, treeFingerprintResult layout helpers masks with
  | .ok expected, .ok actual =>
      if actual != expected then
        let mut index := 0
        while index < min actual.size expected.size && actual[index]! == expected[index]! do
          index := index + 1
        let expectedValue := expected[index]?.getD "<end>"
        let actualValue := actual[index]?.getD "<end>"
        throw (IO.userError s!"Generated tree order differs in {name} at {index}: expected {expectedValue}, actual {actualValue}")
  | expectedResult, actualResult =>
      if strict then
        let expected := match expectedResult with
          | .error message => message
          | .ok _ => ""
        let actual := match actualResult with
          | .error message => message
          | .ok _ => ""
        if !expected.isEmpty || !actual.isEmpty then
          throw (IO.userError s!"Could not compare generated tree {name}: {expected}; {actual}")

private def allGeneratedHelperLayouts (directory : System.FilePath) : IO (Std.HashMap String String) := do
  let mut result : Std.HashMap String String := {}
  for entry in ← directory.readDir do
    if entry.path.extension != some "lean" then
      continue
    for block in sections (← IO.FS.readFile entry.path) do
      if let .binding name contents := block then
        if generatedHelper name then
          let (_, layout) ← bindingParts contents
          result := result.insert name layout
  return result

private def convert (moduleName : String) (templates : Array System.FilePath)
    (bindings knownHelpers : Std.HashMap String String) :
    IO (Array ConvertedModule × Std.HashMap String String) := do
  let mut converted := #[]
  let mut masks := {}
  let mut seen : Std.HashMap String Unit := {}
  let mut cutPositions : Std.HashMap String Nat := {}
  let mut helperParts : Std.HashMap String (Array Fragment) := {}
  let mut hexHelpers : Std.HashMap String Unit := {}
  let mut helperLayouts : Std.HashMap String String := {}
  for file in templates do
    for block in sections (← IO.FS.readFile file) do
      if let .binding name contents := block then
        if generatedHelper name then
          let (_, layout) ← bindingParts contents
          helperLayouts := helperLayouts.insert name layout
  for file in templates do
    let mut updated := #[]
    for block in sections (← IO.FS.readFile file) do
      let .binding portName contents := block | do
        updated := updated.push block
        continue
      if portName.startsWith "certificate" then
        updated := updated.push block
      else
        let (header, layout) ← bindingParts contents
        if let some cutName := cutPartRoot portName then
          let some source := bindings[cutName]?
            | throw (IO.userError s!"Missing original cut list for {portName}")
          let numbers := originalNumbers source
          let position := cutPositions[cutName]?.getD 0
          let count := (originalNumbers layout).size
          require (position + count ≤ numbers.size)
            s!"Too many cut values in {portName}: {position + count}/{numbers.size}"
          let values := numbers.extract position (position + count)
          let body ← if count == 0 then pure layout else do
            let (body, _) ← renderBody s!"{moduleName}.{portName}" (cutPartSource values) layout {}
            pure body
          cutPositions := cutPositions.insert cutName (position + count)
          updated := updated.push (.binding portName (header ++ body))
          continue
        if generatedHelper portName then
          let some helperPrefix := generatedPrefix portName
            | throw (IO.userError s!"Missing generated helper prefix for {portName}")
          let parts ← fragments layout
          let previous := helperParts[helperPrefix]?.getD #[]
          helperParts := helperParts.insert helperPrefix (previous ++ parts)
          if (restoreGeneratedName portName).contains "_hex_" then
            hexHelpers := hexHelpers.insert portName ()
          updated := updated.push block
          continue
        if generatedHelper layout then
          let name := localName moduleName portName
          if bindings.contains name then
            let some helperPrefix := generatedPrefix layout
              | throw (IO.userError s!"Missing generated root prefix for {portName}")
            let some source := bindings[name]?
              | throw (IO.userError s!"Missing generated source for {portName}")
            let parts := helperParts[helperPrefix]?.getD #[]
            masks := (← observeGenerated s!"{moduleName}.{name}" source parts hexHelpers masks)
            compareGeneratedTree s!"{moduleName}.{name}" source layout helperLayouts knownHelpers masks
            seen := seen.insert name ()
          updated := updated.push block
          continue
        let name := localName moduleName portName
        if layout.trimAsciiEnd.toString.endsWith ".toList" && bindings.contains name then
          require (layout.trimAscii.toString == portName ++ "Batch.toList")
            s!"Cut alias {portName} does not refer to its own checked batch"
          seen := seen.insert name ()
          updated := updated.push (.binding portName (header ++ " " ++ portName ++ "Batch.toList"))
        else if portName.endsWith "Batch" && (header.splitOn "CutBatch").length == 2 then
          let some source := bindings[(name.dropEnd 5).toString]?
            | throw (IO.userError s!"Missing original cut list for {portName}")
          let data := originalNumbers source
          require (data.size > 100) s!"Unexpected balanced cut list {portName}"
          if layout.trimAscii.toString.contains (portName ++ "Part") ||
              layout.trimAscii.toString.contains (portName ++ "_part_") then
            updated := updated.push block
          else
            updated := updated.push (.binding portName (header ++ "\n" ++ renderCuts data))
        else
          let some source := bindings[name]?
            | throw (IO.userError s!"Missing original data declaration {moduleName}.{name}")
          let (body, nextMasks) ← renderBody s!"{moduleName}.{name}" source layout masks
          masks := nextMasks
          seen := seen.insert name ()
          updated := updated.push (.binding portName (header ++ body))
    converted := converted.push ⟨file, updated⟩
  for (name, position) in cutPositions.toList do
    let some source := bindings[name]?
      | throw (IO.userError s!"Missing original cut list for {name}")
    require (position == (originalNumbers source).size)
      s!"Missing cut values for {name}: {position}/{(originalNumbers source).size}"
  require (seen.size == bindings.size) s!"Missing original definitions in {moduleName}"
  let definitions ← bindingDefinitions (converted.flatMap (·.sections))
  for (name, source) in bindings.toArray do
    if let some body := definitions[name]? then
      if (words body).any fun token => (restoreGeneratedName token).contains "_part_" then
        if name.contains "cuts" || name.endsWith "Batch" then
          validateOrderedJoin moduleName definitions name (originalNumbers source)
  return (converted, masks)

private def render (converted : ConvertedModule) (masks : Std.HashMap String String) :
    IO (String × Nat) := do
  let mut result := #[]
  let mut maskCount := 0
  for block in converted.sections do
    match block with
    | .plain line | .proof _ line => result := result.push line
    | .binding name contents =>
      if name.startsWith "certificate" then
        let some value := masks[name]? | throw (IO.userError s!"Unused packed mask {name}")
        let (header, layout) ← bindingParts contents
        let [startText, remainder] := layout.splitOn "sunMask%"
          | throw (IO.userError s!"Missing packing layout for {name}")
        let [quoted, suffix] := remainder.splitOn "]"
          | throw (IO.userError s!"Invalid packing layout for {name}")
        result := result.push (header ++ startText ++ (← renderMask quoted value) ++ suffix)
        maskCount := maskCount + 1
      else
        result := result.push contents
  return (String.intercalate "\n" result.toList, maskCount)

private def certificateMaskCount (masks : Std.HashMap String String) : Nat :=
  masks.toArray.foldl (fun total (key, _) =>
    if key.startsWith "certificate" then total + 1 else total) 0

private def familyModules (name : String) : Bool :=
  ["Geo", "Cut", "Moves", "Layers", "Done", "FacesFamily"].any fun startText =>
    name.startsWith ("A273568Quad" ++ startText)

private def layerModules (moduleName : String) (directory : System.FilePath)
    (bindings : Std.HashMap String String) : IO (Array System.FilePath) := do
  let layers := (Array.range bindings.size).map fun index =>
    directory / (moduleName ++ "Layer" ++ toString index ++ ".lean")
  let masks := directory / (moduleName ++ "Masks.lean")
  return if ← masks.pathExists then layers.push masks else layers

private def writeLayerIndex (name : String) (count : Nat)
    (template output : System.FilePath) : IO Unit := do
  let original ← IO.FS.readFile template
  let header :: _ :: _ := original.splitOn "public import "
    | throw (IO.userError s!"Missing imports in {name}")
  let imports := (Array.range count).map fun index =>
    s!"public import LeanPool.SunFourSquareCubic.{name}Layer{index}\n"
  let family := (name.drop "A273568QuadLayers".length).toString
  let contents := header ++ String.join imports.toList ++
    s!"\n/-! # Verified finite mask data for family {family} -/\n"
  IO.FS.writeFile output contents
  require (contents == original) s!"Regenerated layer index differs: {name}"

private def regenerateModule (source : System.FilePath) (templates output : System.FilePath)
    (knownHelpers : Std.HashMap String String) :
    IO (Nat × Nat) := do
  let some name := source.fileStem | throw (IO.userError "Missing module name")
  let some file := source.fileName | throw (IO.userError "Missing module file name")
  let bindings ← upstreamBindings (← IO.FS.readFile source)
  let parts ← if name.startsWith "A273568QuadLayers" then
      layerModules name templates bindings
    else if name == "A273568QuadDone6" || name == "A273568QuadDone8" then
      let groups := Array.range 4
      let initial := groups.map fun group => templates / s!"{name}Initial{group}.lean"
      let final := groups.map fun group => templates / s!"{name}Final{group}.lean"
      pure (initial ++ final ++ #[templates / s!"{name}Kept.lean", templates / file])
    else pure #[templates / file]
  let (converted, masks) ← convert name parts bindings knownHelpers
  let mut count := 0
  let mut drift := #[]
  for item in converted do
    let (rawContents, renderedMasks) ← render item masks
    let contents := normalizeGeneratedText rawContents
    let some name := item.file.fileName | throw (IO.userError "Missing output file name")
    IO.FS.writeFile (output / name) contents
    if contents != (← IO.FS.readFile item.file) then
      drift := drift.push name
    count := count + renderedMasks
  let expected := certificateMaskCount masks
  require (count == expected) s!"Missing mask definitions in {name}: rendered {count}, expected {expected}"
  require drift.isEmpty s!"Regenerated files differ: {String.intercalate ", " drift.toList}"
  if name.startsWith "A273568QuadLayers" then
    writeLayerIndex name bindings.size (templates / file) (output / file)
  return (converted.size, bindings.size)

private def proofSources (source : String) : Std.HashMap String String := Id.run do
  let mut proofs := {}
  for block in sections source do
    if let .proof name contents := block then
      proofs := proofs.insert name contents
  return proofs

private def entryToken (kind : Char) (token : String) : Bool :=
  match token.toList with
  | first :: next :: _ => first == kind && next.isDigit
  | _ => false

private def treeTokens (kind : Char) (source : String) : Array String :=
  ((words source).filter fun word => word == "split" || word == "leaf" || entryToken kind word
    ).toArray

private def restoreTree (kind : Char) (name : String) (expected : Array String) (layout : String) :
    IO String := do
  let mut index := 0
  let mut rendered := #[]
  for token in lexemes layout do
    if token == "split" || token == "leaf" || entryToken kind token then
      let some original := expected[index]?
        | throw (IO.userError s!"Extra tree entry in {name}")
      require ((token == "split") == (original == "split") &&
        (token == "leaf") == (original == "leaf")) s!"Changed tree constructor in {name}"
      if entryToken kind token then
        require (token == camel original) s!"Changed ordered tree reference in {name}"
      rendered := rendered.push (camel original)
      index := index + 1
    else rendered := rendered.push token
  require (index == expected.size) s!"Missing tree entries in {name}"
  return String.join rendered.toList

private inductive PanelTree where
  | leaf (entries : Array String)
  | split (first second third fourth : PanelTree)

private def parsePanel (tokens : Array String) (start : Nat) :
    Nat → Except String (PanelTree × Nat)
  | 0 => .error "Panel subdivision depth exceeded"
  | fuel + 1 => do
    match tokens[start]? with
    | some "leaf" =>
      let mut endIndex := start + 1
      while endIndex < tokens.size && entryToken 'e' tokens[endIndex]! do
        endIndex := endIndex + 1
      pure (.leaf (tokens.extract (start + 1) endIndex), endIndex)
    | some "split" =>
      let (first, afterFirst) ← parsePanel tokens (start + 1) fuel
      let (second, afterSecond) ← parsePanel tokens afterFirst fuel
      let (third, afterThird) ← parsePanel tokens afterSecond fuel
      let (fourth, afterFourth) ← parsePanel tokens afterThird fuel
      pure (.split first second third fourth, afterFourth)
    | _ => .error s!"Expected a panel subdivision at position {start}"

private def PanelTree.tokens : PanelTree → Array String
  | .leaf entries => #["leaf"] ++ entries
  | .split first second third fourth =>
    #["split"] ++ first.tokens ++ second.tokens ++ third.tokens ++ fourth.tokens

private abbrev Direction := Int × Int × Int

private def directions : Array Direction := #[(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]

private def panelChild (center radius sign : Direction) : Direction :=
  (2 * center.1 + sign.1 * radius.1,
    2 * center.2.1 + sign.2.1 * radius.2.1, 2 * center.2.2 + sign.2.2 * radius.2.2)

private def panelAt (address : List Char) (tree : PanelTree) (center radius : Direction) :
    Except String (PanelTree × Direction) :=
  match address with
  | [] => pure (tree, center)
  | digit :: rest => do
    let .split first second third fourth := tree
      | throw "A split path descends past the end of an upstream panel"
    let index := digit.toNat - '0'.toNat
    let some child := (#[first, second, third, fourth])[index]?
      | throw "Invalid panel child index"
    panelAt rest child (panelChild center radius directions[index]!) radius

private def proved (contents : String) : IO (String × String) :=
  match contents.splitOn ":=" with
  | statement :: proof :: trailing => pure (statement, String.intercalate ":=" (proof :: trailing))
  | _ => throw (IO.userError s!"Missing certificate check in {contents.take 60}")

private def writeReplay (template output : System.FilePath) (contents : String) : IO Unit := do
  let some name := template.fileName | throw (IO.userError "Missing replay file name")
  IO.FS.writeFile (output / name) contents
  require (contents == (← IO.FS.readFile template)) s!"Regenerated files differ: {name}"

private def directionAt (numbers : Array String) (index : Nat) : Direction :=
  ((numbers[index]!).toInt!, (numbers[index + 1]!).toInt!,
    (numbers[index + 2]!).toInt!)

private def directionText (v : Direction) : String := s!"({v.1}, {v.2.1}, {v.2.2})"

private def panelStatement (name portName source layout : String) (address : List Char)
    (splitModule : Bool) : IO String := do
  let (raw, _) ← proved source
  let numbers := originalNumbers raw
  require (numbers.size == 11) s!"Invalid panel statement for {name}"
  let center := directionAt numbers 5
  let radius := directionAt numbers 8
  let positioned := address.foldl
    (fun current digit => panelChild current radius directions[digit.toNat - '0'.toNat]!) center
  let parity := if (words raw).contains "false" then "false" else "true"
  let prime := numbers[0]!
  let hypothesis := s!"certify {prime} ds{prime} {numbers[1]!} {parity} " ++
    s!"{directionText (directionAt numbers 2)} {directionText positioned} {directionText radius} "
  let expected := hypothesis ++ portName ++ " = true"
  let (statement, proofLayout) ← proved layout
  let [_prefix, body] := statement.splitOn ("theorem ok" ++ portName ++ " :")
    | throw (IO.userError s!"Missing statement for {portName}")
  require ((body.toList.filter (!·.isWhitespace)) == (expected.toList.filter (!·.isWhitespace)))
    s!"Changed panel checker statement for {portName}"
  if splitModule then
    let identifiers := (Array.range 4).map fun i =>
      portName ++ (if address.isEmpty then "Part" else "") ++ toString i
    let calls := String.intercalate "\n" (identifiers.toList.map fun child => "    ok" ++ child)
    return statement ++ ":= by\n  unfold " ++ portName ++
      "\n  exact certify_split_of_true\n" ++ calls
  let [spacing, suffix] := proofLayout.splitOn "decide +kernel"
    | throw (IO.userError s!"Missing kernel replay for {portName}")
  require (spacing.trimAscii.toString == "by" && suffix.trimAscii.isEmpty)
    s!"Changed kernel replay for {portName}"
  return statement ++ ":=" ++ spacing ++ "decide +kernel" ++ suffix

private def panelDefinition (portName definition : String) (data : Std.HashMap String String) :
    IO (String × String × List Char × Bool) := do
  let (name, address) := match portName.splitOn "Part" with
    | [root, route] => (root, route.toList)
    | _ => (portName, [])
  let (header, layout) ← bindingParts definition
  let some raw := data[name]? | throw (IO.userError s!"Missing original panel {name}")
  let tokens := treeTokens 'e' raw
  let (tree, endIndex) ← IO.ofExcept (parsePanel tokens 0 40)
  require (endIndex == tokens.size) s!"Extra upstream entries in {name}"
  let (subtree, _) ← IO.ofExcept (panelAt address tree (0, 0, 0) (0, 0, 0))
  let splitModule := !(treeTokens 'e' layout).contains "leaf"
  let body ← if splitModule then
      let kids := (Array.range 4).map fun index =>
        portName ++ (if address.isEmpty then "Part" else "") ++ toString index
      pure ("\n  .split " ++ String.intercalate "\n    " kids.toList)
    else restoreTree 'e' portName subtree.tokens layout
  return (header ++ body, name, address, splitModule)

private def panelFile (file output : System.FilePath) (data proofs : Std.HashMap String String) :
    IO Unit := do
  let contents ← IO.FS.readFile file
  let mut result := #[]
  let mut savedProof := none
  for block in sections contents do
    match block with
    | .binding portName definition =>
      let (body, name, address, splitModule) ← panelDefinition portName definition data
      result := result.push body
      savedProof := some (name, portName, address, splitModule)
    | .proof _ proof =>
      let some (name, portName, address, splitModule) := savedProof
        | throw (IO.userError "Panel proof has no paired data")
      let some source := proofs["ok" ++ name]? | throw (IO.userError s!"Missing proof of {name}")
      result := result.push (← panelStatement name portName source proof address splitModule)
    | .plain line => result := result.push line
  writeReplay file output (String.intercalate "\n" result.toList)

private def tripleFile (file output : System.FilePath)
    (data proofs knownHelpers : Std.HashMap String String) : IO Unit := do
  let blocks := sections (← IO.FS.readFile file)
  let mut helperLayouts : Std.HashMap String String := {}
  for block in blocks do
    if let .binding helper contents := block then
      let (_, layout) ← bindingParts contents
      helperLayouts := helperLayouts.insert helper layout
  let mut rendered := #[]
  for block in blocks do
    match block with
    | .binding name definition =>
      if generatedHelper name then
        rendered := rendered.push definition
        continue
      let (header, layout) ← bindingParts definition
      if generatedHelper layout then
        let some raw := data[name]? | throw (IO.userError s!"Missing original triple tree {name}")
        if treeExpression raw then
          compareExpandedTree name raw layout helperLayouts
        else if let some expected := generatedAliasTarget raw then
          let some actual := generatedAliasTarget layout
            | throw (IO.userError s!"Changed generated alias in {name}")
          require (actual == expected) s!"Changed generated alias in {name}: expected {expected}, got {actual}"
        rendered := rendered.push definition
        continue
      let some raw := data[name]? | throw (IO.userError s!"Missing original triple tree {name}")
      compareExpandedTree name raw layout helperLayouts
      compareGeneratedTree name raw layout helperLayouts knownHelpers {} true
      rendered := rendered.push (header ++
        (← restoreTree 'o' name (treeTokens 'o' raw) layout))
    | .proof name proof =>
      let some original := proofs[name]? | throw (IO.userError s!"Missing original proof {name}")
      let (statement, _) ← proved proof
      let (raw, _) ← proved original
      let (body, _) ← renderBody name raw statement {}
      let some prime := (originalNumbers raw)[0]?
        | throw (IO.userError s!"Missing triple modulus in {name}")
      rendered := rendered.push (body ++
        s!":= by\n  rw [← fastCovered_eq masks{prime}_checked]" ++
        "\n  decide +kernel")
    | .plain line => rendered := rendered.push line
  writeReplay file output (String.intercalate "\n" rendered.toList)

private def hexDigits (fuel width value : Nat) : String :=
  match fuel with
  | 0 => ""
  | remaining + 1 =>
    if width ≤ 16 then
      let digits := Nat.toDigits 16 value
      String.ofList (List.replicate (width - digits.length) '0' ++ digits)
    else
      let lowerWidth := width / 2
      let lowerBits := 4 * lowerWidth
      hexDigits remaining (width - lowerWidth) (value >>> lowerBits) ++
        hexDigits remaining lowerWidth (value &&& ((1 <<< lowerBits) - 1))

private def asHex (value : Nat) : String :=
  "0x" ++ hexDigits 32 (value.log2 / 4 + 1) value

private def restoreNumericDefinition (name contents source : String) : IO String := do
  let (header, body) ← bindingParts contents
  let (rendered, _) ← renderBody name source body {}
  return header ++ rendered

private def entriesInCutList (source : String) : Array String :=
  ((source.splitOn "⟨").drop 1).toArray.map fun block =>
    (block.splitOn "⟩").headD ""

private def indexedSuffix (separator name : String) : Option (String × Nat) := do
  let [base, suffix] := name.splitOn separator | none
  let index ← suffix.toNat?
  pure (base, index)

private def chunkEntries (cuts : Array String) (index : Nat) : Array String :=
  cuts.extract (index * 24) ((index + 1) * 24)

private def removedMask (cuts : Array String) : IO Nat := do
  let mut mask := 0
  for cut in cuts do
    let some position := ((originalNumbers cut)[0]?.bind String.toNat?)
      | throw (IO.userError "A cut has no numeric bit position")
    mask := mask ||| (1 <<< position)
  return mask

private def restoreCheckMask (contents : String) (value : Nat) : IO String := do
  let [before, after] := contents.splitOn "sunMask%"
    | throw (IO.userError "Expected one mask in the replay check")
  let [layout, tailText] := after.splitOn "]"
    | throw (IO.userError "Invalid packed mask in the replay check")
  return before ++ (← renderMask layout (asHex value)) ++ tailText

private def groupProof (row name contents : String) (index size : Nat) : IO String := do
  let (statement, _) ← proved contents
  let group := (name.dropEnd "_checked".length).toString
  let checks := (Array.range size).map fun localIndex =>
    s!"{row}Chunk{index * 5 + localIndex}_checked"
  if let #[check] := checks then
    return statement ++ s!":= by\n  exact {check}"
  let commaChecks := checks.mapIdx fun position check =>
    if position + 1 < checks.size then check ++ "," else check
  return statement ++ s!":= by\n  simp only [{group}, removed_append,\n" ++
    wrapped commaChecks 4 91 ++ s!"]\n  unfold {group}Mask\n  decide +kernel"

private def pruningBlock (cuts : Array String) (bindings : Std.HashMap String String)
    (positions : Std.HashMap String Nat) (block : Section) : IO (String × Std.HashMap String Nat) := do
  match block with
  | .plain line => pure (line, positions)
  | .binding name contents =>
    if let some root := cutPartRoot name then
      let some source := bindings[root]?
        | throw (IO.userError s!"Missing original cut list for {name}")
      let numbers := originalNumbers source
      let position := positions[root]?.getD 0
      let (header, layout) ← bindingParts contents
      let count := (originalNumbers layout).size
      require (position + count ≤ numbers.size)
        s!"Too many cut values in {name}: {position + count}/{numbers.size}"
      let values := numbers.extract position (position + count)
      let body ← if count == 0 then pure layout else do
        let (body, _) ← renderBody name (cutPartSource values) layout {}
        pure body
      pure (header ++ body, positions.insert root (position + count))
    else if let some (_, index) := indexedSuffix "Chunk" name then
      let chunk := chunkEntries cuts index
      require (!chunk.isEmpty) s!"Empty or missing cut chunk {name}"
      pure ((← restoreNumericDefinition name contents (String.intercalate ", " chunk.toList)), positions)
    else if name.endsWith "Mask" then
      let some (_, index) := indexedSuffix "Group" (name.dropEnd 4).toString
        | throw (IO.userError s!"Missing cut group for {name}")
      let group := cuts.extract (index * 120) ((index + 1) * 120)
      pure ((← restoreNumericDefinition name contents (asHex (← removedMask group))), positions)
    else pure (contents, positions)
  | .proof name contents =>
    let base := (name.dropEnd "_checked".length).toString
    if let some (_, index) := indexedSuffix "Chunk" base then
      let replaced ← restoreCheckMask contents (← removedMask (chunkEntries cuts index))
      let (statement, _) ← proved replaced
      return (statement ++ ":= by\n  decide +kernel", positions)
    else if let some (row, index) := indexedSuffix "Group" base then
      let count := min 120 (cuts.size - index * 120)
      return (← groupProof row name contents index ((count + 23) / 24), positions)
    else pure (contents, positions)

private def partitionedPruning (file output : System.FilePath) (cuts : Array String)
    (bindings : Std.HashMap String String) : IO Unit := do
  let blocks := sections (← IO.FS.readFile file)
  let mut positions : Std.HashMap String Nat := {}
  let mut rendered := #[]
  for block in blocks do
    let (body, next) ← pruningBlock cuts bindings positions block
    rendered := rendered.push body
    positions := next
  for (name, position) in positions.toList do
    let some source := bindings[name]?
      | throw (IO.userError s!"Missing original cut list for {name}")
    require (position == (originalNumbers source).size)
      s!"Missing cut values for {name}: {position}/{(originalNumbers source).size}"
  writeReplay file output (String.intercalate "\n" rendered.toList)

private def allBits (width : Nat) : Nat := (1 <<< width) - 1

private def radialMask (residue radius : Nat) : Nat :=
  (List.range radius).foldl (fun mask index =>
    mask ||| (1 <<< ((3 * index + residue) ^ 2 / 3))) 0

private def stripMask (radials : Array Nat) (bound t z : Nat) : Nat :=
  let offset := (2 * t ^ 2 + 3 * z ^ 2 + 2) / 3
  let negative := radials[(2 * t) % 3]! &&& allBits ((2 * t) ^ 2 / 3 + 1)
  let positive := radials[t % 3]! &&& allBits (t ^ 2 / 3 + 1)
  ((negative ||| positive) &&& allBits (bound - offset)) <<< offset

private def rowValues (radials : Array Nat) (bound length parameter : Nat) : Array Nat :=
  (Array.range length).map fun z => stripMask radials bound (2 * parameter ^ 3 + 2 * z) z

private def unionMasks (values : Array Nat) : Nat := values.foldl (· ||| ·) 0

private def retainProof (_name contents : String) : IO String := pure contents

private def kernelCheck (contents : String) : IO String := do
  let (statement, layout) ← proved contents
  let [spacing, suffix] := layout.splitOn "decide +kernel"
    | throw (IO.userError s!"Missing kernel replay in {statement.take 70}")
  require (spacing.trimAscii.toString == "by" && suffix.trimAscii.isEmpty)
    s!"Changed kernel replay in {statement.take 70}"
  return statement ++ ":=" ++ spacing ++ "decide +kernel" ++ suffix

private def statementTokens (source : String) : Array String := Id.run do
  let mut result := #[]
  let mut current := ""
  for character in source do
    if wordCharacter character then
      current := current.push character
    else
      if !current.isEmpty then
        result := result.push current
        current := ""
      if !character.isWhitespace then
        result := result.push character.toString
  if !current.isEmpty then
    result := result.push current
  result

private def statementMap (source : String) : IO (Std.HashMap String (Array String)) := do
  let mut result := {}
  for block in sections source do
    if let .proof name contents := block then
      let (statement, _) ← proved contents
      result := result.insert name (statementTokens statement)
  return result

private def statementMatches (expected actual : Array String) : Bool :=
  expected == actual

private def mutateStatement (source : String) : Option String :=
  let rec visit (accum : List Char) : List Char → Option String
    | [] => none
    | character :: rest =>
        if character.isDigit then
          let replacement := if character == '0' then '1' else '0'
          some (String.ofList (accum.reverse ++ replacement :: rest))
        else visit (character :: accum) rest
  visit [] source.toList

private def restoreValues (file output : System.FilePath) (values : Std.HashMap String String)
    (proof : String → String → IO String := retainProof) : IO Unit := do
  let source ← IO.FS.readFile file
  let mut result := #[]
  let mut count := 0
  for block in sections source do
    match block with
    | .binding name contents =>
      match values[name]? with
      | some upstream =>
        result := result.push (← restoreNumericDefinition name contents upstream)
        count := count + 1
      | none => result := result.push contents
    | .proof name text => result := result.push (← proof name text)
    | .plain text => result := result.push text
  require (count == values.size) s!"Missing replacement declarations in {file}"
  writeReplay file output (String.intercalate "\n" result.toList)

private def radialProof (name contents : String) : IO String :=
  if name.startsWith "radial_" && name.endsWith "_checked" then kernelCheck contents
  else pure contents

private def rowProof (parameter : Nat) (name _contents : String) : IO String := do
  let value := 2 * parameter ^ 3
  if name == s!"rowMask{parameter}_checked" then
    let starts := #[0, 64, 128, 192, 256, 320, 384, 448]
    let steps := starts.reverse.toList.map fun start =>
      let stop := min 501 (start + 64)
      s!"  rw [show {stop} = {start} + {stop - start} from rfl,\n" ++
        s!"    rows_append_block, mask{parameter}From{start}_checked]\n"
    return s!"theorem {name} : rows 917504 554 {value} 501 = rowMask{parameter} := by\n" ++
      String.join steps ++ "  decide +kernel"
  let mask := (name.dropEnd "_checked".length).toString
  let some (_, start) := indexedSuffix "From" mask
    | throw (IO.userError s!"Unknown range partition proof {name}")
  let width := min 64 (501 - start)
  return s!"private theorem {name} :\n" ++
    s!"    rowBlock 917504 554 {value} {start} {width} = {mask} := by\n" ++
    "  rw [block_fixed]\n  decide +kernel"

private def packedProof (parameter : Nat) (name _contents : String) : IO String := do
  require (name == s!"packed{parameter}_checked") s!"Unknown assembled mask proof {name}"
  let previous := parameter - 1
  let startText := if parameter == 1 then "0" else s!"packed{parameter - 2}"
  return s!"theorem {name} :\n" ++
    s!"    ({startText} ||| rows 917504 554 (2 * {previous} ^ 3) 501 |||\n" ++
    s!"      rows 917504 554 (2 * {parameter} ^ 3) 501) = packed{parameter} := by\n" ++
    s!"  rw [show 2 * {previous} ^ 3 = {2 * previous ^ 3} from rfl,\n" ++
    s!"    show 2 * {parameter} ^ 3 = {2 * parameter ^ 3} from rfl, " ++
    s!"rowMask{previous}_checked, rowMask{parameter}_checked]\n  decide +kernel"

private def requiredRangeStatements : Array String := #[
  "computed", "packed1_checked", "packed3_checked", "packed5_checked", "packed7_checked",
  "check0", "check1", "check2", "check3"]

private def validateRangeStatements
    (source template : Std.HashMap String (Array String)) : IO Unit := do
  for name in requiredRangeStatements do
    let some expected := source[name]?
      | throw (IO.userError s!"Missing pinned range declaration: theorem {name}")
    let some actual := template[name]?
      | throw (IO.userError s!"Missing range theorem in templates: {name}")
    require (statementMatches expected actual)
      s!"Changed pinned range statement: {name}"

private def rangeFiles (upstream templates output : System.FilePath) : IO Nat := do
  let source ← IO.FS.readFile (upstream / "A273568Data.lean")
  let sourceStatements ← statementMap source
  let templateFiles := #[
    templates / "A273568Data.lean",
    templates / "A273568DataPacked1.lean", templates / "A273568DataPacked3.lean",
    templates / "A273568DataPacked5.lean", templates / "A273568DataPacked7.lean",
    templates / "A273568DataCheck0.lean", templates / "A273568DataCheck1.lean",
    templates / "A273568DataCheck2.lean", templates / "A273568DataCheck3.lean"]
  let mut templateStatements : Std.HashMap String (Array String) := {}
  for file in templateFiles do
    let statements ← statementMap (← IO.FS.readFile file)
    for (name, statement) in statements.toArray do
      templateStatements := templateStatements.insert name statement
  validateRangeStatements sourceStatements templateStatements
  let some packedStatement := templateStatements["packed1_checked"]?
    | throw (IO.userError "Missing packed1_checked for negative replay")
  let some altered := mutateStatement (String.intercalate " " packedStatement.toList)
    | throw (IO.userError "Could not mutate packed1_checked for negative replay")
  let alteredStatements := templateStatements.insert "packed1_checked" (statementTokens altered)
  let accepted ← try
    validateRangeStatements sourceStatements alteredStatements
    pure true
  catch _ => pure false
  require (!accepted) "Negative range replay accepted an altered theorem statement"
  let radials := (Array.range 3).map (radialMask · 554)
  let names := #["certifiedRadialZero", "certifiedRadialOne", "certifiedRadialTwo"]
  let radialValues := (Array.range names.size).foldl (fun result index =>
    result.insert names[index]! (asHex radials[index]!)) ({} : Std.HashMap String String)
  restoreValues (templates / "A273568DataRadial.lean") output radialValues radialProof
  let mut packed := 0
  for parameter in [:8] do
    let rows := rowValues radials 917504 501 parameter
    let complete := unionMasks rows
    let mut fields : Std.HashMap String String := {}
    fields := fields.insert s!"rowMask{parameter}" (asHex complete)
    for start in [0:501:64] do
      let value := unionMasks (rows.extract start (start + 64))
      fields := fields.insert s!"mask{parameter}From{start}" (asHex value)
    restoreValues (templates / s!"A273568DataRows{parameter}.lean") output fields
      (rowProof parameter)
    packed := packed ||| complete
    if parameter % 2 == 1 then
      let value := ({} : Std.HashMap String String).insert s!"packed{parameter}" (asHex packed)
      restoreValues (templates / s!"A273568DataPacked{parameter}.lean") output value
        (packedProof parameter)
  return 13

private def directionPairs (count : Nat) : Array (Nat × Nat) := Id.run do
  let mut pairs := #[]
  for first in [:count] do
    for second in [first + 1:count] do
      pairs := pairs.push (first, second)
  return pairs.reverse

private def stripe (width : Nat) (pairs : Array (Nat × Nat)) (index : Nat) : Nat :=
  if index == 0 then allBits (width * pairs.size)
  else (Array.range pairs.size).foldl (fun mask position =>
    let (first, second) := pairs[position]!
    if index - 1 == first || index - 1 == second then
      mask ||| (allBits width <<< (width * position))
    else mask) 0

private def repeatStripe (width depth value : Nat) : Nat :=
  (List.range depth).foldl (fun mask level => mask ||| (mask <<< (width * 2 ^ level))) value

private def directionCount (upstream : System.FilePath) (prime : Nat) : IO Nat := do
  let source ← IO.FS.readFile (upstream / s!"A273568Field{prime}.lean")
  let bindings ← upstreamBindings source
  let some table := bindings[s!"dirs{prime}"]?
    | throw (IO.userError s!"Missing directions modulo {prime}")
  let entries := originalNumbers table
  require (entries.size % 3 == 0) s!"Invalid directions modulo {prime}"
  return entries.size / 3

private def tripleMaskFile (upstream templates output : System.FilePath) (prime : Nat) :
    IO Unit := do
  let first ← directionCount upstream 3
  let second ← directionCount upstream 5
  let third ← directionCount upstream prime
  let pairs := directionPairs third
  let width := pairs.size
  let masks₁ := (Array.range (first + 1)).map (stripe (width * 15) (directionPairs first))
  let masks₂ := (Array.range (second + 1)).map fun index =>
    repeatStripe (width * 15) 3 (stripe width (directionPairs second) index)
  let masks₃ := (Array.range (third + 1)).map fun index =>
    repeatStripe width 7 (stripe 1 pairs index)
  let values := (masks₁ ++ masks₂ ++ masks₃).toList.map fun n =>
    if n < 100000 then toString n else asHex n
  let fields := (Array.range values.length).foldl (fun result index =>
    let suffix := String.ofList
      (List.replicate (3 - (toString index).length) '0' ++ (toString index).toList)
    result.insert s!"masks{prime}Entry{suffix}" values[index]!)
    ({} : Std.HashMap String String)
  restoreValues (templates / s!"A273568TripleMasks{prime}.lean") output fields
    (fun name _ => pure
      (s!"theorem {name} : checkMasks dirs{prime} masks{prime} = true := by decide +kernel"))

private def treeFamily (name marker : String) : Bool :=
  name.startsWith ("A273568" ++ marker) &&
    (((name.drop ("A273568" ++ marker).length).toString.toList.headD ' ').isDigit)

private def emitPlain (file output : System.FilePath) (converted : ConvertedModule)
    (masks : Std.HashMap String String) : IO Nat := do
  let (body, maskCount) ← render converted masks
  writeReplay file output body
  return maskCount

private def plainParts (name : String) (files : Array IO.FS.DirEntry)
    (data : Std.HashMap String String) (templates output : System.FilePath)
    (knownHelpers : Std.HashMap String String) : IO Nat := do
  let keyed := files.filter fun entry => entry.fileName.startsWith (name ++ "Part")
  let index := templates / (name ++ ".lean")
  let parts := (keyed.map (·.path)).push index
  let (converted, masks) ← convert name parts data knownHelpers
  let totals ← converted.mapM fun item => emitPlain item.file output item masks
  require (totals.foldl (· + ·) 0 == certificateMaskCount masks)
    s!"Missing packed masks in {name}"
  if !keyed.isEmpty then
    let source ← IO.FS.readFile index
    let numbered := keyed.filter fun entry =>
      (((entry.path.fileStem.getD "").drop (name ++ "Part").length).toString.toNat?).isSome
    let expected := (Array.range numbered.size).map fun index =>
      s!"public import LeanPool.SunFourSquareCubic.{name}Part{index}"
    let imports := ((source.splitOn "\n").filter fun line => line.startsWith "public import "
      ).toArray
    require (imports == expected) s!"Changed partition index for {name}"
  return parts.size

private def filterFiles (files : Array IO.FS.DirEntry) (name segment : String) :
    Array IO.FS.DirEntry :=
  files.filter fun entry => entry.fileName.startsWith (name ++ segment)

private def faceModules (name : String) (files : Array IO.FS.DirEntry)
    (upstream : String) (templates output : System.FilePath)
    (knownHelpers : Std.HashMap String String) (isPanel : Bool) : IO Nat := do
  let faces := filterFiles files name "Face"
  let data ← upstreamBindings upstream
  let proofs := proofSources upstream
  if faces.isEmpty && isPanel then
    panelFile (templates / (name ++ ".lean")) output data proofs
    return 1
  require (faces.size ≥ 6) s!"Missing face templates for {name}"
  for file in faces do
    if isPanel then panelFile file.path output data proofs
    else tripleFile file.path output data proofs knownHelpers
  let path := templates / (name ++ ".lean")
  let template ← IO.FS.readFile path
  let imports := (Array.range 6).map fun index =>
    s!"public import LeanPool.SunFourSquareCubic.{name}Face{index}"
  for line in imports do
    require ((template.splitOn "\n").contains line) s!"Missing face import in {name}"
  writeReplay path output template
  return faces.size + 1

private def pruningName (moduleName : String) : Option String := do
  let tailName := (moduleName.drop "A273568Prune".length).toString
  let offset := (tailName.toList.takeWhile Char.isDigit).length
  let row := (tailName.drop offset).toString
  let ['r', _] := (row.take 2).toString.toList | none
  let [round, representative] := (row.drop 1).toString.splitOn "x" | none
  if round.toNat?.isSome && representative.toNat?.isSome then some row else none

private def upstreamCuts (source : String) (bindings : Std.HashMap String String) :
    IO (Array String) := do
  let direct := entriesInCutList source
  if !direct.isEmpty then return direct
  let mut cuts := #[]
  for chunk in (words source).filter (·.startsWith "part") do
    let some body := bindings[camel chunk]?
      | throw (IO.userError s!"Unknown upstream cut list {chunk}")
    cuts := cuts ++ entriesInCutList body
  return cuts

private def pruningModules (name row : String) (files : Array IO.FS.DirEntry)
    (source : String) (templates output : System.FilePath)
    (knownHelpers : Std.HashMap String String) : IO Nat := do
  let bindings ← upstreamBindings source
  let some original := bindings[row]? | throw (IO.userError s!"Missing original cuts for {name}")
  let cuts ← upstreamCuts original bindings
  let batches := filterFiles files name "Batch"
  let groups := filterFiles files name "Group"
  let target := templates / (name ++ ".lean")
  if batches.isEmpty then
    plainParts name #[] bindings templates output knownHelpers
  else
    let mut used : Std.HashMap Nat Unit := {}
    for batch in batches do
      let blocks := sections (← IO.FS.readFile batch.path)
      for block in blocks do
        if let .binding label _ := block then
          if let some (_, index) := indexedSuffix "Chunk" label then
            require (!used.contains index && !(chunkEntries cuts index).isEmpty)
              s!"Duplicate or out-of-range cut chunk {label}"
            used := used.insert index ()
      partitionedPruning batch.path output cuts bindings
    require (used.size == (cuts.size + 23) / 24) s!"Missing original cuts for {name}"
    for group in groups do
      partitionedPruning group.path output cuts bindings
    partitionedPruning target output cuts bindings
    let rendered := (batches ++ groups).map fun entry => output / entry.path.fileName.getD ""
    let rendered := rendered.push (output / (name ++ ".lean"))
    let mut renderedSections := #[]
    for path in rendered do
      renderedSections := renderedSections ++ sections (← IO.FS.readFile path)
    let definitions ← bindingDefinitions renderedSections
    let expected := cuts.foldl (fun result cut => result ++ originalNumbers cut) #[]
    validateOrderedJoin name definitions row expected
    return 1 + batches.size + groups.size

private def witnessProof (name contents : String) : IO String :=
  if name.endsWith "_ok" && ((name.splitOn "Chunk").length == 2) then kernelCheck contents
  else pure contents

private def witnessModules (upstream templates output : System.FilePath)
    (files : Array IO.FS.DirEntry) : IO Nat := do
  let bindings ← upstreamBindings (← IO.FS.readFile (upstream / "A273568Witnesses.lean"))
  let groups := filterFiles files "A273568Witness" "Group"
  let mut restored := 0
  for group in groups do
    let mut values : Std.HashMap String String := {}
    for block in sections (← IO.FS.readFile group.path) do
      if let .binding name _ := block then
        if let some (packName, index) := indexedSuffix "Chunk" name then
          let some original := bindings[packName]?
            | throw (IO.userError s!"Missing upstream witness records for {packName}")
          let records := (originalNumbers original).extract (index * 32) ((index + 1) * 32)
          require (!records.isEmpty) s!"Empty witness chunk {name}"
          restored := restored + records.size
          values := values.insert name (String.intercalate " " records.toList)
    restoreValues group.path output values witnessProof
  let mut expected := 0
  for (name, body) in bindings.toArray do
    if name.startsWith "pack" && (name.drop 4).toString.toNat?.isSome then
      expected := expected + (originalNumbers body).size
  require (restored == expected) "Missing upstream witness records"
  let main := templates / "A273568Witnesses.lean"
  writeReplay main output (← IO.FS.readFile main)
  let sourceDefinitions ← bindingDefinitions (sections (← IO.FS.readFile (upstream / "A273568Witnesses.lean")))
  let expectedRecords ← expandDefinition sourceDefinitions "records"
  let mut renderedSections := #[]
  for group in groups do
    renderedSections := renderedSections ++ sections (← IO.FS.readFile (output / group.path.fileName.getD ""))
  renderedSections := renderedSections ++ sections (← IO.FS.readFile (output / "A273568Witnesses.lean"))
  let renderedDefinitions ← bindingDefinitions renderedSections
  validateOrderedJoin "A273568Witnesses" renderedDefinitions "records" expectedRecords
  return groups.size + 1

private def isPlainReplay (name : String) : Bool :=
  ["PanelMoves", "TripleMoves", "PruneLayers", "Prune19Layers", "Prune23Layers", "Prune29Layers",
    "StripData", "Heads", "Moves"].any fun keyword => name.startsWith ("A273568" ++ keyword)

private def remainingFiles (upstream templates output : System.FilePath)
    (knownHelpers : Std.HashMap String String) : IO Nat := do
  let files ← templates.readDir
  let data ← (upstream / "src").readDir
  let mut count := 0
  for entry in data do
    if entry.path.extension != some "lean" then continue
    let some name := entry.path.fileStem | continue
    if treeFamily name "Panelg" || treeFamily name "Tripleq" then
      let source ← IO.FS.readFile entry.path
      count := count + (← faceModules name files source templates output knownHelpers (treeFamily name "Panelg"))
    else if let some row := pruningName name then
      let source ← IO.FS.readFile entry.path
      count := count + (← pruningModules name row files source templates output knownHelpers)
    else if isPlainReplay name then
      let bindings ← upstreamBindings (← IO.FS.readFile entry.path)
      count := count + (← plainParts name files bindings templates output knownHelpers)
  for prime in [17, 19, 23, 29] do
    tripleMaskFile (upstream / "src") templates output prime
  count := count + 4 + (← rangeFiles (upstream / "src") templates output)
  count := count + (← witnessModules (upstream / "src") templates output files)
  return count

/-- Recreate the certificate data modules and check them against the Lean Pool templates. -/
public def regenerate (upstream output : System.FilePath) : IO Unit := do
  let revision ← IO.Process.run {
    cmd := "git", cwd := some upstream, args := #["rev-parse", "HEAD"]
  }
  require (revision.trimAscii.toString == commit) s!"Use upstream revision {commit}"
  require (!(← output.pathExists)) "Choose a new certificate output directory"
  let templates : System.FilePath := "LeanPool/SunFourSquareCubic"
  let files ← (upstream / "src").readDir
  let modules := files.filter fun entry =>
    entry.path.extension == some "lean" && familyModules entry.fileName
  require (modules.size == 1601) s!"Expected 1601 generated upstream modules, found {modules.size}"
  let knownHelpers ← allGeneratedHelperLayouts templates
  IO.FS.createDir output
  let mut outputCount := 0
  let mut bindingCount := 0
  for entry in modules do
    let (written, bindings) ← regenerateModule entry.path templates output knownHelpers
    outputCount := outputCount + written
    bindingCount := bindingCount + bindings
  require (outputCount == 1650 && bindingCount == 67354) "Incomplete certificate regeneration"
  IO.println s!"Regenerated {outputCount} four-prime modules and six layer indexes"
  IO.println s!"Replayed {bindingCount} upstream data declarations with no source drift"
  let remaining ← remainingFiles upstream templates output knownHelpers
  require (remaining == 2127)
    s!"Incomplete regeneration outside the four-prime families: {remaining}"
  IO.println s!"Regenerated {remaining} additional certificate and partition modules"

end Sun273568.CertificateRegeneration
