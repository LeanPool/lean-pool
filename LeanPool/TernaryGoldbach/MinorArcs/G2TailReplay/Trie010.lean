/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie009
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58907 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31153808650) (Tr.node (17179869184, 30193708760) (Tr.node
    (17179869184, 29607014717) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29956652325) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549291798) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594459188) (Tr.node (17179869184, 29743883125) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30061690815) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29560591512) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39669335710)`. -/
def tailBranch58908 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39669335710) tailBranch55323 tailBranch58907

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58921 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31150879658) (Tr.node (17179869184, 30193132604) (Tr.node
    (17179869184, 29606973239) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29956276976) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549235930) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594452944) (Tr.node (17179869184, 29743372042) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30060773405) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29560495276) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39661549026)`. -/
def tailBranch58922 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39661549026) tailBranch55337 tailBranch58921

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58935 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31149198404) (Tr.node (17179869184, 30192707400) (Tr.node
    (17179869184, 29606944109) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29955963902) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549168680) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594446705) (Tr.node (17179869184, 29742861116) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30059712819) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29560415212) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39628064923)`. -/
def tailBranch58936 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39628064923) tailBranch55351 tailBranch58935

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58949 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31148418680) (Tr.node (17179869184, 30192132006) (Tr.node
    (17179869184, 29606914986) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29955707418) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549112832) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594436291) (Tr.node (17179869184, 29742407276) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30058796168) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29560319025) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39620272119)`. -/
def tailBranch58950 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39620272119) tailBranch55365 tailBranch58949

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58963 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31147640070) (Tr.node (17179869184, 30191556947) (Tr.node
    (17179869184, 29606885871) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29955451027) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549056996) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594425886) (Tr.node (17179869184, 29741953575) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30057879927) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29560222861) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39612520656)`. -/
def tailBranch58964 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39612520656) tailBranch55379 tailBranch58963

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58977 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31145969047) (Tr.node (17179869184, 30190982220) (Tr.node
    (17179869184, 29606856764) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29955138337) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549001172) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594419709) (Tr.node (17179869184, 29741443155) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30057096897) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29560142845) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39604810097)`. -/
def tailBranch58978 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39604810097) tailBranch55393 tailBranch58977

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58991 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31144300402) (Tr.node (17179869184, 30190557760) (Tr.node
    (17179869184, 29606837808) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29954825762) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548933986) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594409351) (Tr.node (17179869184, 29740989716) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30056436515) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29560077489) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39572561351)`. -/
def tailBranch58992 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39572561351) tailBranch55407 tailBranch58991

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59005 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31143523055) (Tr.node (17179869184, 30190260704) (Tr.node
    (17179869184, 29606818857) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29954451396) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548878182) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594399001) (Tr.node (17179869184, 29740479627) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30055888244) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29560025305) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39499450992)`. -/
def tailBranch59006 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39499450992) tailBranch55421 tailBranch59005

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59019 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31142746812) (Tr.node (17179869184, 30189963820) (Tr.node
    (17179869184, 29606799911) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29954077167) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548822390) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594388660) (Tr.node (17179869184, 29739969694) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30055340218) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29559973132) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39426720428)`. -/
def tailBranch59020 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39426720428) tailBranch55435 tailBranch59019

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59033 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31141088249) (Tr.node (17179869184, 30189540256) (Tr.node
    (17179869184, 29606788936) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29953635680) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548776917) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594382574) (Tr.node (17179869184, 29739399853) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30054792436) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29559907829) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39297944429)`. -/
def tailBranch59034 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39297944429) tailBranch55449 tailBranch59033

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59047 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31140313188) (Tr.node (17179869184, 30188967748) (Tr.node
    (17179869184, 29606783767) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29953194354) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548731453) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594372280) (Tr.node (17179869184, 29738890215) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30054346082) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29559827928) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39225713605)`. -/
def tailBranch59048 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39225713605) tailBranch55463 tailBranch59047

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59061 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31140088464) (Tr.node (17179869184, 30188544593) (Tr.node
    (17179869184, 29606772800) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29952680323) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548675701) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594293519) (Tr.node (17179869184, 29738380732) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30053990704) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29559762651) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39098580488)`. -/
def tailBranch59062 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39098580488) tailBranch55477 tailBranch59061

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59075 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31139864057) (Tr.node (17179869184, 30188121683) (Tr.node
    (17179869184, 29606761835) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29952166479) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548619960) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594214823) (Tr.node (17179869184, 29737871406) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30053635483) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29559697390) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38972094362)`. -/
def tailBranch59076 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38972094362) tailBranch55491 tailBranch59075

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59089 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31139094279) (Tr.node (17179869184, 30187550351) (Tr.node
    (17179869184, 29606756668) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29951725582) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548564230) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594204495) (Tr.node (17179869184, 29737302319) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30053189811) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29559632144) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38776825810)`. -/
def tailBranch59090 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38776825810) tailBranch55505 tailBranch59089

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59103 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31137456171) (Tr.node (17179869184, 30186979347) (Tr.node
    (17179869184, 29606745712) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29951212138) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548508513) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594198569) (Tr.node (17179869184, 29736670197) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30052643532) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29559552328) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38582540984)`. -/
def tailBranch59104 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38582540984) tailBranch55519 tailBranch59103

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59117 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31135820364) (Tr.node (17179869184, 30186557010) (Tr.node
    (17179869184, 29606726820) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29950771535) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548463088) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594133397) (Tr.node (17179869184, 29736101439) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30052198213) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29559487109) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38306383649)`. -/
def tailBranch59118 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38306383649) tailBranch55533 tailBranch59117

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59131 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31134186854) (Tr.node (17179869184, 30186134916) (Tr.node
    (17179869184, 29606707933) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29950331092) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548417672) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594068277) (Tr.node (17179869184, 29735532855) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30051753093) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29559421905) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38031603663)`. -/
def tailBranch59132 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38031603663) tailBranch55547 tailBranch59131

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59145 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31133418427) (Tr.node (17179869184, 30185713065) (Tr.node
    (17179869184, 29606696981) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29949957825) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548381492) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594003211) (Tr.node (17179869184, 29734901353) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30051207637) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29559342153) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37839467127)`. -/
def tailBranch59146 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37839467127) tailBranch55561 tailBranch59145

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59159 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31133191629) (Tr.node (17179869184, 30185143650) (Tr.node
    (17179869184, 29606678106) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29949646138) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548336098) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593997237) (Tr.node (17179869184, 29734203672) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30050662423) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29559246395) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37714633271)`. -/
def tailBranch59160 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37714633271) tailBranch55575 tailBranch59159

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59173 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31132426328) (Tr.node (17179869184, 30184722205) (Tr.node
    (17179869184, 29606667159) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29949334564) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548280449) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593987194) (Tr.node (17179869184, 29733506204) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30050217811) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29559166676) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37642198939)`. -/
def tailBranch59174 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37642198939) tailBranch55589 tailBranch59173

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59187 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131662095) (Tr.node (17179869184, 30184301002) (Tr.node
    (17179869184, 29606656214) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29949023102) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548224812) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593977158) (Tr.node (17179869184, 29732808948) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30049773396) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29559086976) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37570118810)`. -/
def tailBranch59188 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37570118810) tailBranch55603 tailBranch59187

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59201 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131435188) (Tr.node (17179869184, 30183732751) (Tr.node
    (17179869184, 29606645272) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29948650445) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548179442) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593971244) (Tr.node (17179869184, 29732042347) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30049229002) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29558991293) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37535624757)`. -/
def tailBranch59202 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37535624757) tailBranch55617 tailBranch59201

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59215 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131428852) (Tr.node (17179869184, 30182995681) (Tr.node
    (17179869184, 29606626425) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29948211158) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548143289) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593961253) (Tr.node (17179869184, 29731345497) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30048684848) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29558895632) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37524855622)`. -/
def tailBranch59216 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37524855622) tailBranch55631 tailBranch59215

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59229 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131203099) (Tr.node (17179869184, 30182068099) (Tr.node
    (17179869184, 29606615487) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29947699819) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548107143) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593955371) (Tr.node (17179869184, 29730579385) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30048240941) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29558815980) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37514138387)`. -/
def tailBranch59230 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37514138387) tailBranch55645 tailBranch59229

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59243 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130977659) (Tr.node (17179869184, 30181141049) (Tr.node
    (17179869184, 29606604552) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29947188664) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548071005) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593949493) (Tr.node (17179869184, 29729813506) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30047797230) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29558736347) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37503472554)`. -/
def tailBranch59244 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37503472554) tailBranch55659 tailBranch59243

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59257 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130971174) (Tr.node (17179869184, 30180405040) (Tr.node
    (17179869184, 29606585724) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29946600102) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548043029) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593943620) (Tr.node (17179869184, 29728975175) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30047253893) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29558671244) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37502930838)`. -/
def tailBranch59258 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37502930838) tailBranch55673 tailBranch59257

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59271 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130964698) (Tr.node (17179869184, 30179669453) (Tr.node
    (17179869184, 29606556877) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29945928740) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548006907) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593933748) (Tr.node (17179869184, 29728209741) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30046600950) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29558619203) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37499798650)`. -/
def tailBranch59272 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37499798650) tailBranch55687 tailBranch59271

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59285 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130867420) (Tr.node (17179869184, 30178744224) (Tr.node
    (17179869184, 29606538057) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29945340574) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547961606) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593927906) (Tr.node (17179869184, 29727444541) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30045948297) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29558578759) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37499279262)`. -/
def tailBranch59286 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37499279262) tailBranch55701 tailBranch59285

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59299 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130770276) (Tr.node (17179869184, 30177819525) (Tr.node
    (17179869184, 29606519242) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29944752620) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547916313) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593922069) (Tr.node (17179869184, 29726679574) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30045295932) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29558538325) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37498762318)`. -/
def tailBranch59300 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37498762318) tailBranch55715 tailBranch59299

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59313 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130673266) (Tr.node (17179869184, 30176683962) (Tr.node
    (17179869184, 29606490424) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29944242252) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547860811) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593858719) (Tr.node (17179869184, 29725914839) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30044753417) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29558508018) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37495755268)`. -/
def tailBranch59314 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37495755268) tailBranch55729 tailBranch59313

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59327 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130576390) (Tr.node (17179869184, 30175549048) (Tr.node
    (17179869184, 29606461614) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29943654750) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547794068) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593852870) (Tr.node (17179869184, 29725219520) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30044101680) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29558467604) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37478414075)`. -/
def tailBranch59328 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37478414075) tailBranch55743 tailBranch59327

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59341 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130570299) (Tr.node (17179869184, 30174625704) (Tr.node
    (17179869184, 29606442809) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29943067461) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547738587) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593789692) (Tr.node (17179869184, 29724455272) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30043330820) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29558427200) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37435224331)`. -/
def tailBranch59342 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37435224331) tailBranch55757 tailBranch59341

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59355 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130564217) (Tr.node (17179869184, 30173702887) (Tr.node
    (17179869184, 29606424009) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29942480383) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547683117) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593726566) (Tr.node (17179869184, 29723691257) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30042560300) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29558386805) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37392234079)`. -/
def tailBranch59356 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37392234079) tailBranch55771 tailBranch59355

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59369 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130558143) (Tr.node (17179869184, 30172570167) (Tr.node
    (17179869184, 29606395227) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29941810928) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547627659) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593720688) (Tr.node (17179869184, 29722996531) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30041909325) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29558356520) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37312568161)`. -/
def tailBranch59370 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37312568161) tailBranch55785 tailBranch59369

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59383 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130342318) (Tr.node (17179869184, 30171648288) (Tr.node
    (17179869184, 29606376434) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29941053755) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547582411) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593714815) (Tr.node (17179869184, 29722233001) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30041367731) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29558316146) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37185493764)`. -/
def tailBranch59384 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37185493764) tailBranch55799 tailBranch59383

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59397 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130336178) (Tr.node (17179869184, 30170726934) (Tr.node
    (17179869184, 29606347671) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29940384751) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547526978) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593705318) (Tr.node (17179869184, 29721397465) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30040925381) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29558285873) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37000576351)`. -/
def tailBranch59398 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37000576351) tailBranch55813 tailBranch59397

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59411 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130330046) (Tr.node (17179869184, 30169806104) (Tr.node
    (17179869184, 29606318915) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29939715988) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547471556) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593695829) (Tr.node (17179869184, 29720562182) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30040483227) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29558255606) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36816497568)`. -/
def tailBranch59412 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36816497568) tailBranch55827 tailBranch59411

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59425 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130116079) (Tr.node (17179869184, 30169073802) (Tr.node
    (17179869184, 29606300133) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29939047465) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547404927) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593690012) (Tr.node (17179869184, 29719651741) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30040130131) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29558233981) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36565069206)`. -/
def tailBranch59426 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36565069206) tailBranch55841 tailBranch59425

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59439 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130109882) (Tr.node (17179869184, 30168154133) (Tr.node
    (17179869184, 29606271395) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29938291479) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547349526) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593627679) (Tr.node (17179869184, 29718741577) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30039856023) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29558203730) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36382363349)`. -/
def tailBranch59440 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36382363349) tailBranch55855 tailBranch59439

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59453 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130103693) (Tr.node (17179869184, 30167026027) (Tr.node
    (17179869184, 29606242665) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29937535764) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547304315) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593621851) (Tr.node (17179869184, 29717753113) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30039503274) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29558182113) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36256965421)`. -/
def tailBranch59454 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36256965421) tailBranch55869 tailBranch59453

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59467 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130097512) (Tr.node (17179869184, 30165898562) (Tr.node
    (17179869184, 29606213942) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29936780320) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547259113) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593616027) (Tr.node (17179869184, 29716764950) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30039150681) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29558160500) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36132126061)`. -/
def tailBranch59468 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36132126061) tailBranch55883 tailBranch59467

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59481 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130005929) (Tr.node (17179869184, 30164980234) (Tr.node
    (17179869184, 29606195172) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29936112666) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547213920) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593553982) (Tr.node (17179869184, 29715855567) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30038876870) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29558146068) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36007840313)`. -/
def tailBranch59482 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36007840313) tailBranch55897 tailBranch59481

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59495 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129914470) (Tr.node (17179869184, 30164249407) (Tr.node
    (17179869184, 29606184242) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29935357797) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547158572) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593491986) (Tr.node (17179869184, 29715021647) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30038671836) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29558137368) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35829168689)`. -/
def tailBranch59496 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35829168689) tailBranch55911 tailBranch59495

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59509 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129908475) (Tr.node (17179869184, 30163684518) (Tr.node
    (17179869184, 29606179043) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29934690591) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547092044) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593430040) (Tr.node (17179869184, 29714259880) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30038466893) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29558122943) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35705756599)`. -/
def tailBranch59510 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35705756599) tailBranch55925 tailBranch59509

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59523 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129902488) (Tr.node (17179869184, 30163119949) (Tr.node
    (17179869184, 29606173845) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29934023625) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547025530) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593368144) (Tr.node (17179869184, 29713498344) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30038262040) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29558108522) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35582884607)`. -/
def tailBranch59524 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35582884607) tailBranch55939 tailBranch59523

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59537 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129695072) (Tr.node (17179869184, 30162699669) (Tr.node
    (17179869184, 29606162927) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29933269632) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546946819) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593362259) (Tr.node (17179869184, 29712805614) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30038057277) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29558094104) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35504360313)`. -/
def tailBranch59538 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35504360313) tailBranch55953 tailBranch59537

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59551 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129002071) (Tr.node (17179869184, 30162402297) (Tr.node
    (17179869184, 29606157731) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29932515910) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546880331) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593353216) (Tr.node (17179869184, 29712178394) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30037911166) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29558085409) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35460041032)`. -/
def tailBranch59552 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35460041032) tailBranch55967 tailBranch59551

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59565 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31127541622) (Tr.node (17179869184, 30161982568) (Tr.node
    (17179869184, 29606146821) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29931669961) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546801655) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593282128) (Tr.node (17179869184, 29711551365) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30037706610) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29558071000) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35440040791)`. -/
def tailBranch59566 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35440040791) tailBranch55981 tailBranch59565

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59579 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31126083136) (Tr.node (17179869184, 30161563077) (Tr.node
    (17179869184, 29606135914) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29930824316) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546722995) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593211097) (Tr.node (17179869184, 29710924525) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30037502144) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29558056593) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35420126572)`. -/
def tailBranch59580 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35420126572) tailBranch55995 tailBranch59579

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59593 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31125391244) (Tr.node (17179869184, 30161266082) (Tr.node
    (17179869184, 29606130719) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29929978973) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546631136) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593019629) (Tr.node (17179869184, 29710232694) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30037356179) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29558042190) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35414789905)`. -/
def tailBranch59594 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35414789905) tailBranch56009 tailBranch59593

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59607 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31125182461) (Tr.node (17179869184, 30161070384) (Tr.node
    (17179869184, 29606119819) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29929036295) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546539295) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30592948638) (Tr.node (17179869184, 29709472709) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30037258840) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29558020648) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35409475997)`. -/
def tailBranch59608 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35409475997) tailBranch56023 tailBranch59607

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59621 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124973956) (Tr.node (17179869184, 30160773788) (Tr.node
    (17179869184, 29606101128) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29927991057) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546433243) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30592939502) (Tr.node (17179869184, 29708781276) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30037113025) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29558006250) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35389976171)`. -/
def tailBranch59622 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35389976171) tailBranch56037 tailBranch59621

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59635 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124765731) (Tr.node (17179869184, 30160477359) (Tr.node
    (17179869184, 29606082443) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29926946192) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546327212) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30592930373) (Tr.node (17179869184, 29708090053) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30036967274) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29557991855) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35370558798)`. -/
def tailBranch59636 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35370558798) tailBranch56051 tailBranch59635

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59649 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124758684) (Tr.node (17179869184, 30160181097) (Tr.node
    (17179869184, 29606053889) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29925793627) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546205961) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30592859695) (Tr.node (17179869184, 29707330799) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30036763394) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29557983166) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35328489401)`. -/
def tailBranch59650 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35328489401) tailBranch56065 tailBranch59649

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59663 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124751646) (Tr.node (17179869184, 30159985687) (Tr.node
    (17179869184, 29606025344) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29924749471) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546068475) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30592669693) (Tr.node (17179869184, 29706639973) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30036559603) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29557968780) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35309157917)`. -/
def tailBranch59664 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35309157917) tailBranch56079 tailBranch59663

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59677 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124545152) (Tr.node (17179869184, 30159790387) (Tr.node
    (17179869184, 29605984859) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29923705688) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29545913743) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30592302869) (Tr.node (17179869184, 29706014305) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30036413996) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29557954397) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35303752979)`. -/
def tailBranch59678 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35303752979) tailBranch56093 tailBranch59677

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59691 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124338933) (Tr.node (17179869184, 30159595197) (Tr.node
    (17179869184, 29605944385) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29922662278) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29545759043) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30591936334) (Tr.node (17179869184, 29705388825) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30036268454) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29557940017) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298370515)`. -/
def tailBranch59692 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298370515) tailBranch56107 tailBranch59691

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59705 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124331758) (Tr.node (17179869184, 30159299789) (Tr.node
    (17179869184, 29605903922) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29921511478) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29545586093) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30591746549) (Tr.node (17179869184, 29704825204) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30036171260) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29557918522) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298293179)`. -/
def tailBranch59706 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298293179) tailBranch56121 tailBranch59705

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59719 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124126528) (Tr.node (17179869184, 30158883621) (Tr.node
    (17179869184, 29605875398) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29920248110) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29545413179) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30591675722) (Tr.node (17179869184, 29704200121) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30036112659) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29557897032) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298216161)`. -/
def tailBranch59720 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298216161) tailBranch56135 tailBranch59719

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59733 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124119289) (Tr.node (17179869184, 30158588483) (Tr.node
    (17179869184, 29605856725) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29918867011) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29545240300) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30591486353) (Tr.node (17179869184, 29703510437) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30036015569) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29557867009) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298139460)`. -/
def tailBranch59734 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298139460) tailBranch56149 tailBranch59733

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59747 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124112060) (Tr.node (17179869184, 30158293511) (Tr.node
    (17179869184, 29605838058) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29917486403) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29545067457) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30591297133) (Tr.node (17179869184, 29702820961) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035918522) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29557836994) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298063073)`. -/
def tailBranch59748 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298063073) tailBranch56163 tailBranch59747

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59761 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123908520) (Tr.node (17179869184, 30158098617) (Tr.node
    (17179869184, 29605827156) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29916224305) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29544875379) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30591108062) (Tr.node (17179869184, 29702063790) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035859967) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29557815515) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35297986997)`. -/
def tailBranch59762 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35297986997) tailBranch56177 tailBranch59761

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59775 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123901227) (Tr.node (17179869184, 30157903832) (Tr.node
    (17179869184, 29605808501) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29914844725) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29544702603) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30591037246) (Tr.node (17179869184, 29701235799) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035830212) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29557785515) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35295096646)`. -/
def tailBranch59776 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35295096646) tailBranch56191 tailBranch59775

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59789 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123698656) (Tr.node (17179869184, 30157609479) (Tr.node
    (17179869184, 29605797603) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29913583484) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29544510609) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30590848587) (Tr.node (17179869184, 29700479064) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035800470) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29557764044) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35295025506)`. -/
def tailBranch59790 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35295025506) tailBranch56205 tailBranch59789

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59803 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123496351) (Tr.node (17179869184, 30157315292) (Tr.node
    (17179869184, 29605786708) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29912322692) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29544318653) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30590660077) (Tr.node (17179869184, 29699722556) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035770741) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29557742578) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35294954652)`. -/
def tailBranch59804 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35294954652) tailBranch56219 tailBranch59803

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59817 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31122835720) (Tr.node (17179869184, 30157120734) (Tr.node
    (17179869184, 29605768071) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29911062350) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29544106483) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30590297733) (Tr.node (17179869184, 29698966276) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035760114) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29557712603) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35290090666)`. -/
def tailBranch59818 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35290090666) tailBranch56233 tailBranch59817

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59831 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31121455452) (Tr.node (17179869184, 30156826937) (Tr.node
    (17179869184, 29605749440) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29909684861) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29543914602) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30589935674) (Tr.node (17179869184, 29698277925) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035758970) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29557672707) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285246096)`. -/
def tailBranch59832 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285246096) tailBranch56247 tailBranch59831

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59845 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31120795780) (Tr.node (17179869184, 30156413668) (Tr.node
    (17179869184, 29605721014) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29908425374) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29543702523) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30589573898) (Tr.node (17179869184, 29697654270) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035757827) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29557632821) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285167704)`. -/
def tailBranch59846 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285167704) tailBranch56261 tailBranch59845

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59859 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31120136971) (Tr.node (17179869184, 30156000630) (Tr.node
    (17179869184, 29605692595) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29907166335) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29543490488) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30589212406) (Tr.node (17179869184, 29697030802) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035756685) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29557592943) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285089622)`. -/
def tailBranch59860 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285089622) tailBranch56275 tailBranch59859

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59873 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31119479023) (Tr.node (17179869184, 30155448115) (Tr.node
    (17179869184, 29605673973) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29906019857) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29543298718) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30589024178) (Tr.node (17179869184, 29696407521) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035755437) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29557541744) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35280368197)`. -/
def tailBranch59874 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35280368197) tailBranch56289 tailBranch59873

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59887 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31119275751) (Tr.node (17179869184, 30154736060) (Tr.node
    (17179869184, 29605645572) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29904980595) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29543086774) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30588836097) (Tr.node (17179869184, 29695720058) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035754298) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29557490558) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35263953968)`. -/
def tailBranch59888 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35263953968) tailBranch56303 tailBranch59887

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35259237548)`. -/
def tailBranch59901 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35259237548) (Tr.node (17179869184, 31119267377) (Tr.node (17179869184,
    30154024402) (Tr.node (17179869184, 29605626958) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29904043217) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29542853656) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30588764942) (Tr.node (17179869184,
    29694965308) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035753159) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557450703) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59902 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch59901 tailBranch56317

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35254539516)`. -/
def tailBranch59915 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35254539516) (Tr.node (17179869184, 31119259013) (Tr.node (17179869184,
    30153313142) (Tr.node (17179869184, 29605608349) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29903106172) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29542620586) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30588693842) (Tr.node (17179869184,
    29694210785) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035752020) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557410857) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59916 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch59915 tailBranch56331

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35254441362)`. -/
def tailBranch59929 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35254441362) (Tr.node (17179869184, 31119057372) (Tr.node (17179869184,
    30152761609) (Tr.node (17179869184, 29605597460) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29902169460) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29542408764) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30588683808) (Tr.node (17179869184,
    29693523901) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035741479) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557380918) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59930 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch59929 tailBranch56345

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35252110978)`. -/
def tailBranch59943 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35252110978) (Tr.node (17179869184, 31119048945) (Tr.node (17179869184,
    30152349376) (Tr.node (17179869184, 29605578863) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29901329174) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29542217167) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30588612888) (Tr.node (17179869184,
    29692837224) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035712054) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557341093) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59944 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch59943 tailBranch56359

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35252017954)`. -/
def tailBranch59957 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35252017954) (Tr.node (17179869184, 31118978974) (Tr.node (17179869184,
    30152056080) (Tr.node (17179869184, 29605560271) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29900393162) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29542005436) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30588602844) (Tr.node (17179869184,
    29692214934) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035654288) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557289979) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59958 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch59957 tailBranch56373

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35251925288)`. -/
def tailBranch59971 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35251925288) (Tr.node (17179869184, 31118909093) (Tr.node (17179869184,
    30151762947) (Tr.node (17179869184, 29605541683) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29899457480) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29541793749) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30588592807) (Tr.node (17179869184,
    29691592831) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035596548) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557238876) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59972 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch59971 tailBranch56387

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35251832976)`. -/
def tailBranch59985 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35251832976) (Tr.node (17179869184, 31118900866) (Tr.node (17179869184,
    30151568355) (Tr.node (17179869184, 29605530801) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29898421055) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29541582105) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30588522190) (Tr.node (17179869184,
    29691031874) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035567140) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557175090) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch59986 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch59985 tailBranch56401

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247420600)`. -/
def tailBranch59999 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247420600) (Tr.node (17179869184, 31118892650) (Tr.node (17179869184,
    30151275608) (Tr.node (17179869184, 29605512225) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29897278812) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29541390653) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30588336395) (Tr.node (17179869184,
    29690410163) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035556585) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557124008) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60000 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch59999 tailBranch56415

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247324813)`. -/
def tailBranch60013 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247324813) (Tr.node (17179869184, 31118884445) (Tr.node (17179869184,
    30151081183) (Tr.node (17179869184, 29605483918) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29896243084) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29541218373) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30588150745) (Tr.node (17179869184,
    29689849525) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035555426) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557084217) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60014 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60013 tailBranch56429

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247229388)`. -/
def tailBranch60027 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247229388) (Tr.node (17179869184, 31118876251) (Tr.node (17179869184,
    30150886866) (Tr.node (17179869184, 29605455619) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29895207723) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29541046128) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30587965238) (Tr.node (17179869184,
    29689289055) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035554267) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557044434) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60028 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60027 tailBranch56443

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60029 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58236 tailBranch60028

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35242922819)`. -/
def tailBranch60041 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35242922819) (Tr.node (17179869184, 31118680348) (Tr.node (17179869184,
    30150594727) (Tr.node (17179869184, 29605437053) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29894172728) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29540854802) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30587894636) (Tr.node (17179869184,
    29688667941) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035553109) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557004661) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60042 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60041 tailBranch56457

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60043 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58250 tailBranch60042

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35242823985)`. -/
def tailBranch60055 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35242823985) (Tr.node (17179869184, 31118672092) (Tr.node (17179869184,
    30150185034) (Tr.node (17179869184, 29605418492) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29893138100) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29540643401) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30587709527) (Tr.node (17179869184,
    29687983105) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035551918) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556953634) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60056 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60055 tailBranch56471

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60057 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58264 tailBranch60056

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35238576729)`. -/
def tailBranch60069 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35238576729) (Tr.node (17179869184, 31118604500) (Tr.node (17179869184,
    30149893160) (Tr.node (17179869184, 29605390220) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29892204491) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29540432043) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30587638966) (Tr.node (17179869184,
    29687298475) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035550763) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556889960) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60070 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60069 tailBranch56485

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60071 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58278 tailBranch60070

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234345292)`. -/
def tailBranch60083 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234345292) (Tr.node (17179869184, 31118536994) (Tr.node (17179869184,
    30149601447) (Tr.node (17179869184, 29605361956) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29891271214) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29540220729) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30587568460) (Tr.node (17179869184,
    29686614049) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035549608) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556826301) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60084 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60083 tailBranch56499

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60085 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58292 tailBranch60084

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234239300)`. -/
def tailBranch60097 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234239300) (Tr.node (17179869184, 31118165998) (Tr.node (17179869184,
    30149309896) (Tr.node (17179869184, 29605321957) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29890237755) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29540029548) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30587383999) (Tr.node (17179869184,
    29685862914) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035539128) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556762656) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60098 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60097 tailBranch56513

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60099 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58306 tailBranch60098

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234133699)`. -/
def tailBranch60111 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234133699) (Tr.node (17179869184, 31118098433) (Tr.node (17179869184,
    30149115932) (Tr.node (17179869184, 29605268199) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29889099085) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29539838406) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30587032118) (Tr.node (17179869184,
    29685178879) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035537972) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556684985) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60112 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60111 tailBranch56527

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60113 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58320 tailBranch60112

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35232217635)`. -/
def tailBranch60125 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35232217635) (Tr.node (17179869184, 31118030954) (Tr.node (17179869184,
    30148999664) (Tr.node (17179869184, 29605198662) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29888066320) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29539666374) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586847832) (Tr.node (17179869184,
    29684558767) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035527506) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556621366) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60126 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60125 tailBranch56541

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60127 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58334 tailBranch60126

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35230308601)`. -/
def tailBranch60139 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35230308601) (Tr.node (17179869184, 31117963561) (Tr.node (17179869184,
    30148883460) (Tr.node (17179869184, 29605129142) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29887033919) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29539494377) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586663690) (Tr.node (17179869184,
    29683938840) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035517045) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556557762) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60140 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60139 tailBranch56555

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60141 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58348 tailBranch60140

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35220889824)`. -/
def tailBranch60153 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35220889824) (Tr.node (17179869184, 31117596070) (Tr.node (17179869184,
    30148767320) (Tr.node (17179869184, 29605041834) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29885896532) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29539303360) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586593120) (Tr.node (17179869184,
    29683379631) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035487982) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556506798) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60154 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60153 tailBranch56569

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60155 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58362 tailBranch60154

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35218977712)`. -/
def tailBranch60167 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35218977712) (Tr.node (17179869184, 31117528619) (Tr.node (17179869184,
    30148573930) (Tr.node (17179869184, 29604934723) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29884649153) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29539092335) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586582628) (Tr.node (17179869184,
    29682877976) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035458931) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556467070) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60168 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60167 tailBranch56583

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60169 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58376 tailBranch60168

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35217072541)`. -/
def tailBranch60181 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35217072541) (Tr.node (17179869184, 31117521239) (Tr.node (17179869184,
    30148283817) (Tr.node (17179869184, 29604847455) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29883402215) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29538860313) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586512233) (Tr.node (17179869184,
    29682430720) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035402028) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556416132) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60182 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60181 tailBranch56597

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60183 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58390 tailBranch60182

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35215174261)`. -/
def tailBranch60195 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35215174261) (Tr.node (17179869184, 31117513869) (Tr.node (17179869184,
    30147993864) (Tr.node (17179869184, 29604760210) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29882155716) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29538628340) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586441893) (Tr.node (17179869184,
    29681983598) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035345151) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556365206) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60196 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60195 tailBranch56611

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60197 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58404 tailBranch60196

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35206001234)`. -/
def tailBranch60209 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35206001234) (Tr.node (17179869184, 31117447127) (Tr.node (17179869184,
    30147704071) (Tr.node (17179869184, 29604672987) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29880794398) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29538374392) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586431373) (Tr.node (17179869184,
    29681482426) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035288297) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556301690) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60210 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60209 tailBranch56625

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60211 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58418 tailBranch60210

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35204100250)`. -/
def tailBranch60223 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35204100250) (Tr.node (17179869184, 31117439850) (Tr.node (17179869184,
    30147510963) (Tr.node (17179869184, 29604603549) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29879548738) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29538142509) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586361207) (Tr.node (17179869184,
    29680981403) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035194422) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556238188) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60224 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60223 tailBranch56639

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60225 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58432 tailBranch60224

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35202206068)`. -/
def tailBranch60237 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35202206068) (Tr.node (17179869184, 31117373501) (Tr.node (17179869184,
    30147317962) (Tr.node (17179869184, 29604516376) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29878413526) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29537910673) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586350678) (Tr.node (17179869184,
    29680423318) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035054333) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556174701) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60238 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60237 tailBranch56653

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60239 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58446 tailBranch60238

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35200318638)`. -/
def tailBranch60251 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35200318638) (Tr.node (17179869184, 31117307235) (Tr.node (17179869184,
    30147125066) (Tr.node (17179869184, 29604429226) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29877278714) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29537678884) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586340158) (Tr.node (17179869184,
    29679865399) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30034914304) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556111228) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60252 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60251 tailBranch56667

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60253 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58460 tailBranch60252

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35191380678)`. -/
def tailBranch60265 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35191380678) (Tr.node (17179869184, 31116948674) (Tr.node (17179869184,
    30147009067) (Tr.node (17179869184, 29604359834) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29876249078) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29537468132) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586329645) (Tr.node (17179869184,
    29679247413) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30034718944) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556060349) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60266 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60265 tailBranch56681

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60267 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58474 tailBranch60266

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35170275862)`. -/
def tailBranch60279 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35170275862) (Tr.node (17179869184, 31116066353) (Tr.node (17179869184,
    30146893132) (Tr.node (17179869184, 29604306170) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29875219804) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29537236442) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586259890) (Tr.node (17179869184,
    29678566329) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30034579014) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555996908) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60280 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60279 tailBranch56695

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60281 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58488 tailBranch60280

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35131996631)`. -/
def tailBranch60293 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35131996631) (Tr.node (17179869184, 31115708181) (Tr.node (17179869184,
    30146834534) (Tr.node (17179869184, 29604266211) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29874086265) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29536982834) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586249368) (Tr.node (17179869184,
    29677948693) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30034439143) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555946050) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60294 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60293 tailBranch56709

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60295 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58502 tailBranch60294

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35093851950)`. -/
def tailBranch60307 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35093851950) (Tr.node (17179869184, 31115350458) (Tr.node (17179869184,
    30146775969) (Tr.node (17179869184, 29604226262) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29872953124) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29536729278) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586238854) (Tr.node (17179869184,
    29677331241) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30034299333) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555895203) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60308 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60307 tailBranch56723

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60309 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58516 tailBranch60308

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35033795181)`. -/
def tailBranch60321 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35033795181) (Tr.node (17179869184, 31115283506) (Tr.node (17179869184,
    30146755299) (Tr.node (17179869184, 29604197989) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29871924864) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29536497722) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586235425) (Tr.node (17179869184,
    29676713973) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30034205615) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555855539) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60322 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60321 tailBranch56737

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60323 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58530 tailBranch60322

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34947079704)`. -/
def tailBranch60335 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34947079704) (Tr.node (17179869184, 31114927186) (Tr.node (17179869184,
    30146753215) (Tr.node (17179869184, 29604169723) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29870996324) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29536244273) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586187279) (Tr.node (17179869184,
    29676156946) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30034148773) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555804718) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60336 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60335 tailBranch56751

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60337 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58544 tailBranch60336

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34887356024)`. -/
def tailBranch60349 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34887356024) (Tr.node (17179869184, 31114054355) (Tr.node (17179869184,
    30146732584) (Tr.node (17179869184, 29604141465) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29869968822) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29536012807) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586042853) (Tr.node (17179869184,
    29675657035) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30034055152) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555753908) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60350 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60349 tailBranch56765

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60351 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58558 tailBranch60350

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34827839359)`. -/
def tailBranch60363 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34827839359) (Tr.node (17179869184, 31113182615) (Tr.node (17179869184,
    30146711963) (Tr.node (17179869184, 29604113213) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29868941680) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29535781389) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585898538) (Tr.node (17179869184,
    29675157272) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033961572) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555703110) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60364 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60363 tailBranch56779

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60365 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58572 tailBranch60364

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34768528279)`. -/
def tailBranch60377 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34768528279) (Tr.node (17179869184, 31112311962) (Tr.node (17179869184,
    30146691354) (Tr.node (17179869184, 29604094606) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29867810715) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29535528105) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585850394) (Tr.node (17179869184,
    29674711473) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033904775) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555663476) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60378 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60377 tailBranch56793

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60379 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58586 tailBranch60378

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34683304980)`. -/
def tailBranch60391 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34683304980) (Tr.node (17179869184, 31110703336) (Tr.node (17179869184,
    30146633137) (Tr.node (17179869184, 29604066372) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29866680147) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29535296776) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585802288) (Tr.node (17179869184,
    29674265806) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033875606) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555633616) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60392 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60391 tailBranch56807

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60393 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58600 tailBranch60392

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34624319530)`. -/
def tailBranch60405 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34624319530) (Tr.node (17179869184, 31108134659) (Tr.node (17179869184,
    30146574951) (Tr.node (17179869184, 29604038146) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29865440912) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29535086400) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585798773) (Tr.node (17179869184,
    29673870962) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033864932) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555612147) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60406 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60405 tailBranch56821

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60407 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58614 tailBranch60406

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34565535739)`. -/
def tailBranch60419 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34565535739) (Tr.node (17179869184, 31105569175) (Tr.node (17179869184,
    30146516797) (Tr.node (17179869184, 29604009926) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29864202112) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29534876066) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585795261) (Tr.node (17179869184,
    29673476236) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033854263) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555590683) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60420 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60419 tailBranch56835

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60421 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58628 tailBranch60420

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34481375321)`. -/
def tailBranch60433 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34481375321) (Tr.node (17179869184, 31103964435) (Tr.node (17179869184,
    30146496187) (Tr.node (17179869184, 29603970099) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29862963746) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29534665775) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585785189) (Tr.node (17179869184,
    29673030998) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033852972) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555576222) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60434 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60433 tailBranch56849

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60435 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58642 tailBranch60434

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34397500677)`. -/
def tailBranch60447 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34397500677) (Tr.node (17179869184, 31103094534) (Tr.node (17179869184,
    30146494063) (Tr.node (17179869184, 29603916678) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29861834650) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29534434649) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585717726) (Tr.node (17179869184,
    29672585892) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033842318) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555554770) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60448 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60447 tailBranch56863

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60449 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58656 tailBranch60448

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34339156900)`. -/
def tailBranch60461 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34339156900) (Tr.node (17179869184, 31101494812) (Tr.node (17179869184,
    30146473491) (Tr.node (17179869184, 29603863270) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29860809707) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29534224440) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585707646) (Tr.node (17179869184,
    29672191488) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033841027) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555524955) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60462 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60461 tailBranch56877

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60463 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58670 tailBranch60462

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34281009897)`. -/
def tailBranch60475 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34281009897) (Tr.node (17179869184, 31099897069) (Tr.node (17179869184,
    30146452930) (Tr.node (17179869184, 29603809876) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29859785122) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29534014273) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585697573) (Tr.node (17179869184,
    29671797201) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033839736) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555495147) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60476 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60475 tailBranch56891

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60477 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58684 tailBranch60476

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34223058347)`. -/
def tailBranch60489 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34223058347) (Tr.node (17179869184, 31099028862) (Tr.node (17179869184,
    30146395063) (Tr.node (17179869184, 29603740919) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29858657286) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29533804150) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585694145) (Tr.node (17179869184,
    29671352522) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033838759) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555473705) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60490 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60489 tailBranch56905

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60491 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58698 tailBranch60490

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34185628575)`. -/
def tailBranch60503 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34185628575) (Tr.node (17179869184, 31098161726) (Tr.node (17179869184,
    30146281078) (Tr.node (17179869184, 29603654423) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29857633383) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29533613928) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585684112) (Tr.node (17179869184,
    29670958454) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033837471) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555452268) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60504 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60503 tailBranch56919

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60505 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58712 tailBranch60504

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34164160668)`. -/
def tailBranch60517 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34164160668) (Tr.node (17179869184, 31097801257) (Tr.node (17179869184,
    30146223248) (Tr.node (17179869184, 29603585498) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29856708323) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29533403894) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585674086) (Tr.node (17179869184,
    29670611914) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033836497) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555422485) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60518 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60517 tailBranch56933

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60519 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58726 tailBranch60518

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34142764203)`. -/
def tailBranch60531 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34142764203) (Tr.node (17179869184, 31097441232) (Tr.node (17179869184,
    30146165449) (Tr.node (17179869184, 29603516591) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29855783586) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29533193904) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585664067) (Tr.node (17179869184,
    29670265476) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033835523) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555392708) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60532 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60531 tailBranch56947

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60533 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58740 tailBranch60532

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34132789985)`. -/
def tailBranch60545 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34132789985) (Tr.node (17179869184, 31096578801) (Tr.node (17179869184,
    30146144869) (Tr.node (17179869184, 29603463247) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29854760827) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29533003790) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585654057) (Tr.node (17179869184,
    29669963461) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033834549) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555353224) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60546 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60545 tailBranch56961

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60547 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58754 tailBranch60546

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129898425)`. -/
def tailBranch60559 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129898425) (Tr.node (17179869184, 31096219176) (Tr.node (17179869184,
    30146142696) (Tr.node (17179869184, 29603394379) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29853738425) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29532832558) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585587496) (Tr.node (17179869184,
    29669702798) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033833576) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555302671) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60560 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60559 tailBranch56975

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60561 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58768 tailBranch60560

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129834759)`. -/
def tailBranch60573 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129834759) (Tr.node (17179869184, 31095359607) (Tr.node (17179869184,
    30146140183) (Tr.node (17179869184, 29603325529) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29852814591) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29532642526) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585577477) (Tr.node (17179869184,
    29669442212) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033823950) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555263202) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60574 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60573 tailBranch56989

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60575 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58782 tailBranch60574

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129771302)`. -/
def tailBranch60587 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129771302) (Tr.node (17179869184, 31094501092) (Tr.node (17179869184,
    30146137671) (Tr.node (17179869184, 29603256697) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29851891078) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29532452533) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585567465) (Tr.node (17179869184,
    29669181704) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033814328) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555223743) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60588 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60587 tailBranch57003

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60589 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58796 tailBranch60588

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34128379716)`. -/
def tailBranch60601 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34128379716) (Tr.node (17179869184, 31092932085) (Tr.node (17179869184,
    30146116158) (Tr.node (17179869184, 29603170390) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29850869817) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29532262578) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585501177) (Tr.node (17179869184,
    29668880084) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033813352) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555184292) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60602 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60601 tailBranch57017

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60603 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58810 tailBranch60602

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126992671)`. -/
def tailBranch60615 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126992671) (Tr.node (17179869184, 31090442499) (Tr.node (17179869184,
    30146113644) (Tr.node (17179869184, 29603064643) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29849946916) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29532072662) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585329257) (Tr.node (17179869184,
    29668619718) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033803744) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555133793) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60616 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60615 tailBranch57031

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60617 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58824 tailBranch60616

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126934406)`. -/
def tailBranch60629 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126934406) (Tr.node (17179869184, 31087955951) (Tr.node (17179869184,
    30146092170) (Tr.node (17179869184, 29602978375) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29849117331) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29531862999) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585157466) (Tr.node (17179869184,
    29668318290) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033776601) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555070889) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60630 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60629 tailBranch57045

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60631 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58838 tailBranch60630

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126876329)`. -/
def tailBranch60643 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126876329) (Tr.node (17179869184, 31085472433) (Tr.node (17179869184,
    30146070707) (Tr.node (17179869184, 29602892130) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29848288036) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29531653379) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30584985804) (Tr.node (17179869184,
    29668016951) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033749470) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555008000) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60644 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60643 tailBranch57059

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60645 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58852 tailBranch60644

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34125524077)`. -/
def tailBranch60657 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34125524077) (Tr.node (17179869184, 31083908093) (Tr.node (17179869184,
    30146049256) (Tr.node (17179869184, 29602823365) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29847546965) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29531463570) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30584659877) (Tr.node (17179869184,
    29667715701) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033695949) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554957530) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60658 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60657 tailBranch57073

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60659 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58866 tailBranch60658

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34125468526)`. -/
def tailBranch60671 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34125468526) (Tr.node (17179869184, 31083049979) (Tr.node (17179869184,
    30146046732) (Tr.node (17179869184, 29602770095) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29846889101) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29531254039) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30584488376) (Tr.node (17179869184,
    29667455607) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033642450) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554918110) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60672 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60671 tailBranch57087

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60673 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58880 tailBranch60672

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34122827026)`. -/
def tailBranch60685 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34122827026) (Tr.node (17179869184, 31082686683) (Tr.node (17179869184,
    30146044628) (Tr.node (17179869184, 29602701370) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29846231466) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29531064305) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30584422023) (Tr.node (17179869184,
    29667154548) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033615334) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554867666) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60686 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60685 tailBranch57101

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60687 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58894 tailBranch60686

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34120193979)`. -/
def tailBranch60699 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34120193979) (Tr.node (17179869184, 31082323828) (Tr.node (17179869184,
    30146042525) (Tr.node (17179869184, 29602632662) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29845574060) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29530874608) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30584355719) (Tr.node (17179869184,
    29666853578) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033588230) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554817233) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60700 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60699 tailBranch57115

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60701 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58908 tailBranch60700

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34111213540)`. -/
def tailBranch60713 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34111213540) (Tr.node (17179869184, 31081961413) (Tr.node (17179869184,
    30146040423) (Tr.node (17179869184, 29602563972) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29844916883) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29530703711) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30584184795) (Tr.node (17179869184,
    29666508699) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033578606) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554754429) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60714 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60713 tailBranch57129

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60715 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58922 tailBranch60714

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34108583058)`. -/
def tailBranch60727 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34108583058) (Tr.node (17179869184, 31081882810) (Tr.node (17179869184,
    30146038322) (Tr.node (17179869184, 29602510746) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29844177219) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29530550625) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30584118531) (Tr.node (17179869184,
    29666116954) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033577606) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554691640) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60728 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60727 tailBranch57143

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60729 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58936 tailBranch60728

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34105960913)`. -/
def tailBranch60741 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34105960913) (Tr.node (17179869184, 31081881169) (Tr.node (17179869184,
    30146035825) (Tr.node (17179869184, 29602471009) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29843437813) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29530397570) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30583947958) (Tr.node (17179869184,
    29665675386) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033576396) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554641236) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60742 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60741 tailBranch57157

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60743 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58950 tailBranch60742

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34103347053)`. -/
def tailBranch60755 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34103347053) (Tr.node (17179869184, 31081879530) (Tr.node (17179869184,
    30146033330) (Tr.node (17179869184, 29602431282) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29842698664) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29530244545) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30583777513) (Tr.node (17179869184,
    29665233949) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033575186) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554590843) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60756 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60755 tailBranch57171

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60757 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58964 tailBranch60756

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34094556443)`. -/
def tailBranch60769 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34094556443) (Tr.node (17179869184, 31081749929) (Tr.node (17179869184,
    30146012138) (Tr.node (17179869184, 29602403065) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29841872338) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29530091552) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30583607195) (Tr.node (17179869184,
    29664842522) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033574190) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554551467) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60770 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60769 tailBranch57185

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60771 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58978 tailBranch60770

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34076027069)`. -/
def tailBranch60783 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34076027069) (Tr.node (17179869184, 31081289229) (Tr.node (17179869184,
    30145990957) (Tr.node (17179869184, 29602384389) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29841133673) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29529955364) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30583540949) (Tr.node (17179869184,
    29664401360) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033573195) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554521746) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60784 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60783 tailBranch57199

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60785 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch58992 tailBranch60784

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34067266596)`. -/
def tailBranch60797 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34067266596) (Tr.node (17179869184, 31081159664) (Tr.node (17179869184,
    30145988455) (Tr.node (17179869184, 29602373289) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29840307953) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29529802437) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30583370980) (Tr.node (17179869184,
    29664010149) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033572201) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554500322) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60798 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60797 tailBranch57213

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56167791775)`. -/
def tailBranch60799 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56167791775) tailBranch59006 tailBranch60798

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34058533458)`. -/
def tailBranch60811 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34058533458) (Tr.node (17179869184, 31081030254) (Tr.node (17179869184,
    30145985955) (Tr.node (17179869184, 29602362192) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29839482519) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29529649540) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30583201137) (Tr.node (17179869184,
    29663619053) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033571207) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554478902) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60812 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60811 tailBranch57227

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55937245030)`. -/
def tailBranch60813 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55937245030) tailBranch59020 tailBranch60812

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34055892693)`. -/
def tailBranch60825 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34055892693) (Tr.node (17179869184, 31080901000) (Tr.node (17179869184,
    30145964838) (Tr.node (17179869184, 29602343535) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29838744564) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29529513428) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30582880091) (Tr.node (17179869184,
    29663228073) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033570007) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554464418) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60826 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60825 tailBranch57241

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55062831137)`. -/
def tailBranch60827 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55062831137) tailBranch59034 tailBranch60826

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34047237914)`. -/
def tailBranch60839 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34047237914) (Tr.node (17179869184, 31080444055) (Tr.node (17179869184,
    30145906985) (Tr.node (17179869184, 29602324883) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29837919735) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29529360597) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30582360442) (Tr.node (17179869184,
    29662787477) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033559857) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554449937) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60840 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60839 tailBranch57255

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54832648480)`. -/
def tailBranch60841 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54832648480) tailBranch59048 tailBranch60840

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34044600244)`. -/
def tailBranch60853 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34044600244) (Tr.node (17179869184, 31080314837) (Tr.node (17179869184,
    30145849164) (Tr.node (17179869184, 29602296728) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29837095191) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29529224537) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30581594997) (Tr.node (17179869184,
    29662396712) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033558656) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554435459) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60854 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60853 tailBranch57269

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54831211280)`. -/
def tailBranch60855 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54831211280) tailBranch59062 tailBranch60854

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34041970703)`. -/
def tailBranch60867 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34041970703) (Tr.node (17179869184, 31080185775) (Tr.node (17179869184,
    30145791373) (Tr.node (17179869184, 29602268580) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29836270933) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29529088504) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30580830120) (Tr.node (17179869184,
    29662006063) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033557456) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554420985) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60868 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60867 tailBranch57283

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54829795061)`. -/
def tailBranch60869 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54829795061) tailBranch59076 tailBranch60868

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34039349240)`. -/
def tailBranch60881 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34039349240) (Tr.node (17179869184, 31080056866) (Tr.node (17179869184,
    30145770257) (Tr.node (17179869184, 29602249937) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29835533913) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29528968255) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30579772920) (Tr.node (17179869184,
    29661565886) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033556473) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554399596) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60882 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60881 tailBranch57297

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54621143406)`. -/
def tailBranch60883 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54621143406) tailBranch59090 tailBranch60882

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34039245923)`. -/
def tailBranch60895 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34039245923) (Tr.node (17179869184, 31080054893) (Tr.node (17179869184,
    30145749153) (Tr.node (17179869184, 29602238846) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29834879197) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29528832280) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30578716502) (Tr.node (17179869184,
    29661073257) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033555276) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554385127) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60896 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60895 tailBranch57311

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54619290608)`. -/
def tailBranch60897 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54619290608) tailBranch59104 tailBranch60896

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34038308297)`. -/
def tailBranch60909 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34038308297) (Tr.node (17179869184, 31079926560) (Tr.node (17179869184,
    30145728059) (Tr.node (17179869184, 29602220215) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29834142717) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29528679622) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30577321613) (Tr.node (17179869184,
    29660633323) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033554079) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554363749) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60910 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60909 tailBranch57325

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54490319955)`. -/
def tailBranch60911 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54490319955) tailBranch59118 tailBranch60910

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34037373526)`. -/
def tailBranch60923 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34037373526) (Tr.node (17179869184, 31079798379) (Tr.node (17179869184,
    30145706977) (Tr.node (17179869184, 29602201589) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29833406491) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29528526994) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30575927756) (Tr.node (17179869184,
    29660193519) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033552883) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554342377) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60924 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60923 tailBranch57339

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54363128265)`. -/
def tailBranch60925 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54363128265) tailBranch59132 tailBranch60924

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60926 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60925 tailBranch60029

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34032342995)`. -/
def tailBranch60937 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34032342995) (Tr.node (17179869184, 31079670351) (Tr.node (17179869184,
    30145649439) (Tr.node (17179869184, 29602173490) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29832670521) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29528391096) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30574873213) (Tr.node (17179869184,
    29659701356) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033551907) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554321009) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60938 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60937 tailBranch57353

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53815961573)`. -/
def tailBranch60939 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53815961573) tailBranch59146 tailBranch60938

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60940 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60939 tailBranch60043

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34020014428)`. -/
def tailBranch60951 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34020014428) (Tr.node (17179869184, 31079668288) (Tr.node (17179869184,
    30145628365) (Tr.node (17179869184, 29602133985) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29831934805) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29528270950) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30573481681) (Tr.node (17179869184,
    29659209338) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033542493) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554306549) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60952 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60951 tailBranch57367

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53688516837)`. -/
def tailBranch60953 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53688516837) tailBranch59160 tailBranch60952

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60954 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60953 tailBranch60057

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34014997076)`. -/
def tailBranch60965 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34014997076) (Tr.node (17179869184, 31079597417) (Tr.node (17179869184,
    30145625808) (Tr.node (17179869184, 29602094489) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29831199343) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29528135110) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30571707111) (Tr.node (17179869184,
    29658662083) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033516005) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554297649) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60966 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60965 tailBranch57381

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53562760162)`. -/
def tailBranch60967 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53562760162) tailBranch59174 tailBranch60966

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60968 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60967 tailBranch60071

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34009994814)`. -/
def tailBranch60979 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34009994814) (Tr.node (17179869184, 31079526630) (Tr.node (17179869184,
    30145623252) (Tr.node (17179869184, 29602055004) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29830464136) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527999297) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30569933848) (Tr.node (17179869184,
    29658114989) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033489529) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554288752) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60980 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60979 tailBranch57395

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438647411)`. -/
def tailBranch60981 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438647411) tailBranch59188 tailBranch60980

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60982 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60981 tailBranch60085

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34005007551)`. -/
def tailBranch60993 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34005007551) (Tr.node (17179869184, 31079455926) (Tr.node (17179869184,
    30145621328) (Tr.node (17179869184, 29602002194) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29829810840) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527863512) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30567732354) (Tr.node (17179869184,
    29657623373) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033437389) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554284068) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60994 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60993 tailBranch57409

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438612564)`. -/
def tailBranch60995 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438612564) tailBranch59202 tailBranch60994

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch60996 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch60995 tailBranch60099

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33992905298)`. -/
def tailBranch61007 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33992905298) (Tr.node (17179869184, 31079385306) (Tr.node (17179869184,
    30145618780) (Tr.node (17179869184, 29601934134) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29829234566) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527743454) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30565961404) (Tr.node (17179869184,
    29657184238) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033351004) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554275176) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61008 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61007 tailBranch57423

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53320795053)`. -/
def tailBranch61009 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53320795053) tailBranch59216 tailBranch61008

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61010 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61009 tailBranch60113

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33970655140)`. -/
def tailBranch61021 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33970655140) (Tr.node (17179869184, 31079314770) (Tr.node (17179869184,
    30145616862) (Tr.node (17179869184, 29601848903) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29828581748) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527638150) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30564191756) (Tr.node (17179869184,
    29656794597) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033221815) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554260739) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61022 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61021 tailBranch57437

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52853490187)`. -/
def tailBranch61023 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52853490187) tailBranch59230 tailBranch61022

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61024 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61023 tailBranch60127

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33948471104)`. -/
def tailBranch61035 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33948471104) (Tr.node (17179869184, 31079244316) (Tr.node (17179869184,
    30145614945) (Tr.node (17179869184, 29601763693) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29827929155) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527532867) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30562423409) (Tr.node (17179869184,
    29656405069) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033092679) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554246305) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61036 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61035 tailBranch57451

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52391990500)`. -/
def tailBranch61037 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52391990500) tailBranch59244 tailBranch61036

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61038 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61037 tailBranch60141

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33936425413)`. -/
def tailBranch61049 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33936425413) (Tr.node (17179869184, 31078915306) (Tr.node (17179869184,
    30145595935) (Tr.node (17179869184, 29601695678) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29827195361) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527441360) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30561037183) (Tr.node (17179869184,
    29655966351) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30032963598) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554224996) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61050 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61049 tailBranch57465

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51936153529)`. -/
def tailBranch61051 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51936153529) tailBranch59258 tailBranch61050

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61052 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61051 tailBranch60155

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33924415307)`. -/
def tailBranch61063 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33924415307) (Tr.node (17179869184, 31078586684) (Tr.node (17179869184,
    30145594015) (Tr.node (17179869184, 29601610516) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29826461821) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527336122) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30559986162) (Tr.node (17179869184,
    29655475550) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30032877310) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554195482) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61064 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61063 tailBranch57479

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51815659838)`. -/
def tailBranch61065 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51815659838) tailBranch59272 tailBranch61064

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61066 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61065 tailBranch60169

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33902495230)`. -/
def tailBranch61077 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33902495230) (Tr.node (17179869184, 31077812014) (Tr.node (17179869184,
    30145592097) (Tr.node (17179869184, 29601506293) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29825809849) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527244649) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30558602232) (Tr.node (17179869184,
    29654984893) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30032748356) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554174181) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61078 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61077 tailBranch57493

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51375901540)`. -/
def tailBranch61079 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51375901540) tailBranch59286 tailBranch61078

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch61080 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61079 tailBranch60183

end TernaryGoldbach.MinorArcs.G2TailNum
