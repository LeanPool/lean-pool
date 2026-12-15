/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie002
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(137438953472, 152299416690)`. -/
def tailBranch28394 : Tr (ℕ × ℕ) :=
  Tr.node (137438953472, 152299416690) tailBranch28341 tailBranch28393

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(549755813888, 1483286220167)`. -/
def tailBranch28395 : Tr (ℕ × ℕ) :=
  Tr.node (549755813888, 1483286220167) tailBranch28394 tailBranch28368

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39098580488)`. -/
def tailBranch28401 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39098580488) (Tr.node (17179869184, 33050783892) (Tr.node (17179869184,
    30963834157) (Tr.node (17179869184, 30130011155) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30347538780) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001423939) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31140088464) (Tr.node (17179869184,
    30188544593) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30594293519) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30053990704) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54831211280)`. -/
def tailBranch28402 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54831211280) tailBranch28401 tailBranch26737

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28403 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28402 tailBranch27570

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28404 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch27987 tailBranch28403

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28405 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28196 tailBranch28404

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 188312024189)`. -/
def tailBranch28406 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 188312024189) tailBranch28301 tailBranch28405

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28407 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28406 tailBranch28354

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28408 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28381 tailBranch28407

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch28409 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch28395 tailBranch28408

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39669335710)`. -/
def tailBranch31586 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39669335710) (Tr.node (17179869184, 33248611244) (Tr.node (17179869184,
    30983976858) (Tr.node (17179869184, 30134733015) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30354018052) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001503205) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31153808650) (Tr.node (17179869184,
    30193708760) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29956652325) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594459188) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30061690815) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39661549026)`. -/
def tailBranch31599 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39661549026) (Tr.node (17179869184, 33233074816) (Tr.node (17179869184,
    30982799184) (Tr.node (17179869184, 30134303473) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30353652971) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001472796) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31150879658) (Tr.node (17179869184,
    30193132604) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29956276976) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594452944) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30060773405) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39628064923)`. -/
def tailBranch31612 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39628064923) (Tr.node (17179869184, 33210438793) (Tr.node (17179869184,
    30981622743) (Tr.node (17179869184, 30133980265) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30353105501) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001460038) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31149198404) (Tr.node (17179869184,
    30192707400) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29955963902) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594446705) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30059712819) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39620272119)`. -/
def tailBranch31625 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39620272119) (Tr.node (17179869184, 33179412200) (Tr.node (17179869184,
    30979820390) (Tr.node (17179869184, 30133748211) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30352558404) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001457379) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31148418680) (Tr.node (17179869184,
    30192132006) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29955707418) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594436291) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30058796168) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39612520656)`. -/
def tailBranch31638 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39612520656) (Tr.node (17179869184, 33148455408) (Tr.node (17179869184,
    30978019920) (Tr.node (17179869184, 30133516274) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30352011679) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001454721) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31147640070) (Tr.node (17179869184,
    30191556947) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29955451027) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594425886) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30057879927) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39604810097)`. -/
def tailBranch31651 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39604810097) (Tr.node (17179869184, 33125937026) (Tr.node (17179869184,
    30976845997) (Tr.node (17179869184, 30133193654) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30351246686) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001452064) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31145969047) (Tr.node (17179869184,
    30190982220) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29955138337) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594419709) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30057096897) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39572561351)`. -/
def tailBranch31664 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39572561351) (Tr.node (17179869184, 33110488313) (Tr.node (17179869184,
    30975050005) (Tr.node (17179869184, 30132765539) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30350482212) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001439343) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31144300402) (Tr.node (17179869184,
    30190557760) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29954825762) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594409351) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30056436515) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39499450992)`. -/
def tailBranch31677 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39499450992) (Tr.node (17179869184, 33100758570) (Tr.node (17179869184,
    30972501897) (Tr.node (17179869184, 30132217157) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30349936330) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001436685) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31143523055) (Tr.node (17179869184,
    30190260704) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29954451396) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594399001) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30055888244) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39426720428)`. -/
def tailBranch31690 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39426720428) (Tr.node (17179869184, 33091050522) (Tr.node (17179869184,
    30969956441) (Tr.node (17179869184, 30131669052) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30349390819) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001434029) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31142746812) (Tr.node (17179869184,
    30189963820) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29954077167) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594388660) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30055340218) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39297944429)`. -/
def tailBranch31703 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39297944429) (Tr.node (17179869184, 33075732997) (Tr.node (17179869184,
    30967413633) (Tr.node (17179869184, 30130986095) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30348628223) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001433937) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31141088249) (Tr.node (17179869184,
    30189540256) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29953635680) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594382574) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30054792436) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39225713605)`. -/
def tailBranch31716 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39225713605) (Tr.node (17179869184, 33060449472) (Tr.node (17179869184,
    30965622966) (Tr.node (17179869184, 30130438478) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30348083317) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001428937) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31140313188) (Tr.node (17179869184,
    30188967748) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29953194354) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594372280) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30054346082) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39098580488)`. -/
def tailBranch31729 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39098580488) (Tr.node (17179869184, 33050783892) (Tr.node (17179869184,
    30963834157) (Tr.node (17179869184, 30130011155) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30347538780) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001423939) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31140088464) (Tr.node (17179869184,
    30188544593) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29952680323) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594293519) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30053990704) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38972094362)`. -/
def tailBranch31742 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38972094362) (Tr.node (17179869184, 33041139671) (Tr.node (17179869184,
    30962047202) (Tr.node (17179869184, 30129584048) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30346994612) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001418944) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31139864057) (Tr.node (17179869184,
    30188121683) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29952166479) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594214823) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30053635483) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38776825810)`. -/
def tailBranch31755 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38776825810) (Tr.node (17179869184, 33035797925) (Tr.node (17179869184,
    30959517453) (Tr.node (17179869184, 30129157155) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30346234557) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001401610) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31139094279) (Tr.node (17179869184,
    30187550351) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29951725582) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594204495) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30053189811) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38582540984)`. -/
def tailBranch31768 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38582540984) (Tr.node (17179869184, 33033486242) (Tr.node (17179869184,
    30956118072) (Tr.node (17179869184, 30128835356) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30345222996) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001384283) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31137456171) (Tr.node (17179869184,
    30186979347) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29951212138) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594198569) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30052643532) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38306383649)`. -/
def tailBranch31781 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38306383649) (Tr.node (17179869184, 33028175929) (Tr.node (17179869184,
    30953592718) (Tr.node (17179869184, 30128408948) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30344463811) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001379286) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31135820364) (Tr.node (17179869184,
    30186557010) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29950771535) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594133397) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30052198213) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38031603663)`. -/
def tailBranch31794 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38031603663) (Tr.node (17179869184, 33022877248) (Tr.node (17179869184,
    30951069972) (Tr.node (17179869184, 30127982754) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30343705138) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001374291) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31134186854) (Tr.node (17179869184,
    30186134916) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29950331092) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594068277) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30051753093) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37839467127)`. -/
def tailBranch31807 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37839467127) (Tr.node (17179869184, 33013391592) (Tr.node (17179869184,
    30949288737) (Tr.node (17179869184, 30127661341) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30343162139) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001374195) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31133418427) (Tr.node (17179869184,
    30185713065) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29949957825) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594003211) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30051207637) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37714633271)`. -/
def tailBranch31820 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37714633271) (Tr.node (17179869184, 33008108202) (Tr.node (17179869184,
    30948119170) (Tr.node (17179869184, 30127235631) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30342404646) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001371594) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31133191629) (Tr.node (17179869184,
    30185143650) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29949646138) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593997237) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30050662423) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37642198939)`. -/
def tailBranch31833 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37642198939) (Tr.node (17179869184, 33002836309) (Tr.node (17179869184,
    30947432225) (Tr.node (17179869184, 30126691119) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30341862246) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001371498) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31132426328) (Tr.node (17179869184,
    30184722205) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29949334564) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593987194) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30050217811) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37570118810)`. -/
def tailBranch31846 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37570118810) (Tr.node (17179869184, 32997575865) (Tr.node (17179869184,
    30946745985) (Tr.node (17179869184, 30126146880) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30341320212) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001371403) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31131662095) (Tr.node (17179869184,
    30184301002) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29949023102) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593977158) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30049773396) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37535624757)`. -/
def tailBranch31859 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37535624757) (Tr.node (17179869184, 32988203348) (Tr.node (17179869184,
    30945581141) (Tr.node (17179869184, 30125721697) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30340778542) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001366435) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31131435188) (Tr.node (17179869184,
    30183732751) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29948650445) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593971244) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30049229002) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37524855622)`. -/
def tailBranch31872 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37524855622) (Tr.node (17179869184, 32982958025) (Tr.node (17179869184,
    30943813175) (Tr.node (17179869184, 30125296727) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30340023557) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001366339) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31131428852) (Tr.node (17179869184,
    30182995681) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29948211158) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593961253) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30048684848) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37514138387)`. -/
def tailBranch31885 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37514138387) (Tr.node (17179869184, 32973636069) (Tr.node (17179869184,
    30942047022) (Tr.node (17179869184, 30124975939) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30339482484) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001366243) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31131203099) (Tr.node (17179869184,
    30182068099) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29947699819) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593955371) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30048240941) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37503472554)`. -/
def tailBranch31898 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37503472554) (Tr.node (17179869184, 32964334182) (Tr.node (17179869184,
    30940282677) (Tr.node (17179869184, 30124655312) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338941774) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001366147) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31130977659) (Tr.node (17179869184,
    30181141049) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29947188664) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593949493) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30047797230) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37502930838)`. -/
def tailBranch31911 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37502930838) (Tr.node (17179869184, 32949840297) (Tr.node (17179869184,
    30939120941) (Tr.node (17179869184, 30124424072) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338578984) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001361198) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31130971174) (Tr.node (17179869184,
    30180405040) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29946600102) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593943620) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30047253893) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37499798650)`. -/
def tailBranch31924 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37499798650) (Tr.node (17179869184, 32940568365) (Tr.node (17179869184,
    30938435519) (Tr.node (17179869184, 30124103813) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338358564) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001361101) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31130964698) (Tr.node (17179869184,
    30179669453) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29945928740) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593933748) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30046600950) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37499279262)`. -/
def tailBranch31937 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37499279262) (Tr.node (17179869184, 32926148803) (Tr.node (17179869184,
    30937276704) (Tr.node (17179869184, 30123872763) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338245105) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001356159) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31130867420) (Tr.node (17179869184,
    30178744224) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29945340574) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593927906) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30045948297) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37498762318)`. -/
def tailBranch31950 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37498762318) (Tr.node (17179869184, 32911760019) (Tr.node (17179869184,
    30936119070) (Tr.node (17179869184, 30123641829) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338131722) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001351219) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31130770276) (Tr.node (17179869184,
    30177819525) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29944752620) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593922069) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30045295932) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37495755268)`. -/
def tailBranch31963 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37495755268) (Tr.node (17179869184, 32902527804) (Tr.node (17179869184,
    30934962616) (Tr.node (17179869184, 30123322145) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338089950) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001334141) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31130673266) (Tr.node (17179869184,
    30176683962) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29944242252) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593858719) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30044753417) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37478414075)`. -/
def tailBranch31976 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37478414075) (Tr.node (17179869184, 32888212262) (Tr.node (17179869184,
    30933213076) (Tr.node (17179869184, 30123091400) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338048207) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001297647) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31130576390) (Tr.node (17179869184,
    30175549048) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29943654750) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593852870) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30044101680) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37435224331)`. -/
def tailBranch31989 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37435224331) (Tr.node (17179869184, 32879009580) (Tr.node (17179869184,
    30932058432) (Tr.node (17179869184, 30122860770) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338042982) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001234477) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31130570299) (Tr.node (17179869184,
    30174625704) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29943067461) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593789692) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30043330820) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37392234079)`. -/
def tailBranch32002 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37392234079) (Tr.node (17179869184, 32869826376) (Tr.node (17179869184,
    30930904961) (Tr.node (17179869184, 30122630255) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338037761) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001171332) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31130564217) (Tr.node (17179869184,
    30173702887) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29942480383) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593726566) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30042560300) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37312568161)`. -/
def tailBranch32015 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37312568161) (Tr.node (17179869184, 32864600940) (Tr.node (17179869184,
    30929162073) (Tr.node (17179869184, 30122399855) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337996173) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001134863) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31130558143) (Tr.node (17179869184,
    30172570167) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29941810928) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593720688) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30041909325) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37185493764)`. -/
def tailBranch32028 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37185493764) (Tr.node (17179869184, 32855465888) (Tr.node (17179869184,
    30928010403) (Tr.node (17179869184, 30122081156) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337990946) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001117781) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31130342318) (Tr.node (17179869184,
    30171648288) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29941053755) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593714815) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30041367731) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37000576351)`. -/
def tailBranch32041 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37000576351) (Tr.node (17179869184, 32846350048) (Tr.node (17179869184,
    30927327082) (Tr.node (17179869184, 30121850944) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337987445) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001100706) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31130336178) (Tr.node (17179869184,
    30170726934) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29940384751) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593705318) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30040925381) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36816497568)`. -/
def tailBranch32054 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36816497568) (Tr.node (17179869184, 32837253338) (Tr.node (17179869184,
    30926644452) (Tr.node (17179869184, 30121620847) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337983948) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001083638) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31130330046) (Tr.node (17179869184,
    30169806104) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29939715988) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593695829) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30040483227) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36565069206)`. -/
def tailBranch32067 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36565069206) (Tr.node (17179869184, 32828175679) (Tr.node (17179869184,
    30925497339) (Tr.node (17179869184, 30121464742) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337978756) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001066576) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31130116079) (Tr.node (17179869184,
    30169073802) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29939047465) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593690012) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30040130131) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36382363349)`. -/
def tailBranch32080 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36382363349) (Tr.node (17179869184, 32822976804) (Tr.node (17179869184,
    30924351384) (Tr.node (17179869184, 30121368268) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337937520) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001061605) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31130109882) (Tr.node (17179869184,
    30168154133) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29938291479) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593627679) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30039856023) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36256965421)`. -/
def tailBranch32093 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36256965421) (Tr.node (17179869184, 32813946156) (Tr.node (17179869184,
    30923670003) (Tr.node (17179869184, 30121317107) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337896311) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001056636) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31130103693) (Tr.node (17179869184,
    30167026027) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29937535764) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593621851) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30039503274) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36132126061)`. -/
def tailBranch32106 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36132126061) (Tr.node (17179869184, 32804934303) (Tr.node (17179869184,
    30922989309) (Tr.node (17179869184, 30121265972) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337855129) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001051669) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31130097512) (Tr.node (17179869184,
    30165898562) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29936780320) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593616027) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30039150681) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36007840313)`. -/
def tailBranch32119 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36007840313) (Tr.node (17179869184, 32799754090) (Tr.node (17179869184,
    30921847866) (Tr.node (17179869184, 30121245847) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337849914) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001046704) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31130005929) (Tr.node (17179869184,
    30164980234) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29936112666) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593553982) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30038876870) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35829168689)`. -/
def tailBranch32132 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35829168689) (Tr.node (17179869184, 32797342132) (Tr.node (17179869184,
    30921168136) (Tr.node (17179869184, 30121194781) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337846512) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001029700) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31129914470) (Tr.node (17179869184,
    30164249407) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29935357797) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593491986) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30038671836) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35705756599)`. -/
def tailBranch32145 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35705756599) (Tr.node (17179869184, 32792190115) (Tr.node (17179869184,
    30920029508) (Tr.node (17179869184, 30121098675) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337841316) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001024736) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31129908475) (Tr.node (17179869184,
    30163684518) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29934690591) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593430040) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30038466893) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35582884607)`. -/
def tailBranch32158 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35582884607) (Tr.node (17179869184, 32787048732) (Tr.node (17179869184,
    30918892023) (Tr.node (17179869184, 30121002617) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337836124) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001019773) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31129902488) (Tr.node (17179869184,
    30163119949) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29934023625) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593368144) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30038262040) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35504360313)`. -/
def tailBranch32171 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35504360313) (Tr.node (17179869184, 32784642515) (Tr.node (17179869184,
    30918213536) (Tr.node (17179869184, 30120847523) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337795254) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30001002803) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31129695072) (Tr.node (17179869184,
    30162699669) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29933269632) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593362259) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30038057277) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35460041032)`. -/
def tailBranch32184 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35460041032) (Tr.node (17179869184, 32782241245) (Tr.node (17179869184,
    30917078845) (Tr.node (17179869184, 30120751535) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337790056) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000997841) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31129002071) (Tr.node (17179869184,
    30162402297) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29932515910) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593353216) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30037911166) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35440040791)`. -/
def tailBranch32197 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35440040791) (Tr.node (17179869184, 32777144720) (Tr.node (17179869184,
    30915945290) (Tr.node (17179869184, 30120655593) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337786715) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000992881) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31127541622) (Tr.node (17179869184,
    30161982568) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29931669961) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593282128) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30037706610) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35420126572)`. -/
def tailBranch32210 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35420126572) (Tr.node (17179869184, 32772058629) (Tr.node (17179869184,
    30914812869) (Tr.node (17179869184, 30120559699) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337783376) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000987923) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31126083136) (Tr.node (17179869184,
    30161563077) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29930824316) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593211097) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30037502144) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35414789905)`. -/
def tailBranch32223 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35414789905) (Tr.node (17179869184, 32769663118) (Tr.node (17179869184,
    30914135901) (Tr.node (17179869184, 30120463852) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337778214) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000970997) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31125391244) (Tr.node (17179869184,
    30161266082) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29929978973) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593019629) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30037356179) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35409475997)`. -/
def tailBranch32236 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35409475997) (Tr.node (17179869184, 32767272492) (Tr.node (17179869184,
    30913797305) (Tr.node (17179869184, 30120309272) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337737686) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000954078) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31125182461) (Tr.node (17179869184,
    30161070384) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29929036295) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30592948638) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30037258840) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35389976171)`. -/
def tailBranch32249 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35389976171) (Tr.node (17179869184, 32762230327) (Tr.node (17179869184,
    30913122080) (Tr.node (17179869184, 30120213494) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337732518) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000949119) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31124973956) (Tr.node (17179869184,
    30160773788) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29927991057) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30592939502) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30037113025) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35370558798)`. -/
def tailBranch32262 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35370558798) (Tr.node (17179869184, 32757198399) (Tr.node (17179869184,
    30912447528) (Tr.node (17179869184, 30120117763) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337727353) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000944162) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31124765731) (Tr.node (17179869184,
    30160477359) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29926946192) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30592930373) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30036967274) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35328489401)`. -/
def tailBranch32275 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35328489401) (Tr.node (17179869184, 32754813550) (Tr.node (17179869184,
    30912109387) (Tr.node (17179869184, 30120066750) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337686974) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000939207) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31124758684) (Tr.node (17179869184,
    30160181097) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29925793627) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30592859695) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30036763394) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35309157917)`. -/
def tailBranch32288 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35309157917) (Tr.node (17179869184, 32749808279) (Tr.node (17179869184,
    30911436565) (Tr.node (17179869184, 30119971140) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337578168) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000939090) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31124751646) (Tr.node (17179869184,
    30159985687) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29924749471) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30592669693) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30036559603) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35303752979)`. -/
def tailBranch32301 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35303752979) (Tr.node (17179869184, 32744813111) (Tr.node (17179869184,
    30910316054) (Tr.node (17179869184, 30119817101) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337469435) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000936724) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31124545152) (Tr.node (17179869184,
    30159790387) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29923705688) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30592302869) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30036413996) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298370515)`. -/
def tailBranch32314 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298370515) (Tr.node (17179869184, 32739828003) (Tr.node (17179869184,
    30909196653) (Tr.node (17179869184, 30119663138) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337360772) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000934360) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31124338933) (Tr.node (17179869184,
    30159595197) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29922662278) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30591936334) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30036268454) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298293179)`. -/
def tailBranch32327 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298293179) (Tr.node (17179869184, 32737449453) (Tr.node (17179869184,
    30908525056) (Tr.node (17179869184, 30119437033) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337252182) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000934243) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31124331758) (Tr.node (17179869184,
    30159299789) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29921511478) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30591746549) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30036171260) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298216161)`. -/
def tailBranch32340 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298216161) (Tr.node (17179869184, 32732490496) (Tr.node (17179869184,
    30908186943) (Tr.node (17179869184, 30119211040) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337042517) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000931883) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31124126528) (Tr.node (17179869184,
    30158883621) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29920248110) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30591675722) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30036112659) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298139460)`. -/
def tailBranch32353 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298139460) (Tr.node (17179869184, 32724029700) (Tr.node (17179869184,
    30907517058) (Tr.node (17179869184, 30119057240) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30336934013) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000929524) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31124119289) (Tr.node (17179869184,
    30158588483) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29918867011) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30591486353) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30036015569) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298063073)`. -/
def tailBranch32366 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298063073) (Tr.node (17179869184, 32715585808) (Tr.node (17179869184,
    30906847835) (Tr.node (17179869184, 30118903515) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30336825581) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000927165) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31124112060) (Tr.node (17179869184,
    30158293511) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29917486403) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30591297133) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035918522) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35297986997)`. -/
def tailBranch32379 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35297986997) (Tr.node (17179869184, 32710644406) (Tr.node (17179869184,
    30906510179) (Tr.node (17179869184, 30118808031) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30336717219) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000915537) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31123908520) (Tr.node (17179869184,
    30158098617) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29916224305) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30591108062) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035859967) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35295096646)`. -/
def tailBranch32392 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35295096646) (Tr.node (17179869184, 32708264387) (Tr.node (17179869184,
    30906172856) (Tr.node (17179869184, 30118654489) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30336676774) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000903914) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31123901227) (Tr.node (17179869184,
    30157903832) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29914844725) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30591037246) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035830212) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35295025506)`. -/
def tailBranch32405 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35295025506) (Tr.node (17179869184, 32703348586) (Tr.node (17179869184,
    30906054084) (Tr.node (17179869184, 30118559074) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30336568609) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000876026) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31123698656) (Tr.node (17179869184,
    30157609479) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29913583484) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30590848587) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035800470) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35294954652)`. -/
def tailBranch32418 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35294954652) (Tr.node (17179869184, 32698442530) (Tr.node (17179869184,
    30905935429) (Tr.node (17179869184, 30118463705) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30336460515) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000848148) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31123496351) (Tr.node (17179869184,
    30157315292) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29912322692) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30590660077) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035770741) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35290090666)`. -/
def tailBranch32431 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35290090666) (Tr.node (17179869184, 32696068409) (Tr.node (17179869184,
    30905816890) (Tr.node (17179869184, 30118310452) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30336252346) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000797040) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31122835720) (Tr.node (17179869184,
    30157120734) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29911062350) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30590297733) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035760114) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285246096)`. -/
def tailBranch32444 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285246096) (Tr.node (17179869184, 32691187588) (Tr.node (17179869184,
    30905481696) (Tr.node (17179869184, 30118085729) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30336044312) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000769177) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31121455452) (Tr.node (17179869184,
    30156826937) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29909684861) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30589935674) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035758970) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285167704)`. -/
def tailBranch32457 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285167704) (Tr.node (17179869184, 32686316385) (Tr.node (17179869184,
    30905363231) (Tr.node (17179869184, 30117861116) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30335936321) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000718119) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31120795780) (Tr.node (17179869184,
    30156413668) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29908425374) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30589573898) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035757827) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285089622)`. -/
def tailBranch32470 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285089622) (Tr.node (17179869184, 32681454761) (Tr.node (17179869184,
    30905244883) (Tr.node (17179869184, 30117636612) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30335828400) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000667081) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31120136971) (Tr.node (17179869184,
    30156000630) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29907166335) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30589212406) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035756685) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35280368197)`. -/
def tailBranch32483 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35280368197) (Tr.node (17179869184, 32673236257) (Tr.node (17179869184,
    30905232772) (Tr.node (17179869184, 30117327263) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30335787871) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000585930) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31119479023) (Tr.node (17179869184,
    30155448115) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29906019857) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30589024178) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035755437) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35263953968)`. -/
def tailBranch32496 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35263953968) (Tr.node (17179869184, 32668387953) (Tr.node (17179869184,
    30905217529) (Tr.node (17179869184, 30116919601) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30335782352) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30000534921) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 31119275751) (Tr.node (17179869184,
    30154736060) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29904980595) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30588836097) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30035754298) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32509 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35259237548) (Tr.node (17179869184, 31119267377) (Tr.node
    (17179869184, 30154024402) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29904043217) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30588764942) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035753159) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32666017655) (Tr.node (17179869184, 30335741910) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000507074) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30905090426) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30116400198) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32522 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35254539516) (Tr.node (17179869184, 31119259013) (Tr.node
    (17179869184, 30153313142) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29903106172) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30588693842) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035752020) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32663651982) (Tr.node (17179869184, 30335701493) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000479238) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30904963446) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30115881048) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32535 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35254441362) (Tr.node (17179869184, 31119057372) (Tr.node
    (17179869184, 30152761609) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29902169460) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30588683808) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035741479) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32661290916) (Tr.node (17179869184, 30335594194) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000467585) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30904836590) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30115236893) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32548 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35252110978) (Tr.node (17179869184, 31119048945) (Tr.node
    (17179869184, 30152349376) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29901329174) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30588612888) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035712054) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32660515291) (Tr.node (17179869184, 30335388143) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000465174) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30904709858) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30114593052) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32561 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35252017954) (Tr.node (17179869184, 31118978974) (Tr.node
    (17179869184, 30152056080) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29900393162) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30588602844) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035654288) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32660463599) (Tr.node (17179869184, 30335182226) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000465080) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30904694465) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30113811014) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32574 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35251925288) (Tr.node (17179869184, 31118909093) (Tr.node
    (17179869184, 30151762947) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29899457480) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30588592807) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035596548) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32660412007) (Tr.node (17179869184, 30334976442) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000464986) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30904679087) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30113029358) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32587 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35251832976) (Tr.node (17179869184, 31118900866) (Tr.node
    (17179869184, 30151568355) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29898421055) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30588522190) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035567140) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32660234107) (Tr.node (17179869184, 30334640521) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000464892) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30904663725) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30112386329) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32600 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35247420600) (Tr.node (17179869184, 31118892650) (Tr.node
    (17179869184, 30151275608) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29897278812) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30588336395) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035556585) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32660183280) (Tr.node (17179869184, 30334434930) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000460215) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30904537963) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30111868293) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32613 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35247324813) (Tr.node (17179869184, 31118884445) (Tr.node
    (17179869184, 30151081183) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29896243084) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30588150745) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035555426) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32660007112) (Tr.node (17179869184, 30334327727) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000444079) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30904195896) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30111461651) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32626 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35247229388) (Tr.node (17179869184, 31118876251) (Tr.node
    (17179869184, 30150886866) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29895207723) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30587965238) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035554267) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32659831283) (Tr.node (17179869184, 30334220593) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000427949) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30903854160) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30111055207) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32639 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35242922819) (Tr.node (17179869184, 31118680348) (Tr.node
    (17179869184, 30150594727) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29894172728) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30587894636) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035553109) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32659781853) (Tr.node (17179869184, 30334179952) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000393514) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30903191503) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30110648960) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32652 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35242823985) (Tr.node (17179869184, 31118672092) (Tr.node
    (17179869184, 30150185034) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29893138100) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30587709527) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035551918) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32659732517) (Tr.node (17179869184, 30334073010) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000377391) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30902103550) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30110242911) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32665 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35238576729) (Tr.node (17179869184, 31118604500) (Tr.node
    (17179869184, 30149893160) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29892204491) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30587638966) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035550763) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32658993817) (Tr.node (17179869184, 30334032388) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000342992) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30901016647) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30109726360) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32678 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35234345292) (Tr.node (17179869184, 31118536994) (Tr.node
    (17179869184, 30149601447) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29891271214) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30587568460) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035549608) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32658256525) (Tr.node (17179869184, 30333991793) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000308606) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30899930794) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30109210060) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32691 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35234239300) (Tr.node (17179869184, 31118165998) (Tr.node
    (17179869184, 30149309896) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29890237755) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30587383999) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035539128) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32657520636) (Tr.node (17179869184, 30333985973) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000249144) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30899269614) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30108694011) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32704 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35234133699) (Tr.node (17179869184, 31118098433) (Tr.node
    (17179869184, 30149115932) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29889099085) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30587032118) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035537972) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32657470058) (Tr.node (17179869184, 30333980156) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000189704) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30898186309) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30108054550) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32717 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35232217635) (Tr.node (17179869184, 31118030954) (Tr.node
    (17179869184, 30148999664) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29888066320) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586847832) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035527506) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32657305508) (Tr.node (17179869184, 30333977790) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000130288) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30896578306) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30107538944) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32730 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35230308601) (Tr.node (17179869184, 31117963561) (Tr.node
    (17179869184, 30148883460) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29887033919) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586663690) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035517045) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32657141270) (Tr.node (17179869184, 30333975426) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000070895) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30894971849) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30107023588) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32743 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35220889824) (Tr.node (17179869184, 31117596070) (Tr.node
    (17179869184, 30148767320) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29885896532) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586593120) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035487982) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32656977342) (Tr.node (17179869184, 30333945411) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29999979706) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30893890756) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30106618563) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32756 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35218977712) (Tr.node (17179869184, 31117528619) (Tr.node
    (17179869184, 30148573930) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29884649153) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586582628) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035458931) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32656928727) (Tr.node (17179869184, 30333943042) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29999849965) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30893230619) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30106103762) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32769 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35217072541) (Tr.node (17179869184, 31117521239) (Tr.node
    (17179869184, 30148283817) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29883402215) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586512233) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035402028) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32656880203) (Tr.node (17179869184, 30333937305) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29999758833) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30892887627) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30105699079) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32782 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35215174261) (Tr.node (17179869184, 31117513869) (Tr.node
    (17179869184, 30147993864) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29882155716) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586441893) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035345151) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32656831770) (Tr.node (17179869184, 30333931571) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29999667737) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30892544963) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30105294592) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32795 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35206001234) (Tr.node (17179869184, 31117447127) (Tr.node
    (17179869184, 30147704071) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29880794398) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586431373) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035288297) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32656671888) (Tr.node (17179869184, 30333925841) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29999538179) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30891887422) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30104986810) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32808 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35204100250) (Tr.node (17179869184, 31117439850) (Tr.node
    (17179869184, 30147510963) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29879548738) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586361207) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035194422) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32656624145) (Tr.node (17179869184, 30333923502) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29999363441) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30891545161) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30104679176) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32821 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35202206068) (Tr.node (17179869184, 31117373501) (Tr.node
    (17179869184, 30147317962) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29878413526) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586350678) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035054333) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32656465780) (Tr.node (17179869184, 30333893822) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29999188770) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30891415846) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30104275374) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32834 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35200318638) (Tr.node (17179869184, 31117307235) (Tr.node
    (17179869184, 30147125066) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29877278714) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586340158) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30034914304) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32656307711) (Tr.node (17179869184, 30333864161) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29999014166) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30891286653) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30103871767) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32847 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35191380678) (Tr.node (17179869184, 31116948674) (Tr.node
    (17179869184, 30147009067) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29876249078) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586329645) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30034718944) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32655287570) (Tr.node (17179869184, 30333861811) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29998884760) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30890945871) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30103359151) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32860 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35170275862) (Tr.node (17179869184, 31116066353) (Tr.node
    (17179869184, 30146893132) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29875219804) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586259890) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30034579014) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32652662568) (Tr.node (17179869184, 30333832216) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29998793767) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30890605414) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30102955884) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32873 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35131996631) (Tr.node (17179869184, 31115708181) (Tr.node
    (17179869184, 30146834534) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29874086265) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586249368) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30034439143) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32650042432) (Tr.node (17179869184, 30333829860) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29998664477) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30889954046) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30102552811) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32886 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35093851950) (Tr.node (17179869184, 31115350458) (Tr.node
    (17179869184, 30146775969) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29872953124) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586238854) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30034299333) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32647427143) (Tr.node (17179869184, 30333827507) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29998535237) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30889303298) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30102149931) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32899 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35033795181) (Tr.node (17179869184, 31115283506) (Tr.node
    (17179869184, 30146755299) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29871924864) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586235425) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30034205615) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32646407725) (Tr.node (17179869184, 30333821925) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29998361064) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30888653167) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30101638470) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32912 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34947079704) (Tr.node (17179869184, 31114927186) (Tr.node
    (17179869184, 30146753215) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29870996324) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586187279) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30034148773) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32643805683) (Tr.node (17179869184, 30333816347) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29998135310) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30887594671) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30101005609) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32925 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34887356024) (Tr.node (17179869184, 31114054355) (Tr.node
    (17179869184, 30146732584) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29869968822) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30586042853) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30034055152) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32638902624) (Tr.node (17179869184, 30333814013) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29997961254) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30886945432) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30100373053) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32938 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34827839359) (Tr.node (17179869184, 31113182615) (Tr.node
    (17179869184, 30146711963) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29868941680) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585898538) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033961572) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32634008570) (Tr.node (17179869184, 30333811680) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29997787264) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30886296807) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30099740801) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32951 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34768528279) (Tr.node (17179869184, 31112311962) (Tr.node
    (17179869184, 30146691354) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29867810715) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585850394) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033904775) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32626114751) (Tr.node (17179869184, 30333806136) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29997658193) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30885956881) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30099230157) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32964 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34683304980) (Tr.node (17179869184, 31110703336) (Tr.node
    (17179869184, 30146633137) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29866680147) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585802288) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033875606) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32614522438) (Tr.node (17179869184, 30333803814) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29997484356) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30885617277) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30098828046) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32977 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34624319530) (Tr.node (17179869184, 31108134659) (Tr.node
    (17179869184, 30146574951) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29865440912) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585798773) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033864932) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32606651331) (Tr.node (17179869184, 30333774683) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29997355368) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30885486848) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30098521432) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch32990 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34565535739) (Tr.node (17179869184, 31105569175) (Tr.node
    (17179869184, 30146516797) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29864202112) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585795261) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033854263) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32598794574) (Tr.node (17179869184, 30333745571) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29997226430) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30885356543) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30098214965) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33003 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34481375321) (Tr.node (17179869184, 31103964435) (Tr.node
    (17179869184, 30146496187) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29862963746) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585785189) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033852972) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32590952115) (Tr.node (17179869184, 30333716477) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29997097542) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30885018383) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097990919) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33016 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34397500677) (Tr.node (17179869184, 31103094534) (Tr.node
    (17179869184, 30146494063) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29861834650) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585717726) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033842318) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32583123902) (Tr.node (17179869184, 30333714139) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29997006741) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30884680542) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097836351) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33029 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34339156900) (Tr.node (17179869184, 31101494812) (Tr.node
    (17179869184, 30146473491) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29860809707) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585707646) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033841027) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32571665895) (Tr.node (17179869184, 30333711802) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29996877967) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30884038858) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097738353) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33042 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34281009897) (Tr.node (17179869184, 31099897069) (Tr.node
    (17179869184, 30146452930) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29859785122) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585697573) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033839736) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32560228626) (Tr.node (17179869184, 30333709466) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29996749244) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30883397777) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097640403) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33055 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34223058347) (Tr.node (17179869184, 31099028862) (Tr.node
    (17179869184, 30146395063) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29858657286) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585694145) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033838759) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32544505313) (Tr.node (17179869184, 30333704065) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29996620569) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30882357859) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097586114) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33068 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34185628575) (Tr.node (17179869184, 31098161726) (Tr.node
    (17179869184, 30146281078) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29857633383) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585684112) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033837471) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32523834505) (Tr.node (17179869184, 30333701740) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29996447414) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30880824122) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097488281) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33081 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34164160668) (Tr.node (17179869184, 31097801257) (Tr.node
    (17179869184, 30146223248) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29856708323) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585674086) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033836497) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32508159466) (Tr.node (17179869184, 30333672914) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29996223229) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30879785734) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097434027) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33094 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34142764203) (Tr.node (17179869184, 31097441232) (Tr.node
    (17179869184, 30146165449) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29855783586) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585664067) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033835523) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32492512595) (Tr.node (17179869184, 30333644106) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29995999129) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30878748318) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097379798) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33107 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34132789985) (Tr.node (17179869184, 31096578801) (Tr.node
    (17179869184, 30146144869) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29854760827) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585654057) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033834549) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32481142545) (Tr.node (17179869184, 30333559414) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29995717511) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30877219895) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097356344) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33120 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34129898425) (Tr.node (17179869184, 31096219176) (Tr.node
    (17179869184, 30146142696) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29853738425) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585587496) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033833576) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32469792853) (Tr.node (17179869184, 30333389540) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29995371862) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30875106814) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097350942) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33133 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34129834759) (Tr.node (17179869184, 31095359607) (Tr.node
    (17179869184, 30146140183) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29852814591) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585577477) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033823950) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32454246221) (Tr.node (17179869184, 30333105298) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29995090436) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30872995704) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097327522) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33146 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34129771302) (Tr.node (17179869184, 31094501092) (Tr.node
    (17179869184, 30146137671) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29851891078) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585567465) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033814328) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32438727327) (Tr.node (17179869184, 30332821236) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29994809118) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30870886563) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097304114) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33159 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34128379716) (Tr.node (17179869184, 31092932085) (Tr.node
    (17179869184, 30146116158) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29850869817) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585501177) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033813352) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32427424472) (Tr.node (17179869184, 30332651557) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29994585344) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30869362333) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097280716) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33172 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34126992671) (Tr.node (17179869184, 31090442499) (Tr.node
    (17179869184, 30146113644) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29849946916) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585329257) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033803744) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32411968779) (Tr.node (17179869184, 30332367934) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29994361656) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30867257704) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097226749) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33185 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34126934406) (Tr.node (17179869184, 31087955951) (Tr.node
    (17179869184, 30146092170) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29849117331) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30585157466) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033776601) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32400699222) (Tr.node (17179869184, 30332084490) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29994080708) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30865155031) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097203362) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33198 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34126876329) (Tr.node (17179869184, 31085472433) (Tr.node
    (17179869184, 30146070707) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29848288036) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30584985804) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033749470) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32389449628) (Tr.node (17179869184, 30331801223) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29993799867) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30863054312) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097179986) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33211 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34125524077) (Tr.node (17179869184, 31083908093) (Tr.node
    (17179869184, 30146049256) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29847546965) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30584659877) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033695949) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32374091743) (Tr.node (17179869184, 30331631785) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29993576394) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30861534255) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097126131) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33224 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34125468526) (Tr.node (17179869184, 31083049979) (Tr.node
    (17179869184, 30146046732) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29846889101) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30584488376) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033642450) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32354005313) (Tr.node (17179869184, 30331546997) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29993295792) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30860015607) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097029304) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33237 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34122827026) (Tr.node (17179869184, 31082686683) (Tr.node
    (17179869184, 30146044628) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29846231466) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30584422023) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033615334) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32333954277) (Tr.node (17179869184, 30331517794) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29992951614) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30858982221) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30096877051) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33250 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34120193979) (Tr.node (17179869184, 31082323828) (Tr.node
    (17179869184, 30146042525) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29845574060) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30584355719) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033588230) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32313938511) (Tr.node (17179869184, 30331488609) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29992607568) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30857949792) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30096724870) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33251 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch31586 tailBranch33250

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33263 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34111213540) (Tr.node (17179869184, 31081961413) (Tr.node
    (17179869184, 30146040423) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29844916883) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30584184795) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033578606) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32298665227) (Tr.node (17179869184, 30331459443) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29992327241) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30857308183) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30096504910) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33264 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch31599 tailBranch33263

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33276 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34108583058) (Tr.node (17179869184, 31081882810) (Tr.node
    (17179869184, 30146038322) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29844177219) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30584118531) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033577606) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32278728426) (Tr.node (17179869184, 30331456856) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29991983484) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30856964410) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30096285055) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33277 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch31612 tailBranch33276

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33289 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34105960913) (Tr.node (17179869184, 31081881169) (Tr.node
    (17179869184, 30146035825) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29843437813) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30583947958) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033576396) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32263500940) (Tr.node (17179869184, 30331427752) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29991639857) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30856620954) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30096065304) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33290 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch31625 tailBranch33289

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33302 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34103347053) (Tr.node (17179869184, 31081879530) (Tr.node
    (17179869184, 30146033330) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29842698664) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30583777513) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033575186) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32248300052) (Tr.node (17179869184, 30331398666) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29991296362) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30856277815) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095845657) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33303 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch31638 tailBranch33302

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33315 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34094556443) (Tr.node (17179869184, 31081749929) (Tr.node
    (17179869184, 30146012138) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29841872338) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30583607195) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033574190) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32228484883) (Tr.node (17179869184, 30331314555) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29991016394) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30855639516) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095693720) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33316 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch31651 tailBranch33315

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33328 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34076027069) (Tr.node (17179869184, 31081289229) (Tr.node
    (17179869184, 30145990957) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29841133673) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30583540949) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033573195) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32213329380) (Tr.node (17179869184, 30331146993) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29990673186) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30854615982) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095597004) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33329 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch31664 tailBranch33328

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33341 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34067266596) (Tr.node (17179869184, 31081159664) (Tr.node
    (17179869184, 30145988455) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29840307953) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30583370980) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033572201) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32198200211) (Tr.node (17179869184, 30330867663) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29990260361) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30853117635) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095543057) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56167791775)`. -/
def tailBranch33342 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56167791775) tailBranch31677 tailBranch33341

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33354 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34058533458) (Tr.node (17179869184, 31081030254) (Tr.node
    (17179869184, 30145985955) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29839482519) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30583201137) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033571207) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32183097286) (Tr.node (17179869184, 30330588507) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29989847692) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30851620665) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095489135) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55937245030)`. -/
def tailBranch33355 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55937245030) tailBranch31690 tailBranch33354

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33367 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34055892693) (Tr.node (17179869184, 31080901000) (Tr.node
    (17179869184, 30145964838) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29838744564) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30582880091) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033570007) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32171990666) (Tr.node (17179869184, 30330169553) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29989435181) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30850125069) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095465537) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55062831137)`. -/
def tailBranch33368 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55062831137) tailBranch31703 tailBranch33367

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33380 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34047237914) (Tr.node (17179869184, 31080444055) (Tr.node
    (17179869184, 30145906985) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29837919735) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30582360442) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033559857) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32160903245) (Tr.node (17179869184, 30329750861) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29989092420) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30848067728) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095459898) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54832648480)`. -/
def tailBranch33381 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54832648480) tailBranch31716 tailBranch33380

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33393 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34044600244) (Tr.node (17179869184, 31080314837) (Tr.node
    (17179869184, 30145849164) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29837095191) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30581594997) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033558656) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32145893210) (Tr.node (17179869184, 30329472071) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29988680251) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30845360541) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095454261) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54831211280)`. -/
def tailBranch33394 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54831211280) tailBranch31729 tailBranch33393

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33406 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34041970703) (Tr.node (17179869184, 31080185775) (Tr.node
    (17179869184, 30145791373) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29836270933) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30580830120) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033557456) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32130909033) (Tr.node (17179869184, 30329193454) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29988268238) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30842655831) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095448627) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54829795061)`. -/
def tailBranch33407 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54829795061) tailBranch31742 tailBranch33406

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33419 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34039349240) (Tr.node (17179869184, 31080056866) (Tr.node
    (17179869184, 30145770257) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29835533913) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30579772920) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033556473) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32111441859) (Tr.node (17179869184, 30328775736) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29987780541) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30839215049) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095425107) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54621143406)`. -/
def tailBranch33420 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54621143406) tailBranch31755 tailBranch33419

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33432 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34039245923) (Tr.node (17179869184, 31080054893) (Tr.node
    (17179869184, 30145749153) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29834879197) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30578716502) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033555276) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32096501904) (Tr.node (17179869184, 30328191071) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29987368815) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30836514648) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095419473) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54619290608)`. -/
def tailBranch33433 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54619290608) tailBranch31768 tailBranch33432

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33445 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34038308297) (Tr.node (17179869184, 31079926560) (Tr.node
    (17179869184, 30145728059) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29834142717) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30577321613) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033554079) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32077109655) (Tr.node (17179869184, 30327411721) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29986881518) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30833080861) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095395987) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54490319955)`. -/
def tailBranch33446 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54490319955) tailBranch31781 tailBranch33445

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33458 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34037373526) (Tr.node (17179869184, 31079798379) (Tr.node
    (17179869184, 30145706977) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29833406491) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30575927756) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033552883) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32057750584) (Tr.node (17179869184, 30326632854) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29986394407) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30829650206) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095372513) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54363128265)`. -/
def tailBranch33459 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54363128265) tailBranch31794 tailBranch33458

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33471 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34032342995) (Tr.node (17179869184, 31079670351) (Tr.node
    (17179869184, 30145649439) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29832670521) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30574873213) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033551907) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32038424577) (Tr.node (17179869184, 30325631950) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29985983094) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30825401281) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095366875) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53815961573)`. -/
def tailBranch33472 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53815961573) tailBranch31807 tailBranch33471

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33484 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34020014428) (Tr.node (17179869184, 31079668288) (Tr.node
    (17179869184, 30145628365) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29831934805) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30573481681) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033542493) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    32014119823) (Tr.node (17179869184, 30324853922) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29985641123) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30821156224) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095343434) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53688516837)`. -/
def tailBranch33485 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53688516837) tailBranch31820 tailBranch33484

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33497 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34014997076) (Tr.node (17179869184, 31079597417) (Tr.node
    (17179869184, 30145625808) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29831199343) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30571707111) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033516005) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31994851574) (Tr.node (17179869184, 30324076376) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29985362051) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30817733517) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095290047) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53562760162)`. -/
def tailBranch33498 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53562760162) tailBranch31833 tailBranch33497

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33510 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34009994814) (Tr.node (17179869184, 31079526630) (Tr.node
    (17179869184, 30145623252) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29830464136) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30569933848) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033489529) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31975616067) (Tr.node (17179869184, 30323299312) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29985083085) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30814313920) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095236686) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438647411)`. -/
def tailBranch33511 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438647411) tailBranch31846 tailBranch33510

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33523 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34005007551) (Tr.node (17179869184, 31079455926) (Tr.node
    (17179869184, 30145621328) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29829810840) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30567732354) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033437389) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31951452875) (Tr.node (17179869184, 30322301328) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29984804225) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30811625680) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095183350) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438612564)`. -/
def tailBranch33524 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438612564) tailBranch31859 tailBranch33523

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33536 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33992905298) (Tr.node (17179869184, 31079385306) (Tr.node
    (17179869184, 30145618780) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29829234566) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30565961404) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033351004) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31932274605) (Tr.node (17179869184, 30321055145) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29984462847) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30808212986) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095088046) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53320795053)`. -/
def tailBranch33537 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53320795053) tailBranch31872 tailBranch33536

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33549 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33970655140) (Tr.node (17179869184, 31079314770) (Tr.node
    (17179869184, 30145616862) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29828581748) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30564191756) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033221815) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31908201944) (Tr.node (17179869184, 30319533588) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29984184176) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30803991057) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094938737) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52853490187)`. -/
def tailBranch33550 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52853490187) tailBranch31885 tailBranch33549

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33562 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33948471104) (Tr.node (17179869184, 31079244316) (Tr.node
    (17179869184, 30145614945) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29827929155) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30562423409) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033092679) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31884169911) (Tr.node (17179869184, 30318012972) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29983905610) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30799772950) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094789498) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52391990500)`. -/
def tailBranch33563 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52391990500) tailBranch31898 tailBranch33562

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33575 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33936425413) (Tr.node (17179869184, 31078915306) (Tr.node
    (17179869184, 30145595935) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29827195361) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30561037183) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30032963598) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31865072966) (Tr.node (17179869184, 30316493296) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29983564670) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30794662946) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094694284) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51936153529)`. -/
def tailBranch33576 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51936153529) tailBranch31911 tailBranch33575

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33588 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33924415307) (Tr.node (17179869184, 31078586684) (Tr.node
    (17179869184, 30145594015) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29826461821) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30559986162) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30032877310) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31846008144) (Tr.node (17179869184, 30315249707) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29983155113) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30788577417) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094545213) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51815659838)`. -/
def tailBranch33589 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51815659838) tailBranch31924 tailBranch33588

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33601 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33902495230) (Tr.node (17179869184, 31077812014) (Tr.node
    (17179869184, 30145592097) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29825809849) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30558602232) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30032748356) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31831283967) (Tr.node (17179869184, 30313732086) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29982670712) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30782497383) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094450065) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51375901540)`. -/
def tailBranch33602 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51375901540) tailBranch31937 tailBranch33601

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33614 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33880639530) (Tr.node (17179869184, 31077038254) (Tr.node
    (17179869184, 30145590180) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29825158102) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30557219315) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30032619457) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31816584474) (Tr.node (17179869184, 30312215402) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29982186494) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30776422834) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094354962) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50941347603)`. -/
def tailBranch33615 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50941347603) tailBranch31950 tailBranch33614

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33627 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33846078427) (Tr.node (17179869184, 31076709962) (Tr.node
    (17179869184, 30145571251) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29824583013) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30555458918) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30032439442) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31797630679) (Tr.node (17179869184, 30310398190) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29981702458) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30769293482) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094259904) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50819982877)`. -/
def tailBranch33628 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50819982877) tailBranch31963 tailBranch33627

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33640 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33811618233) (Tr.node (17179869184, 31076638665) (Tr.node
    (17179869184, 30145517762) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29824079742) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30553276197) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30032199848) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31782973620) (Tr.node (17179869184, 30308883198) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29981218606) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30763228957) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094206608) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50817983282)`. -/
def tailBranch33641 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50817983282) tailBranch31976 tailBranch33640

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33653 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33777258359) (Tr.node (17179869184, 31076567450) (Tr.node
    (17179869184, 30145412220) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29823505075) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30551518082) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30032019961) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31772050188) (Tr.node (17179869184, 30307642637) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29980809714) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30758141499) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094183053) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50754478517)`. -/
def tailBranch33654 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50754478517) tailBranch31989 tailBranch33653

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33666 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33742998224) (Tr.node (17179869184, 31076496319) (Tr.node
    (17179869184, 30145306734) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29822930606) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30549761251) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30031840148) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31761144947) (Tr.node (17179869184, 30306402839) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29980400977) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30753058615) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094159509) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50691691336)`. -/
def tailBranch33667 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50691691336) tailBranch32002 tailBranch33666

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33679 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33721329082) (Tr.node (17179869184, 31076494916) (Tr.node
    (17179869184, 30145201303) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29822280116) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30548005703) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30031600908) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31753405657) (Tr.node (17179869184, 30305163805) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29979917731) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30747012248) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094153705) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50690294537)`. -/
def tailBranch33680 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50690294537) tailBranch32015 tailBranch33679

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33692 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33687306763) (Tr.node (17179869184, 31076424139) (Tr.node
    (17179869184, 30145147859) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29821706017) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30546627289) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30031361768) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31748282981) (Tr.node (17179869184, 30303653067) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29979434668) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30741937654) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094130194) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50688913173)`. -/
def tailBranch33693 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50688913173) tailBranch32028 tailBranch33692

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33705 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33665730679) (Tr.node (17179869184, 31076422765) (Tr.node
    (17179869184, 30145128881) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29821132116) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30544874592) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30031182135) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31743168793) (Tr.node (17179869184, 30301844097) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29978870988) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30737748243) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094124390) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50631215612)`. -/
def tailBranch33706 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50631215612) tailBranch32041 tailBranch33705

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33718 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33644216506) (Tr.node (17179869184, 31076421392) (Tr.node
    (17179869184, 30145109913) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29820558412) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30543123171) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30031002576) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31738063066) (Tr.node (17179869184, 30300036239) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29978307520) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30733562585) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094118589) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50574141820)`. -/
def tailBranch33719 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50574141820) tailBranch32054 tailBranch33718

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33731 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33632228599) (Tr.node (17179869184, 31076306525) (Tr.node
    (17179869184, 30145056600) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29819908897) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30541747255) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30030763788) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31732965770) (Tr.node (17179869184, 30298229489) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29977657351) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30728503263) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094118588) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50318197363)`. -/
def tailBranch33732 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50318197363) tailBranch32067 tailBranch33731

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33744 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33620274894) (Tr.node (17179869184, 31076305129) (Tr.node
    (17179869184, 30144951642) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29819335562) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30540701143) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30030457403) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31729921989) (Tr.node (17179869184, 30296098890) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29976914352) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30722489317) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094118587) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 49729520818)`. -/
def tailBranch33745 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 49729520818) tailBranch32080 tailBranch33744

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33757 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33608355197) (Tr.node (17179869184, 31076190764) (Tr.node
    (17179869184, 30144777795) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29818833608) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30539655792) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30030075072) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31728401067) (Tr.node (17179869184, 30294294165) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29976171634) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30717438214) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094112542) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 48682784597)`. -/
def tailBranch33758 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 48682784597) tailBranch32093 tailBranch33757

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33770 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33596469314) (Tr.node (17179869184, 31076076530) (Tr.node
    (17179869184, 30144604040) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29818331828) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30538611201) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30029692901) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31726882645) (Tr.node (17179869184, 30292490545) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29975429194) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30712391619) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094106500) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47646895579)`. -/
def tailBranch33771 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47646895579) tailBranch32106 tailBranch33770

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33783 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33591210641) (Tr.node (17179869184, 31076075088) (Tr.node
    (17179869184, 30144344304) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29817896596) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30537567368) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30029310889) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31726358774) (Tr.node (17179869184, 30290985061) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29974779903) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30708220907) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094106499) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47068293000)`. -/
def tailBranch33784 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47068293000) tailBranch32119 tailBranch33783

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33796 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33589898982) (Tr.node (17179869184, 31076006797) (Tr.node
    (17179869184, 30144084705) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29817395183) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30536806652) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30029004924) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31726311684) (Tr.node (17179869184, 30289183838) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29974217455) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30704841319) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094100468) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 46495564660)`. -/
def tailBranch33797 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 46495564660) tailBranch32132 tailBranch33796

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33809 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33584684609) (Tr.node (17179869184, 31075938584) (Tr.node
    (17179869184, 30143911144) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29816822957) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30535764553) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30028699086) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31725790721) (Tr.node (17179869184, 30287060783) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29973735560) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30700678768) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094100467) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45928592482)`. -/
def tailBranch33810 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45928592482) tailBranch32145 tailBranch33809

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33822 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33579484863) (Tr.node (17179869184, 31075870450) (Tr.node
    (17179869184, 30143737674) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29816250927) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30534723209) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30028393375) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31725270609) (Tr.node (17179869184, 30284939026) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29973253847) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30696519919) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094100466) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45367261911)`. -/
def tailBranch33823 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45367261911) tailBranch32158 tailBranch33822

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33835 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33578169645) (Tr.node (17179869184, 31075558401) (Tr.node
    (17179869184, 30143632850) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29815603515) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30533963769) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30028012098) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31725223034) (Tr.node (17179869184, 30282469874) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29972692096) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30692364764) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094094749) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45108774239)`. -/
def tailBranch33836 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45108774239) tailBranch32171 tailBranch33835

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33848 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33573013236) (Tr.node (17179869184, 31074826490) (Tr.node
    (17179869184, 30143579427) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29815031852) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30532924150) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30027546990) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31724705792) (Tr.node (17179869184, 30280002230) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29972130556) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30688995197) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094089034) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45034626924)`. -/
def tailBranch33849 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45034626924) tailBranch32184 tailBranch33848

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33861 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33571698165) (Tr.node (17179869184, 31073499982) (Tr.node
    (17179869184, 30143560218) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29814384910) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30531560952) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30027165996) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31724658016) (Tr.node (17179869184, 30277883946) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29971649327) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30685628619) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094083322) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45032967219)`. -/
def tailBranch33862 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45032967219) tailBranch32197 tailBranch33861

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33874 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33570386742) (Tr.node (17179869184, 31072174994) (Tr.node
    (17179869184, 30143541018) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29813738189) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30530198738) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30026785161) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31724610319) (Tr.node (17179869184, 30275766953) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29971168279) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30682265024) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094077612) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45031323397)`. -/
def tailBranch33875 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45031323397) tailBranch32210 tailBranch33874

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33887 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33569078946) (Tr.node (17179869184, 31070851523) (Tr.node
    (17179869184, 30143538884) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29813167063) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30528470277) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30026320705) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31724532263) (Tr.node (17179869184, 30273971907) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29970761240) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30678126765) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094077612) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44997704789)`. -/
def tailBranch33888 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44997704789) tailBranch32223 tailBranch33887

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33900 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33564021128) (Tr.node (17179869184, 31070121223) (Tr.node
    (17179869184, 30143519718) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29812520811) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30526743062) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30025764416) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31723930770) (Tr.node (17179869184, 30272471924) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29970421984) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30673135217) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094071663) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44996256144)`. -/
def tailBranch33901 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44996256144) tailBranch32236 tailBranch33900

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33913 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33558977224) (Tr.node (17179869184, 31069391757) (Tr.node
    (17179869184, 30143500563) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29811950051) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30524607275) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30025108102) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31722317537) (Tr.node (17179869184, 30271240218) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29970144297) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30667212179) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094071663) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44964004112)`. -/
def tailBranch33914 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44964004112) tailBranch32249 tailBranch33913

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33926 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33553947157) (Tr.node (17179869184, 31068663123) (Tr.node
    (17179869184, 30143481417) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29811379486) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30522473026) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30024452060) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31720706904) (Tr.node (17179869184, 30270009261) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29969866714) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30661294371) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094071662) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44932049338)`. -/
def tailBranch33927 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44932049338) tailBranch32262 tailBranch33926

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33939 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33542837956) (Tr.node (17179869184, 31068350151) (Tr.node
    (17179869184, 30143428348) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29810809116) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30519888217) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30023896383) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31719098863) (Tr.node (17179869184, 30268512353) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29969527887) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30656314456) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094065992) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44780367088)`. -/
def tailBranch33940 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44780367088) tailBranch32275 tailBranch33939

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33952 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33537821986) (Tr.node (17179869184, 31067623746) (Tr.node
    (17179869184, 30143324489) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29810309409) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30517756728) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30023240928) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31718497546) (Tr.node (17179869184, 30267282737) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29969121769) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30651338930) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094065992) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44424736831)`. -/
def tailBranch33953 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44424736831) tailBranch32288 tailBranch33952

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33965 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33536494485) (Tr.node (17179869184, 31066313905) (Tr.node
    (17179869184, 30143271454) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29809739453) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30515175975) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30022685672) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31718416670) (Tr.node (17179869184, 30266053867) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29968783172) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30647217520) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094060333) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44274327414)`. -/
def tailBranch33966 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44274327414) tailBranch32301 tailBranch33965

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33978 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33535170587) (Tr.node (17179869184, 31065005551) (Tr.node
    (17179869184, 30143218446) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29809169693) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30512597074) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30022130645) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31718335924) (Tr.node (17179869184, 30264825743) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29968444701) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30643099737) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094054676) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44125254987)`. -/
def tailBranch33979 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44125254987) tailBranch32314 tailBranch33978

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch33991 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33533850271) (Tr.node (17179869184, 31064280489) (Tr.node
    (17179869184, 30143114813) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29808670450) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30509527437) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30021476089) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31718255307) (Tr.node (17179869184, 30263837800) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29968106357) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30639753085) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094054676) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43783261201)`. -/
def tailBranch33992 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43783261201) tailBranch32327 tailBranch33991

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34004 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33533844459) (Tr.node (17179869184, 31063556248) (Tr.node
    (17179869184, 30143061838) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29808101103) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30506951898) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30020921482) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31718214012) (Tr.node (17179869184, 30262850455) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29967829266) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30637096546) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094048803) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43174824277)`. -/
def tailBranch34005 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43174824277) tailBranch32340 tailBranch34004

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34017 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33532537852) (Tr.node (17179869184, 31063242811) (Tr.node
    (17179869184, 30142958345) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29807602178) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30504378204) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30020458475) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31718134091) (Tr.node (17179869184, 30262076688) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29967552279) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30635049519) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094025564) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42836764224)`. -/
def tailBranch34018 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42836764224) tailBranch32353 tailBranch34017

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34030 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33531234753) (Tr.node (17179869184, 31062929728) (Tr.node
    (17179869184, 30142854906) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29807103424) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30501806354) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30019995659) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31718054298) (Tr.node (17179869184, 30261303390) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29967275395) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30633004288) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094002335) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42501606009)`. -/
def tailBranch34031 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42501606009) tailBranch32366 tailBranch34030

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34043 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33531228088) (Tr.node (17179869184, 31062857087) (Tr.node
    (17179869184, 30142801971) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29806670357) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30498746603) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30019533035) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31718013822) (Tr.node (17179869184, 30260318109) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29967053534) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30631487499) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093996460) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42169300240)`. -/
def tailBranch34044 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42169300240) tailBranch32379 tailBranch34043

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34056 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33530282143) (Tr.node (17179869184, 31062545076) (Tr.node
    (17179869184, 30142698671) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29806237437) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30496178095) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30018979462) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31717973411) (Tr.node (17179869184, 30259545625) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29966880573) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30630419601) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093990588) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42020150900)`. -/
def tailBranch34057 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42020150900) tailBranch32392 tailBranch34056

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34069 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33529338717) (Tr.node (17179869184, 31062472424) (Tr.node
    (17179869184, 30142595424) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29805865488) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30494057263) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30018326868) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31717894856) (Tr.node (17179869184, 30258959871) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29966750402) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30629352638) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093990587) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41980504147)`. -/
def tailBranch34070 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41980504147) tailBranch32405 tailBranch34069

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34082 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33528397797) (Tr.node (17179869184, 31062399853) (Tr.node
    (17179869184, 30142492232) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29805493666) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30491937945) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30017674544) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31717816426) (Tr.node (17179869184, 30258374470) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29966620279) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30628286606) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093990586) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41941186417)`. -/
def tailBranch34083 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41941186417) tailBranch32418 tailBranch34082

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58506425063)`. -/
def tailBranch34084 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58506425063) tailBranch34083 tailBranch33251

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34095 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33528392490) (Tr.node (17179869184, 31062089617) (Tr.node
    (17179869184, 30142322222) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29805061231) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30489375601) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30017022489) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31717776812) (Tr.node (17179869184, 30257603624) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29966447545) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30627589108) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093990585) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41902192292)`. -/
def tailBranch34096 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41902192292) tailBranch32431 tailBranch34095

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58248709796)`. -/
def tailBranch34097 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58248709796) tailBranch34096 tailBranch33264

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34108 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33528387197) (Tr.node (17179869184, 31062017036) (Tr.node
    (17179869184, 30142219107) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29804563656) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30486328936) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30016469710) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31717319015) (Tr.node (17179869184, 30257018825) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29966274876) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30626525290) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093985039) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41901868767)`. -/
def tailBranch34109 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41901868767) tailBranch32444 tailBranch34108

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 57152162210)`. -/
def tailBranch34110 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 57152162210) tailBranch34109 tailBranch33277

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34121 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33527464277) (Tr.node (17179869184, 31061944535) (Tr.node
    (17179869184, 30142166206) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29803996421) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30482756833) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30016007943) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31715990344) (Tr.node (17179869184, 30256249027) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29966144869) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30625828721) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093962577) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41876718170)`. -/
def tailBranch34122 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41876718170) tailBranch32457 tailBranch34121

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56893903635)`. -/
def tailBranch34123 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56893903635) tailBranch34122 tailBranch33290

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34134 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33526543783) (Tr.node (17179869184, 31061872116) (Tr.node
    (17179869184, 30142113333) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29803429379) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30479187272) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30015546366) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31714663761) (Tr.node (17179869184, 30255479693) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29966014911) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30625132759) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093940125) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41851769587)`. -/
def tailBranch34135 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41851769587) tailBranch32470 tailBranch34134

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639913992)`. -/
def tailBranch34136 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639913992) tailBranch34135 tailBranch33303

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34147 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33526539287) (Tr.node (17179869184, 31061564339) (Tr.node
    (17179869184, 30142060487) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29802932266) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30475052154) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30015167488) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31713339258) (Tr.node (17179869184, 30254895742) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965921520) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30624725672) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093889449) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41827019801)`. -/
def tailBranch34148 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41827019801) tailBranch32483 tailBranch34147

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639893876)`. -/
def tailBranch34149 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639893876) tailBranch34148 tailBranch33316

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34160 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 33525355174) (Tr.node (17179869184, 31061491910) (Tr.node
    (17179869184, 30141957679) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29802500438) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30471487280) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30014788766) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    31712881308) (Tr.node (17179869184, 30254127453) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29965858650) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30624318938) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093799257) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802465666)`. -/
def tailBranch34161 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802465666) tailBranch32496 tailBranch34160

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56401969326)`. -/
def tailBranch34162 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56401969326) tailBranch34161 tailBranch33329

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802317817)`. -/
def tailBranch34173 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802317817) (Tr.node (17179869184, 33525350338) (Tr.node (17179869184,
    31061185174) (Tr.node (17179869184, 30141904866) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29802068757) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30468449644) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30014327829) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31712424074) (Tr.node (17179869184, 30253149844) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965820264) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30623625355) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30093709107) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34174 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34173 tailBranch32509

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34175 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch33342 tailBranch34174

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802171118)`. -/
def tailBranch34186 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802171118) (Tr.node (17179869184, 33525345514) (Tr.node (17179869184,
    31060878780) (Tr.node (17179869184, 30141852081) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29801637222) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30465414163) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30013867082) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31711967553) (Tr.node (17179869184, 30252172824) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965781892) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30622932374) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30093618997) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34187 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34186 tailBranch32522

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34188 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch33355 tailBranch34187

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41778980782)`. -/
def tailBranch34199 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41778980782) (Tr.node (17179869184, 33524462047) (Tr.node (17179869184,
    31060806251) (Tr.node (17179869184, 30141832736) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29801140852) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30462862419) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30013488763) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31711925444) (Tr.node (17179869184, 30251196389) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965761972) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30621877805) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30093478211) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34200 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34199 tailBranch32535

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34201 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch33368 tailBranch34200

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41778865018)`. -/
def tailBranch34212 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41778865018) (Tr.node (17179869184, 33524457603) (Tr.node (17179869184,
    31060500888) (Tr.node (17179869184, 30141813401) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29800575160) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30459831599) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30013184696) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31711855860) (Tr.node (17179869184, 30250220541) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965754501) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30621185744) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30093337490) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34213 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34212 tailBranch32548

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34214 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch33381 tailBranch34213

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41749513580)`. -/
def tailBranch34225 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41749513580) (Tr.node (17179869184, 33524453171) (Tr.node (17179869184,
    31059803242) (Tr.node (17179869184, 30141811044) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29800079104) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30456281281) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30012946727) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31711321027) (Tr.node (17179869184, 30249011350) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965747033) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30620779695) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30093247463) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34226 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34225 tailBranch32561

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34227 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch33394 tailBranch34226

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41720383665)`. -/
def tailBranch34238 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41720383665) (Tr.node (17179869184, 33524448750) (Tr.node (17179869184,
    31059106370) (Tr.node (17179869184, 30141808687) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29799583217) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30452733477) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30012708856) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31710787025) (Tr.node (17179869184, 30247802883) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965739567) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30620373998) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30093157478) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34239 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34238 tailBranch32574

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34240 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch33407 tailBranch34239

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41720213760)`. -/
def tailBranch34251 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41720213760) (Tr.node (17179869184, 33523588741) (Tr.node (17179869184,
    31057860139) (Tr.node (17179869184, 30141806333) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29799152308) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30449188182) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30012405220) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31709357193) (Tr.node (17179869184, 30246336724) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965738556) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30620177882) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30093017002) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34252 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34251 tailBranch32587

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34253 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch33420 tailBranch34252

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41699975431)`. -/
def tailBranch34264 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41699975431) (Tr.node (17179869184, 33523584673) (Tr.node (17179869184,
    31057164290) (Tr.node (17179869184, 30141803979) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29798721544) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30446164872) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30012027869) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31706603859) (Tr.node (17179869184, 30244588341) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965738038) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30619773097) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30092814897) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34265 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34264 tailBranch32600

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34266 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch33433 tailBranch34265

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41679886464)`. -/
def tailBranch34277 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41679886464) (Tr.node (17179869184, 33522482480) (Tr.node (17179869184,
    31056858892) (Tr.node (17179869184, 30141802242) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29798351119) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30442624968) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30011650671) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31702103325) (Tr.node (17179869184, 30243123774) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965737520) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30619577172) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30092540059) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34278 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34277 tailBranch32613

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34279 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch33446 tailBranch34278

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41659944670)`. -/
def tailBranch34290 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41659944670) (Tr.node (17179869184, 33521383094) (Tr.node (17179869184,
    31056553832) (Tr.node (17179869184, 30141800506) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29797980818) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30439087563) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30011273629) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31697609731) (Tr.node (17179869184, 30241660084) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965737002) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30619381415) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30092265347) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34291 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34290 tailBranch32626

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34292 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch33459 tailBranch34291

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41659854772)`. -/
def tailBranch34303 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41659854772) (Tr.node (17179869184, 33517279116) (Tr.node (17179869184,
    31055861322) (Tr.node (17179869184, 30141783162) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29797550535) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30434994455) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30010815074) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31694864391) (Tr.node (17179869184, 30240454494) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965731040) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30619185827) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30092063458) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34304 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34303 tailBranch32639

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34305 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch33472 tailBranch34304

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41634890113)`. -/
def tailBranch34316 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41634890113) (Tr.node (17179869184, 33508290021) (Tr.node (17179869184,
    31055556593) (Tr.node (17179869184, 30141781424) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29797055813) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30430305992) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30010438308) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31692123272) (Tr.node (17179869184, 30239249625) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965713711) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30618783069) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30091789033) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34317 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34316 tailBranch32652

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34318 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch33485 tailBranch34317

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41542236021)`. -/
def tailBranch34329 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41542236021) (Tr.node (17179869184, 33492563925) (Tr.node (17179869184,
    31055482342) (Tr.node (17179869184, 30141779099) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29796492207) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30426218245) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30010135247) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31687656353) (Tr.node (17179869184, 30238045474) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965679107) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30618099667) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30091514733) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34330 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34329 tailBranch32665

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34331 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch33498 tailBranch34330

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41450241394)`. -/
def tailBranch34342 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41450241394) (Tr.node (17179869184, 33476877491) (Tr.node (17179869184,
    31055408174) (Tr.node (17179869184, 30141776775) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29795928791) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30422133375) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30009832310) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31683196280) (Tr.node (17179869184, 30236842042) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965644516) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30617416852) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30091240558) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34343 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34342 tailBranch32678

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34344 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch33511 tailBranch34343

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41425154676)`. -/
def tailBranch34355 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41425154676) (Tr.node (17179869184, 33467927060) (Tr.node (17179869184,
    31055334086) (Tr.node (17179869184, 30141757743) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29795292103) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30418051379) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30009456070) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31676605189) (Tr.node (17179869184, 30235383356) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965627196) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30617014712) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30090882975) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34356 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34355 tailBranch32691

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34357 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch33524 tailBranch34356

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41424914378)`. -/
def tailBranch34368 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41424914378) (Tr.node (17179869184, 33452338459) (Tr.node (17179869184,
    31055031708) (Tr.node (17179869184, 30141755418) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29794729044) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30413972253) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30009153353) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31667476680) (Tr.node (17179869184, 30234181213) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965592639) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30616333340) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30090431013) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34369 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34368 tailBranch32704

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34370 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch33537 tailBranch34369

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41409190848)`. -/
def tailBranch34381 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41409190848) (Tr.node (17179869184, 33443418484) (Tr.node (17179869184,
    31054957617) (Tr.node (17179869184, 30141753093) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29794235046) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30410449608) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30008777451) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31660902133) (Tr.node (17179869184, 30233210559) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965534968) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30615931680) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30089873735) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34382 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34381 tailBranch32717

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34383 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch33550 tailBranch34382

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41393576131)`. -/
def tailBranch34394 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41393576131) (Tr.node (17179869184, 33434520781) (Tr.node (17179869184,
    31054883608) (Tr.node (17179869184, 30141750769) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29793741214) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30406929435) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30008401704) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31654337600) (Tr.node (17179869184, 30232240483) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965477318) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30615530365) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30089316710) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34395 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34394 tailBranch32730

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34396 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch33563 tailBranch34395

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41324686109)`. -/
def tailBranch34407 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41324686109) (Tr.node (17179869184, 33430401233) (Tr.node (17179869184,
    31054582889) (Tr.node (17179869184, 30141749064) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29793247549) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30403411732) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30008099300) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31647783051) (Tr.node (17179869184, 30231270984) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965442784) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30615334664) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30088865276) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34408 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34407 tailBranch32743

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34409 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch33576 tailBranch34408

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41166203321)`. -/
def tailBranch34420 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41166203321) (Tr.node (17179869184, 33429232313) (Tr.node (17179869184,
    31053903738) (Tr.node (17179869184, 30141731983) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29792818300) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30400407609) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30007797020) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31638722455) (Tr.node (17179869184, 30230302062) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965425464) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30615139130) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30088308810) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34421 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34420 tailBranch32756

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34422 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch33589 tailBranch34421

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41008795001)`. -/
def tailBranch34433 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41008795001) (Tr.node (17179869184, 33425142671) (Tr.node (17179869184,
    31053603345) (Tr.node (17179869184, 30141683581) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29792324990) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30397875926) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30007421796) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31626760449) (Tr.node (17179869184, 30229333715) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965390963) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30614739254) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30087636448) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34434 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34433 tailBranch32769

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34435 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch33602 tailBranch34434

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40852446677)`. -/
def tailBranch34446 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40852446677) (Tr.node (17179869184, 33421063140) (Tr.node (17179869184,
    31053303281) (Tr.node (17179869184, 30141635204) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29791831847) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30395346015) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30007046724) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31614816553) (Tr.node (17179869184, 30228365942) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965356474) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30614339719) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30086964391) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34447 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34446 tailBranch32782

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34448 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch33615 tailBranch34447

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40783983280)`. -/
def tailBranch34459 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40783983280) (Tr.node (17179869184, 33416993669) (Tr.node (17179869184,
    31052627338) (Tr.node (17179869184, 30141539662) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29791402990) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30393246985) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30006744757) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31599589773) (Tr.node (17179869184, 30227603508) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965321999) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30613664552) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30086292641) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34460 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34459 tailBranch32795

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34461 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch33628 tailBranch34460

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40715974792)`. -/
def tailBranch34472 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40715974792) (Tr.node (17179869184, 33415821275) (Tr.node (17179869184,
    31051952131) (Tr.node (17179869184, 30141381134) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29791033894) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30390720925) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30006370022) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31587677259) (Tr.node (17179869184, 30226637012) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965264534) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30613265493) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30085737036) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34473 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34472 tailBranch32808

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34474 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch33641 tailBranch34473

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40699045548)`. -/
def tailBranch34485 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40699045548) (Tr.node (17179869184, 33411780977) (Tr.node (17179869184,
    31051652392) (Tr.node (17179869184, 30141143846) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29790605347) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30388196630) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30006068273) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31572501634) (Tr.node (17179869184, 30225875367) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965178264) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30612866774) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30085065952) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34486 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34485 tailBranch32821

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34487 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch33654 tailBranch34486

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40682227316)`. -/
def tailBranch34498 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40682227316) (Tr.node (17179869184, 33407750569) (Tr.node (17179869184,
    31051352979) (Tr.node (17179869184, 30140906680) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29790176944) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30385674096) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30005766647) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31557348848) (Tr.node (17179869184, 30225114173) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29965092025) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30612468394) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30084395172) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34499 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34498 tailBranch32834

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34500 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch33667 tailBranch34499

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50665995471)`. -/
def tailBranch34501 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50665995471) tailBranch34084 tailBranch34500

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40665518650)`. -/
def tailBranch34511 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40665518650) (Tr.node (17179869184, 33406576970) (Tr.node (17179869184,
    31050680944) (Tr.node (17179869184, 30140575131) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29789684743) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30383580070) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30005465144) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31538561302) (Tr.node (17179869184, 30224533056) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29964971203) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30612273025) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30083598254) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34512 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34511 tailBranch32847

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34513 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch33680 tailBranch34512

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50664562289)`. -/
def tailBranch34514 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50664562289) tailBranch34097 tailBranch34513

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40665510789)`. -/
def tailBranch34524 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40665510789) (Tr.node (17179869184, 33406550215) (Tr.node (17179869184,
    31049488970) (Tr.node (17179869184, 30140338164) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29789192708) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30381874177) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30005228577) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31519801944) (Tr.node (17179869184, 30223952283) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29964810011) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30611875523) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30082928029) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34525 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34524 tailBranch32860

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34526 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch33693 tailBranch34525

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 49133022635)`. -/
def tailBranch34527 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 49133022635) tailBranch34110 tailBranch34526

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40649224561)`. -/
def tailBranch34537 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40649224561) (Tr.node (17179869184, 33405387139) (Tr.node (17179869184,
    31047630696) (Tr.node (17179869184, 30140179861) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29788632541) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30380516212) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30004927347) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31504706915) (Tr.node (17179869184, 30223526973) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29964602678) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30611478358) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30082373435) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34538 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34537 tailBranch32873

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34539 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch33706 tailBranch34538

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 47657187841)`. -/
def tailBranch34540 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 47657187841) tailBranch34123 tailBranch34539

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40633042400)`. -/
def tailBranch34550 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40633042400) (Tr.node (17179869184, 33404226882) (Tr.node (17179869184,
    31045774432) (Tr.node (17179869184, 30140021639) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29788072563) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30379159191) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30004626239) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31489634466) (Tr.node (17179869184, 30223101914) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29964395422) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30611081529) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30081819093) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34551 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34550 tailBranch32886

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34552 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch33719 tailBranch34551

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46233147546)`. -/
def tailBranch34553 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46233147546) tailBranch34136 tailBranch34552

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40633023417)`. -/
def tailBranch34563 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40633023417) (Tr.node (17179869184, 33400289430) (Tr.node (17179869184,
    31043920174) (Tr.node (17179869184, 30139926151) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29787580979) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30377457368) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30004389911) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31477809958) (Tr.node (17179869184, 30222522367) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29964136303) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30610413030) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30081265003) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34564 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34563 tailBranch32899

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34565 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch33732 tailBranch34564

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46225086814)`. -/
def tailBranch34566 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46225086814) tailBranch34149 tailBranch34565

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40617240155)`. -/
def tailBranch34576 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40617240155) (Tr.node (17179869184, 33396361476) (Tr.node (17179869184,
    31041257871) (Tr.node (17179869184, 30139830712) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29787153296) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30375372311) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30004210483) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31462787564) (Tr.node (17179869184, 30221943162) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29963877280) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30609403053) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30080596156) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34577 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34576 tailBranch32912

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34578 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch33745 tailBranch34577

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 45338791172)`. -/
def tailBranch34579 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 45338791172) tailBranch34162 tailBranch34578

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40557026794)`. -/
def tailBranch34589 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40557026794) (Tr.node (17179869184, 33388058916) (Tr.node (17179869184,
    31038598438) (Tr.node (17179869184, 30139782166) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29786725756) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30373672598) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30004080093) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31450993776) (Tr.node (17179869184, 30221186012) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29963560698) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30608393929) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30080042518) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34590 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34589 tailBranch32925

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 41702404677)`. -/
def tailBranch34591 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 41702404677) tailBranch33758 tailBranch34590

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34592 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34591 tailBranch34175

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40497188596)`. -/
def tailBranch34602 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40497188596) (Tr.node (17179869184, 33379776290) (Tr.node (17179869184,
    31035941870) (Tr.node (17179869184, 30139733645) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29786298360) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30371974066) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30003949757) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31439217526) (Tr.node (17179869184, 30220429309) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29963244232) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30607385658) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30079489130) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34603 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34602 tailBranch32938

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 38177924936)`. -/
def tailBranch34604 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 38177924936) tailBranch33771 tailBranch34603

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch34605 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch34604 tailBranch34188

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40366305594)`. -/
def tailBranch34615 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40366305594) (Tr.node (17179869184, 33365563958) (Tr.node (17179869184,
    31034093219) (Tr.node (17179869184, 30139685149) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29785930301) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30369893907) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30003770590) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 31424272116) (Tr.node (17179869184, 30219471356) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29962985454) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30605967904) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30078935993) .nil .nil) .nil)))

end TernaryGoldbach.MinorArcs.G2TailNum
