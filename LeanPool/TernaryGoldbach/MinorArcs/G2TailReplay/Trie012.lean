/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie011
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63625 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32659781853) (Tr.node (17179869184, 30334179952) (Tr.node
    (17179869184, 29610435216) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000393514) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551961178) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30903191503) (Tr.node (17179869184, 29779512602) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524633488) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30110648960) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29580333013) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63639 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32659732517) (Tr.node (17179869184, 30334073010) (Tr.node
    (17179869184, 29610424307) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000377391) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551961151) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30902103550) (Tr.node (17179869184, 29779479423) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524631947) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30110242911) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29580146240) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63653 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32658993817) (Tr.node (17179869184, 30334032388) (Tr.node
    (17179869184, 29610404756) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000342992) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551960280) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30901016647) (Tr.node (17179869184, 29779428037) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524628346) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30109726360) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29579959512) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63667 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32658256525) (Tr.node (17179869184, 30333991793) (Tr.node
    (17179869184, 29610385211) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000308606) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551959410) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30899930794) (Tr.node (17179869184, 29779376668) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524624745) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30109210060) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29579772830) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63681 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32657520636) (Tr.node (17179869184, 30333985973) (Tr.node
    (17179869184, 29610374307) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000249144) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551959382) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30899269614) (Tr.node (17179869184, 29779343511) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524623204) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30108694011) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29579610380) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63695 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32657470058) (Tr.node (17179869184, 30333980156) (Tr.node
    (17179869184, 29610369538) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000189704) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551958512) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30898186309) (Tr.node (17179869184, 29779324588) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524622861) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30108054550) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29579470468) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63709 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32657305508) (Tr.node (17179869184, 30333977790) (Tr.node
    (17179869184, 29610358642) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000130288) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551958485) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30896578306) (Tr.node (17179869184, 29779305671) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524622856) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30107538944) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29579308103) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63723 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32657141270) (Tr.node (17179869184, 30333975426) (Tr.node
    (17179869184, 29610347749) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000070895) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551958458) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30894971849) (Tr.node (17179869184, 29779286761) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524622851) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30107023588) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29579145777) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63737 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656977342) (Tr.node (17179869184, 30333945411) (Tr.node
    (17179869184, 29610328244) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29999979706) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551958431) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30893890756) (Tr.node (17179869184, 29779253662) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524622509) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30106618563) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29578983491) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63751 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656928727) (Tr.node (17179869184, 30333943042) (Tr.node
    (17179869184, 29610297644) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29999849965) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551958403) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30893230619) (Tr.node (17179869184, 29779234760) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524622504) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30106103762) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29578821244) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63765 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656880203) (Tr.node (17179869184, 30333937305) (Tr.node
    (17179869184, 29610253469) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29999758833) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551957535) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30892887627) (Tr.node (17179869184, 29779226098) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524622499) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30105699079) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29578681481) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63779 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656831770) (Tr.node (17179869184, 30333931571) (Tr.node
    (17179869184, 29610209306) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29999667737) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551956668) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30892544963) (Tr.node (17179869184, 29779217438) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524622494) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30105294592) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29578541752) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63793 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656671888) (Tr.node (17179869184, 30333925841) (Tr.node
    (17179869184, 29610178725) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29999538179) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551953787) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30891887422) (Tr.node (17179869184, 29779215067) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524622153) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30104986810) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29578422811) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63807 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656624145) (Tr.node (17179869184, 30333923502) (Tr.node
    (17179869184, 29610159231) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29999363441) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551952919) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30891545161) (Tr.node (17179869184, 29779215048) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524622148) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30104679176) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29578283155) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63821 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656465780) (Tr.node (17179869184, 30333893822) (Tr.node
    (17179869184, 29610148335) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29999188770) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551950040) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30891415846) (Tr.node (17179869184, 29779213452) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524621807) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30104275374) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29578164266) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63835 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656307711) (Tr.node (17179869184, 30333864161) (Tr.node
    (17179869184, 29610137442) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29999014166) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551947161) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30891286653) (Tr.node (17179869184, 29779211857) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524621466) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30103871767) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29578045407) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63849 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32655287570) (Tr.node (17179869184, 30333861811) (Tr.node
    (17179869184, 29610126552) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29998884760) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551941102) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30890945871) (Tr.node (17179869184, 29779204767) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524621124) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30103359151) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29577945626) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63863 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32652662568) (Tr.node (17179869184, 30333832216) (Tr.node
    (17179869184, 29610115665) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29998793767) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551938224) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30890605414) (Tr.node (17179869184, 29779188274) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524621120) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30102955884) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29577845870) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63877 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32650042432) (Tr.node (17179869184, 30333829860) (Tr.node
    (17179869184, 29610096209) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29998664477) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551935347) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30889954046) (Tr.node (17179869184, 29779158473) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524620597) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30102552811) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29577727107) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63891 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32647427143) (Tr.node (17179869184, 30333827507) (Tr.node
    (17179869184, 29610076758) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29998535237) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551932470) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30889303298) (Tr.node (17179869184, 29779128683) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524620075) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30102149931) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29577608372) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63905 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32646407725) (Tr.node (17179869184, 30333821925) (Tr.node
    (17179869184, 29610065876) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29998361064) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551931602) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30888653167) (Tr.node (17179869184, 29779081702) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524620070) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30101638470) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29577489666) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63919 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32643805683) (Tr.node (17179869184, 30333816347) (Tr.node
    (17179869184, 29610061089) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29998135310) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551931574) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30887594671) (Tr.node (17179869184, 29779013649) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524620065) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30101005609) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29577389994) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63933 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32638902624) (Tr.node (17179869184, 30333814013) (Tr.node
    (17179869184, 29610059927) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29997961254) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551931219) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30886945432) (Tr.node (17179869184, 29778920646) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524619543) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30100373053) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29577271350) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63947 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32634008570) (Tr.node (17179869184, 30333811680) (Tr.node
    (17179869184, 29610058766) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29997787264) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551930864) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30886296807) (Tr.node (17179869184, 29778827673) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524619022) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30099740801) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29577152735) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63961 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32626114751) (Tr.node (17179869184, 30333806136) (Tr.node
    (17179869184, 29610058765) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29997658193) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551930836) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30885956881) (Tr.node (17179869184, 29778734730) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524617133) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30099230157) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29577013519) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63975 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32614522438) (Tr.node (17179869184, 30333803814) (Tr.node
    (17179869184, 29610058764) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29997484356) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551930482) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30885617277) (Tr.node (17179869184, 29778613007) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524613027) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30098828046) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29576894957) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch63989 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32606651331) (Tr.node (17179869184, 30333774683) (Tr.node
    (17179869184, 29610057466) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29997355368) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551928639) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30885486848) (Tr.node (17179869184, 29778458652) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524611139) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30098521432) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29576776424) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64003 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32598794574) (Tr.node (17179869184, 30333745571) (Tr.node
    (17179869184, 29610056167) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29997226430) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551926796) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30885356543) (Tr.node (17179869184, 29778304346) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524609250) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30098214965) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29576657919) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64017 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32590952115) (Tr.node (17179869184, 30333716477) (Tr.node
    (17179869184, 29610051120) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29997097542) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551926442) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30885018383) (Tr.node (17179869184, 29778182721) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524607363) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097990919) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29576518853) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64031 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32583123902) (Tr.node (17179869184, 30333714139) (Tr.node
    (17179869184, 29610049822) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29997006741) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551924600) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30884680542) (Tr.node (17179869184, 29778089876) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524606841) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097836351) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29576400401) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64045 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32571665895) (Tr.node (17179869184, 30333711802) (Tr.node
    (17179869184, 29610044779) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29996877967) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551924246) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30884038858) (Tr.node (17179869184, 29778021916) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524604954) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097738353) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29576300901) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64059 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32560228626) (Tr.node (17179869184, 30333709466) (Tr.node
    (17179869184, 29610039738) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29996749244) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551923891) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30883397777) (Tr.node (17179869184, 29777953977) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524603068) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097640403) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29576201425) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64073 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32544505313) (Tr.node (17179869184, 30333704065) (Tr.node
    (17179869184, 29610034698) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29996620569) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551922052) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30882357859) (Tr.node (17179869184, 29777861239) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524602545) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097586114) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29576083069) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64087 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32523834505) (Tr.node (17179869184, 30333701740) (Tr.node
    (17179869184, 29610029660) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29996447414) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551920213) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30880824122) (Tr.node (17179869184, 29777768530) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524600660) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097488281) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29575983637) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64101 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32508159466) (Tr.node (17179869184, 30333672914) (Tr.node
    (17179869184, 29610024622) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29996223229) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551915733) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30879785734) (Tr.node (17179869184, 29777700642) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524600138) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097434027) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29575865342) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64115 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32492512595) (Tr.node (17179869184, 30333644106) (Tr.node
    (17179869184, 29610019587) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29995999129) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551911254) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30878748318) (Tr.node (17179869184, 29777632776) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524599616) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097379798) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29575747076) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64129 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32481142545) (Tr.node (17179869184, 30333559414) (Tr.node
    (17179869184, 29610018287) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29995717511) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551906776) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30877219895) (Tr.node (17179869184, 29777540174) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524599611) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097356344) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29575647707) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64143 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32469792853) (Tr.node (17179869184, 30333389540) (Tr.node
    (17179869184, 29610016987) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29995371862) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551898506) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30875106814) (Tr.node (17179869184, 29777419018) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524599605) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097350942) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29575529503) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64157 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32454246221) (Tr.node (17179869184, 30333105298) (Tr.node
    (17179869184, 29610011958) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29995090436) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551890238) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30872995704) (Tr.node (17179869184, 29777326466) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524599084) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097327522) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29575430178) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64171 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32438727327) (Tr.node (17179869184, 30332821236) (Tr.node
    (17179869184, 29610006931) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29994809118) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551881971) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30870886563) (Tr.node (17179869184, 29777233944) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524598563) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097304114) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29575330876) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64185 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32427424472) (Tr.node (17179869184, 30332651557) (Tr.node
    (17179869184, 29609995751) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29994585344) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551868766) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30869362333) (Tr.node (17179869184, 29777166150) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524598557) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097280716) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29575248797) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64199 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32411968779) (Tr.node (17179869184, 30332367934) (Tr.node
    (17179869184, 29609975999) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29994361656) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551849472) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30867257704) (Tr.node (17179869184, 29777119236) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524598225) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097226749) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29575149548) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64213 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32400699222) (Tr.node (17179869184, 30332084490) (Tr.node
    (17179869184, 29609964823) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29994080708) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551836271) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30865155031) (Tr.node (17179869184, 29777072336) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524598220) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097203362) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29575031510) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64227 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32389449628) (Tr.node (17179869184, 30331801223) (Tr.node
    (17179869184, 29609953651) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29993799867) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551823073) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30863054312) (Tr.node (17179869184, 29777025451) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524598215) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097179986) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29574913500) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64241 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32374091743) (Tr.node (17179869184, 30331631785) (Tr.node
    (17179869184, 29609933920) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29993576394) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551814811) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30861534255) (Tr.node (17179869184, 29776978582) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524597883) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097126131) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29574795519) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64255 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32354005313) (Tr.node (17179869184, 30331546997) (Tr.node
    (17179869184, 29609903220) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29993295792) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551806551) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30860015607) (Tr.node (17179869184, 29776948718) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524597878) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097029304) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29574677566) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64269 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32333954277) (Tr.node (17179869184, 30331517794) (Tr.node
    (17179869184, 29609883498) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29992951614) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551793363) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30858982221) (Tr.node (17179869184, 29776901885) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524597873) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30096877051) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29574578419) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64283 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32313938511) (Tr.node (17179869184, 30331488609) (Tr.node
    (17179869184, 29609863781) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29992607568) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551780179) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30857949792) (Tr.node (17179869184, 29776855066) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524597868) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30096724870) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29574479297) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64297 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32298665227) (Tr.node (17179869184, 30331459443) (Tr.node
    (17179869184, 29609852613) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29992327241) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551760926) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30857308183) (Tr.node (17179869184, 29776825222) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524597537) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30096504910) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29574361438) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64311 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32278728426) (Tr.node (17179869184, 30331456856) (Tr.node
    (17179869184, 29609832910) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29991983484) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551747746) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30856964410) (Tr.node (17179869184, 29776808539) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524597532) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30096285055) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29574223234) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64325 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32263500940) (Tr.node (17179869184, 30331427752) (Tr.node
    (17179869184, 29609802269) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29991639857) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551739489) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30856620954) (Tr.node (17179869184, 29776778718) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524597014) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30096065304) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29574063076) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64339 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32248300052) (Tr.node (17179869184, 30331398666) (Tr.node
    (17179869184, 29609771636) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29991296362) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551731235) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30856277815) (Tr.node (17179869184, 29776748907) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524596496) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095845657) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29573902956) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64353 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32228484883) (Tr.node (17179869184, 30331314555) (Tr.node
    (17179869184, 29609741012) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29991016394) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551718066) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30855639516) (Tr.node (17179869184, 29776702194) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524594629) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095693720) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29573719288) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64367 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32213329380) (Tr.node (17179869184, 30331146993) (Tr.node
    (17179869184, 29609721322) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29990673186) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551698842) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30854615982) (Tr.node (17179869184, 29776634811) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524594111) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095597004) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29573535663) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64381 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32198200211) (Tr.node (17179869184, 30330867663) (Tr.node
    (17179869184, 29609710157) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29990260361) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551679622) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30853117635) (Tr.node (17179869184, 29776543002) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524594106) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095543057) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29573326901) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64395 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32183097286) (Tr.node (17179869184, 30330588507) (Tr.node
    (17179869184, 29609698995) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29989847692) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551660407) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30851620665) (Tr.node (17179869184, 29776451222) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524594101) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095489135) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29573118188) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64409 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32171990666) (Tr.node (17179869184, 30330169553) (Tr.node
    (17179869184, 29609693951) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29989435181) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551634004) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30850125069) (Tr.node (17179869184, 29776383890) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524593584) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095465537) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29572882751) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64423 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32160903245) (Tr.node (17179869184, 30329750861) (Tr.node
    (17179869184, 29609688908) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29989092420) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551614795) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30848067728) (Tr.node (17179869184, 29776337214) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524593578) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095459898) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29572674132) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64437 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32145893210) (Tr.node (17179869184, 30329472071) (Tr.node
    (17179869184, 29609687581) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29988680251) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551595591) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30845360541) (Tr.node (17179869184, 29776269932) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524593250) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095454261) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29572490699) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64451 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32130909033) (Tr.node (17179869184, 30329193454) (Tr.node
    (17179869184, 29609686255) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29988268238) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551576390) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30842655831) (Tr.node (17179869184, 29776202671) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524592922) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095448627) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29572307310) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64465 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32111441859) (Tr.node (17179869184, 30328775736) (Tr.node
    (17179869184, 29609686251) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29987780541) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551563234) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30839215049) (Tr.node (17179869184, 29776135432) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524592917) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095425107) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29572123965) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64479 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32096501904) (Tr.node (17179869184, 30328191071) (Tr.node
    (17179869184, 29609686248) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29987368815) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551554981) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30836514648) (Tr.node (17179869184, 29776043877) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524592589) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095419473) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29571964153) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64493 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32077109655) (Tr.node (17179869184, 30327411721) (Tr.node
    (17179869184, 29609684924) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29986881518) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551541832) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30833080861) (Tr.node (17179869184, 29775924281) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524591107) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095395987) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29571804380) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64507 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32057750584) (Tr.node (17179869184, 30326632854) (Tr.node
    (17179869184, 29609683600) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29986394407) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551528686) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30829650206) (Tr.node (17179869184, 29775804723) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524589625) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095372513) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29571644644) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64521 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32038424577) (Tr.node (17179869184, 30325631950) (Tr.node
    (17179869184, 29609678578) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29985983094) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551520437) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30825401281) (Tr.node (17179869184, 29775713239) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524588144) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095366875) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29571506796) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64535 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32014119823) (Tr.node (17179869184, 30324853922) (Tr.node
    (17179869184, 29609667480) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29985641123) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551515947) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30821156224) (Tr.node (17179869184, 29775621784) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524586662) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095343434) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29571389212) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64549 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31994851574) (Tr.node (17179869184, 30324076376) (Tr.node
    (17179869184, 29609647937) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29985362051) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551507703) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30817733517) (Tr.node (17179869184, 29775502358) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524583198) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095290047) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29571290275) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64563 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31975616067) (Tr.node (17179869184, 30323299312) (Tr.node
    (17179869184, 29609628399) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29985083085) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551499460) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30814313920) (Tr.node (17179869184, 29775382971) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524579734) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095236686) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29571191362) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64577 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31951452875) (Tr.node (17179869184, 30322301328) (Tr.node
    (17179869184, 29609617306) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29984804225) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551494972) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30811625680) (Tr.node (17179869184, 29775231929) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524578253) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095183350) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29571073872) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64591 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31932274605) (Tr.node (17179869184, 30321055145) (Tr.node
    (17179869184, 29609612282) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29984462847) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551493106) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30808212986) (Tr.node (17179869184, 29775080935) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524577924) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30095088046) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29570975002) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64605 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31908201944) (Tr.node (17179869184, 30319533588) (Tr.node
    (17179869184, 29609607260) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29984184176) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551492729) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30803991057) (Tr.node (17179869184, 29774894614) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524576444) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094938737) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29570876155) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64619 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31884169911) (Tr.node (17179869184, 30318012972) (Tr.node
    (17179869184, 29609602239) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29983905610) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551492351) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30799772950) (Tr.node (17179869184, 29774708353) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524574964) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094789498) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29570777332) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64633 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31865072966) (Tr.node (17179869184, 30316493296) (Tr.node
    (17179869184, 29609600909) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29983564670) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551491974) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30794662946) (Tr.node (17179869184, 29774483107) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524571506) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094694284) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29570659969) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64647 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31846008144) (Tr.node (17179869184, 30315249707) (Tr.node
    (17179869184, 29609600905) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29983155113) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551491956) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30788577417) (Tr.node (17179869184, 29774296952) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524568049) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094545213) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29570561189) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64661 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31831283967) (Tr.node (17179869184, 30313732086) (Tr.node
    (17179869184, 29609599864) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29982670712) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551491579) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30782497383) (Tr.node (17179869184, 29774071862) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524564592) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094450065) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29570443886) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64675 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31816584474) (Tr.node (17179869184, 30312215402) (Tr.node
    (17179869184, 29609598823) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29982186494) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551491202) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30776422834) (Tr.node (17179869184, 29773846843) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524561136) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094354962) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29570326612) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64689 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31797630679) (Tr.node (17179869184, 30310398190) (Tr.node
    (17179869184, 29609594390) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29981702458) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551490826) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30769293482) (Tr.node (17179869184, 29773660841) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524559656) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094259904) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29570227894) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64703 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31782973620) (Tr.node (17179869184, 30308883198) (Tr.node
    (17179869184, 29609593350) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29981218606) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551490807) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30763228957) (Tr.node (17179869184, 29773435978) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524559327) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094206608) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29570146129) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64717 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31772050188) (Tr.node (17179869184, 30307642637) (Tr.node
    (17179869184, 29609593345) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29980809714) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551490431) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30758141499) (Tr.node (17179869184, 29773211185) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524557848) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094183053) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29570079712) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64731 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31761144947) (Tr.node (17179869184, 30306402839) (Tr.node
    (17179869184, 29609593341) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29980400977) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551490055) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30753058615) (Tr.node (17179869184, 29772986464) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524556369) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094159509) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29570013312) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64745 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31753405657) (Tr.node (17179869184, 30305163805) (Tr.node
    (17179869184, 29609592022) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29979917731) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551488198) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30747012248) (Tr.node (17179869184, 29772719280) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524556040) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094153705) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569946927) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64759 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31748282981) (Tr.node (17179869184, 30303653067) (Tr.node
    (17179869184, 29609587043) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29979434668) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551486342) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30741937654) (Tr.node (17179869184, 29772405991) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524556035) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094130194) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569894279) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64773 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31743168793) (Tr.node (17179869184, 30301844097) (Tr.node
    (17179869184, 29609582064) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29978870988) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551485966) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30737748243) (Tr.node (17179869184, 29772138961) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524556030) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094124390) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569853770) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64787 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31738063066) (Tr.node (17179869184, 30300036239) (Tr.node
    (17179869184, 29609577087) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29978307520) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551485590) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30733562585) (Tr.node (17179869184, 29771872016) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524556026) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094118589) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569813272) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64801 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31732965770) (Tr.node (17179869184, 30298229489) (Tr.node
    (17179869184, 29609566114) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29977657351) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551485571) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30728503263) (Tr.node (17179869184, 29771647586) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524555697) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094118588) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569783315) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64815 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31729921989) (Tr.node (17179869184, 30296098890) (Tr.node
    (17179869184, 29609546809) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29976914352) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551484791) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30722489317) (Tr.node (17179869184, 29771380824) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524554223) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094118587) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569742838) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64829 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31728401067) (Tr.node (17179869184, 30294294165) (Tr.node
    (17179869184, 29609535840) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29976171634) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551484773) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30717438214) (Tr.node (17179869184, 29771156522) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524553894) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094112542) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569690268) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64843 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31726882645) (Tr.node (17179869184, 30292490545) (Tr.node
    (17179869184, 29609524873) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29975429194) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551484754) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30712391619) (Tr.node (17179869184, 29770932291) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524553565) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094106500) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569637710) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64857 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31726358774) (Tr.node (17179869184, 30290985061) (Tr.node
    (17179869184, 29609513910) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29974779903) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551483975) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30708220907) (Tr.node (17179869184, 29770746796) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524553560) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094106499) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569597257) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64871 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31726311684) (Tr.node (17179869184, 30289183838) (Tr.node
    (17179869184, 29609494634) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29974217455) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551483957) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30704841319) (Tr.node (17179869184, 29770596344) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524553232) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094100468) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569556813) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64885 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31725790721) (Tr.node (17179869184, 30287060783) (Tr.node
    (17179869184, 29609483675) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29973735560) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551483938) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30700678768) (Tr.node (17179869184, 29770477252) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524551760) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094100467) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569526883) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64899 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31725270609) (Tr.node (17179869184, 30284939026) (Tr.node
    (17179869184, 29609472718) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29973253847) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551483920) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30696519919) (Tr.node (17179869184, 29770358198) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524550289) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094100466) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569496960) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64913 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31725223034) (Tr.node (17179869184, 30282469874) (Tr.node
    (17179869184, 29609453463) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29972692096) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551483142) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30692364764) (Tr.node (17179869184, 29770207909) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524546858) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094094749) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569475963) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64927 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31724705792) (Tr.node (17179869184, 30280002230) (Tr.node
    (17179869184, 29609423592) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29972130556) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551480491) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30688995197) (Tr.node (17179869184, 29770057668) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524545386) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094089034) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569462311) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64941 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31724658016) (Tr.node (17179869184, 30277883946) (Tr.node
    (17179869184, 29609404344) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29971649327) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551474854) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30685628619) (Tr.node (17179869184, 29769907474) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524541957) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094083322) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569441326) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64955 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31724610319) (Tr.node (17179869184, 30275766953) (Tr.node
    (17179869184, 29609385102) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29971168279) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551469218) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30682265024) (Tr.node (17179869184, 29769757328) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524538528) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094077612) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569420345) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64969 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31724532263) (Tr.node (17179869184, 30273971907) (Tr.node
    (17179869184, 29609355261) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29970761240) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551459488) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30678126765) (Tr.node (17179869184, 29769607228) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524535100) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094077612) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569390470) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64983 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31723930770) (Tr.node (17179869184, 30272471924) (Tr.node
    (17179869184, 29609325429) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29970421984) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551444555) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30673135217) (Tr.node (17179869184, 29769488353) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524528901) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094071663) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569350135) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch64997 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31722317537) (Tr.node (17179869184, 30271240218) (Tr.node
    (17179869184, 29609282696) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29970144297) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551434828) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30667212179) (Tr.node (17179869184, 29769369514) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524525473) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094071663) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569309811) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65011 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31720706904) (Tr.node (17179869184, 30270009261) (Tr.node
    (17179869184, 29609239975) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29969866714) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551425103) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30661294371) (Tr.node (17179869184, 29769250713) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524522047) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094071662) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569269495) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65025 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31719098863) (Tr.node (17179869184, 30268512353) (Tr.node
    (17179869184, 29609210160) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29969527887) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551410182) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30656314456) (Tr.node (17179869184, 29769159449) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524518621) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094065992) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569229190) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65039 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718497546) (Tr.node (17179869184, 30267282737) (Tr.node
    (17179869184, 29609190931) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29969121769) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551400460) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30651338930) (Tr.node (17179869184, 29769092083) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524517150) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094065992) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569176883) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65053 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718416670) (Tr.node (17179869184, 30266053867) (Tr.node
    (17179869184, 29609179972) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29968783172) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551390741) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30647217520) (Tr.node (17179869184, 29769000884) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524516819) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094060333) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569136594) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65067 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718335924) (Tr.node (17179869184, 30264825743) (Tr.node
    (17179869184, 29609169017) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29968444701) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551381023) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30643099737) (Tr.node (17179869184, 29768909714) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524516488) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094054676) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569096315) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65081 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718255307) (Tr.node (17179869184, 30263837800) (Tr.node
    (17179869184, 29609149809) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29968106357) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551375391) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30639753085) (Tr.node (17179869184, 29768818573) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524516484) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094054676) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569044052) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65095 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718214012) (Tr.node (17179869184, 30262850455) (Tr.node
    (17179869184, 29609130606) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29967829266) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551372736) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30637096546) (Tr.node (17179869184, 29768727460) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524516154) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094048803) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29568978253) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65109 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718134091) (Tr.node (17179869184, 30262076688) (Tr.node
    (17179869184, 29609111409) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29967552279) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551371951) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30635049519) (Tr.node (17179869184, 29768660172) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524516150) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094025564) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29568897369) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65123 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718054298) (Tr.node (17179869184, 30261303390) (Tr.node
    (17179869184, 29609092216) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29967275395) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551371166) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30633004288) (Tr.node (17179869184, 29768592904) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524516146) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30094002335) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29568816505) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65137 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718013822) (Tr.node (17179869184, 30260318109) (Tr.node
    (17179869184, 29609062494) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29967053534) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551370381) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30631487499) (Tr.node (17179869184, 29768501893) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524515658) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30093996460) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29568750747) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65151 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717973411) (Tr.node (17179869184, 30259545625) (Tr.node
    (17179869184, 29609019957) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29966880573) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551370360) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30630419601) (Tr.node (17179869184, 29768383575) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524515170) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30093990588) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29568685004) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65165 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717894856) (Tr.node (17179869184, 30258959871) (Tr.node
    (17179869184, 29608977430) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29966750402) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551369576) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30629352638) (Tr.node (17179869184, 29768292613) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524514682) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30093990587) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29568604204) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65179 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717816426) (Tr.node (17179869184, 30258374470) (Tr.node
    (17179869184, 29608934916) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29966620279) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551368792) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30628286606) (Tr.node (17179869184, 29768201679) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524514194) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30093990586) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29568523424) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65193 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717776812) (Tr.node (17179869184, 30257603624) (Tr.node
    (17179869184, 29608905216) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29966447545) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551368772) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30627589108) (Tr.node (17179869184, 29768083490) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524514190) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30093990585) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29568426053) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65207 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717319015) (Tr.node (17179869184, 30257018825) (Tr.node
    (17179869184, 29608862728) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29966274876) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367988) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30626525290) (Tr.node (17179869184, 29767934497) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524513862) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30093985039) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29568345308) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65221 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31715990344) (Tr.node (17179869184, 30256249027) (Tr.node
    (17179869184, 29608833042) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29966144869) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367968) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30625828721) (Tr.node (17179869184, 29767785551) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524513533) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30093962577) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29568247987) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65235 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31714663761) (Tr.node (17179869184, 30255479693) (Tr.node
    (17179869184, 29608803363) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29966014911) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367947) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30625132759) (Tr.node (17179869184, 29767636652) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524513205) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30093940125) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29568150690) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65236 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61651 tailBranch65235

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65249 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31713339258) (Tr.node (17179869184, 30254895742) (Tr.node
    (17179869184, 29608760917) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965921520) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367590) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30624725672) (Tr.node (17179869184, 29767453453) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524511746) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30093889449) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29568053415) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65250 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61665 tailBranch65249

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65263 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31712881308) (Tr.node (17179869184, 30254127453) (Tr.node
    (17179869184, 29608731251) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965858650) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367234) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30624318938) (Tr.node (17179869184, 29767232428) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524511418) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30093799257) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29567972735) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65264 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch61679 tailBranch65263

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65277 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31712424074) (Tr.node (17179869184, 30253149844) (Tr.node
    (17179869184, 29608712078) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965820264) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367213) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30623625355) (Tr.node (17179869184, 29766970055) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524511089) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30093709107) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29567907091) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802317817)`. -/
def tailBranch65278 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802317817) tailBranch61693 tailBranch65277

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65291 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31711967553) (Tr.node (17179869184, 30252172824) (Tr.node
    (17179869184, 29608692910) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965781892) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367193) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30622932374) (Tr.node (17179869184, 29766707765) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524510761) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30093618997) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29567841463) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802171118)`. -/
def tailBranch65292 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802171118) tailBranch61707 tailBranch65291

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65305 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31711925444) (Tr.node (17179869184, 30251196389) (Tr.node
    (17179869184, 29608681945) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965761972) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551366413) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30621877805) (Tr.node (17179869184, 29766486922) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524509304) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30093478211) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29567775851) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41778980782)`. -/
def tailBranch65306 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41778980782) tailBranch61721 tailBranch65305

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65319 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31711855860) (Tr.node (17179869184, 30250220541) (Tr.node
    (17179869184, 29608662790) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965754501) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551366392) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30621185744) (Tr.node (17179869184, 29766224809) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524507847) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30093337490) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29567723708) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41778865018)`. -/
def tailBranch65320 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41778865018) tailBranch61735 tailBranch65319

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65333 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31711321027) (Tr.node (17179869184, 30249011350) (Tr.node
    (17179869184, 29608651829) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965747033) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551365613) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30620779695) (Tr.node (17179869184, 29766004091) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524504458) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30093247463) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29567683482) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41749513580)`. -/
def tailBranch65334 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41749513580) tailBranch61749 tailBranch65333

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65347 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31710787025) (Tr.node (17179869184, 30247802883) (Tr.node
    (17179869184, 29608640872) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965739567) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551364833) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30620373998) (Tr.node (17179869184, 29765783442) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524501069) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30093157478) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29567643267) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41720383665)`. -/
def tailBranch65348 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41720383665) tailBranch61763 tailBranch65347

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65361 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31709357193) (Tr.node (17179869184, 30246336724) (Tr.node
    (17179869184, 29608629917) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965738556) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551362203) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30620177882) (Tr.node (17179869184, 29765521601) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524499612) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30093017002) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29567591166) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41720213760)`. -/
def tailBranch65362 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41720213760) tailBranch61777 tailBranch65361

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65375 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31706603859) (Tr.node (17179869184, 30244588341) (Tr.node
    (17179869184, 29608618965) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965738038) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551356632) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30619773097) (Tr.node (17179869184, 29765301078) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524499283) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30092814897) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29567539078) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41699975431)`. -/
def tailBranch65376 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41699975431) tailBranch61791 tailBranch65375

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65389 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31702103325) (Tr.node (17179869184, 30243123774) (Tr.node
    (17179869184, 29608599846) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965737520) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551351062) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30619577172) (Tr.node (17179869184, 29765039413) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524497828) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30092540059) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29567473582) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41679886464)`. -/
def tailBranch65390 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41679886464) tailBranch61805 tailBranch65389

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65403 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31697609731) (Tr.node (17179869184, 30241660084) (Tr.node
    (17179869184, 29608580731) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965737002) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551345494) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30619381415) (Tr.node (17179869184, 29764777831) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524496372) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30092265347) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29567408102) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41659944670)`. -/
def tailBranch65404 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41659944670) tailBranch61819 tailBranch65403

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65417 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31694864391) (Tr.node (17179869184, 30240454494) (Tr.node
    (17179869184, 29608561622) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965731040) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551342865) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30619185827) (Tr.node (17179869184, 29764557489) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524492989) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30092063458) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29567327695) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41659854772)`. -/
def tailBranch65418 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41659854772) tailBranch61833 tailBranch65417

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65431 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31692123272) (Tr.node (17179869184, 30239249625) (Tr.node
    (17179869184, 29608550677) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965713711) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551337299) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30618783069) (Tr.node (17179869184, 29764296082) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524491533) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30091789033) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29567230837) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41634890113)`. -/
def tailBranch65432 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41634890113) tailBranch61847 tailBranch65431

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65445 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31687656353) (Tr.node (17179869184, 30238045474) (Tr.node
    (17179869184, 29608531580) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965679107) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551327710) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30618099667) (Tr.node (17179869184, 29764034757) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524488152) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30091514733) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29567134002) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41542236021)`. -/
def tailBranch65446 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41542236021) tailBranch61861 tailBranch65445

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65459 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31683196280) (Tr.node (17179869184, 30236842042) (Tr.node
    (17179869184, 29608512489) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965644516) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551318124) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30617416852) (Tr.node (17179869184, 29763773513) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524484771) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30091240558) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29567037191) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41450241394)`. -/
def tailBranch65460 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41450241394) tailBranch61875 tailBranch65459

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65473 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31676605189) (Tr.node (17179869184, 30235383356) (Tr.node
    (17179869184, 29608493402) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965627196) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551303431) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30617014712) (Tr.node (17179869184, 29763512351) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524483316) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30090882975) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29566956848) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41425154676)`. -/
def tailBranch65474 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41425154676) tailBranch61889 tailBranch65473

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65487 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31667476680) (Tr.node (17179869184, 30234181213) (Tr.node
    (17179869184, 29608474321) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965592639) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551288742) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30616333340) (Tr.node (17179869184, 29763206730) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524482986) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30090431013) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29566860086) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41424914378)`. -/
def tailBranch65488 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41424914378) tailBranch61903 tailBranch65487

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65501 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31660902133) (Tr.node (17179869184, 30233210559) (Tr.node
    (17179869184, 29608444859) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965534968) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551279160) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30615931680) (Tr.node (17179869184, 29762853189) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524481532) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30089873735) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29566763347) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41409190848)`. -/
def tailBranch65502 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41409190848) tailBranch61917 tailBranch65501

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65515 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31654337600) (Tr.node (17179869184, 30232240483) (Tr.node
    (17179869184, 29608415405) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965477318) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551269579) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30615530365) (Tr.node (17179869184, 29762499759) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524480078) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30089316710) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29566666630) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41393576131)`. -/
def tailBranch65516 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41393576131) tailBranch61931 tailBranch65515

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65529 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31647783051) (Tr.node (17179869184, 30231270984) (Tr.node
    (17179869184, 29608373338) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965442784) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551260001) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30615334664) (Tr.node (17179869184, 29762194394) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524478624) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30088865276) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29566551995) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41324686109)`. -/
def tailBranch65530 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41324686109) tailBranch61945 tailBranch65529

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65543 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31638722455) (Tr.node (17179869184, 30230302062) (Tr.node
    (17179869184, 29608316426) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965425464) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551245328) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30615139130) (Tr.node (17179869184, 29761841199) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524475250) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30088308810) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29566455320) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41166203321)`. -/
def tailBranch65544 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41166203321) tailBranch61959 tailBranch65543

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65557 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31626760449) (Tr.node (17179869184, 30229333715) (Tr.node
    (17179869184, 29608242439) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965390963) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551235752) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30614739254) (Tr.node (17179869184, 29761536010) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524469160) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30087636448) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29566340743) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41008795001)`. -/
def tailBranch65558 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41008795001) tailBranch61973 tailBranch65557

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65571 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31614816553) (Tr.node (17179869184, 30228365942) (Tr.node
    (17179869184, 29608168472) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965356474) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551226179) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30614339719) (Tr.node (17179869184, 29761230915) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524463070) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30086964391) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29566226193) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40852446677)`. -/
def tailBranch65572 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40852446677) tailBranch61987 tailBranch65571

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65585 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31599589773) (Tr.node (17179869184, 30227603508) (Tr.node
    (17179869184, 29608075214) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965321999) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551211517) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30613664552) (Tr.node (17179869184, 29760970269) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524453472) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30086292641) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29566092241) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40783983280)`. -/
def tailBranch65586 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40783983280) tailBranch62001 tailBranch65585

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65599 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31587677259) (Tr.node (17179869184, 30226637012) (Tr.node
    (17179869184, 29608001282) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965264534) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551190690) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30613265493) (Tr.node (17179869184, 29760709703) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524439570) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30085737036) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29565937378) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40715974792)`. -/
def tailBranch65600 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40715974792) tailBranch62015 tailBranch65599

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65613 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31572501634) (Tr.node (17179869184, 30225875367) (Tr.node
    (17179869184, 29607927369) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965178264) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551176033) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30612866774) (Tr.node (17179869184, 29760404921) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524429974) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30085065952) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29565803483) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40699045548)`. -/
def tailBranch65614 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40699045548) tailBranch62029 tailBranch65613

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65627 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31557348848) (Tr.node (17179869184, 30225114173) (Tr.node
    (17179869184, 29607853476) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965092025) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551161379) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30612468394) (Tr.node (17179869184, 29760100234) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524420380) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30084395172) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29565669620) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40682227316)`. -/
def tailBranch65628 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40682227316) tailBranch62043 tailBranch65627

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65641 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31538561302) (Tr.node (17179869184, 30224533056) (Tr.node
    (17179869184, 29607796641) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29964971203) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551146729) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30612273025) (Tr.node (17179869184, 29759795641) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524414293) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30083598254) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29565555183) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40665518650)`. -/
def tailBranch65642 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40665518650) tailBranch62057 tailBranch65641

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65655 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31519801944) (Tr.node (17179869184, 30223952283) (Tr.node
    (17179869184, 29607754621) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29964810011) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551125923) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30611875523) (Tr.node (17179869184, 29759443460) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524408208) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30082928029) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29565440773) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40665510789)`. -/
def tailBranch65656 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40665510789) tailBranch62071 tailBranch65655

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65669 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31504706915) (Tr.node (17179869184, 30223526973) (Tr.node
    (17179869184, 29607697820) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29964602678) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551097888) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30611478358) (Tr.node (17179869184, 29759040269) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524402124) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30082373435) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29565307014) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40649224561)`. -/
def tailBranch65670 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40649224561) tailBranch62085 tailBranch65669

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65683 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31489634466) (Tr.node (17179869184, 30223101914) (Tr.node
    (17179869184, 29607641035) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29964395422) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551069859) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30611081529) (Tr.node (17179869184, 29758637204) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524396041) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30081819093) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29565173286) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40633042400)`. -/
def tailBranch65684 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40633042400) tailBranch62099 tailBranch65683

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65697 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31477809958) (Tr.node (17179869184, 30222522367) (Tr.node
    (17179869184, 29607567265) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29964136303) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551033533) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30610413030) (Tr.node (17179869184, 29758285319) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524386459) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30081265003) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29565018719) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40633023417)`. -/
def tailBranch65698 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40633023417) tailBranch62113 tailBranch65697

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65711 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31462787564) (Tr.node (17179869184, 30221943162) (Tr.node
    (17179869184, 29607510505) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29963877280) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550987839) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30609403053) (Tr.node (17179869184, 29757882519) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524372588) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30080596156) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29564841814) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40617240155)`. -/
def tailBranch65712 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40617240155) tailBranch62127 tailBranch65711

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65725 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31450993776) (Tr.node (17179869184, 30221186012) (Tr.node
    (17179869184, 29607468523) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29963560698) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550951526) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30608393929) (Tr.node (17179869184, 29757479844) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524363009) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30080042518) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29564641077) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40557026794)`. -/
def tailBranch65726 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40557026794) tailBranch62141 tailBranch65725

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65739 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31439217526) (Tr.node (17179869184, 30220429309) (Tr.node
    (17179869184, 29607426552) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29963244232) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550915221) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30607385658) (Tr.node (17179869184, 29757077294) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524353432) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30079489130) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29564440387) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40497188596)`. -/
def tailBranch65740 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40497188596) tailBranch62155 tailBranch65739

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65753 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31424272116) (Tr.node (17179869184, 30219471356) (Tr.node
    (17179869184, 29607369846) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29962985454) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550869560) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30605967904) (Tr.node (17179869184, 29756620493) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524347351) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30078935993) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29564239744) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40366305594)`. -/
def tailBranch65754 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40366305594) tailBranch62169 tailBranch65753

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65767 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31412526345) (Tr.node (17179869184, 30218288731) (Tr.node
    (17179869184, 29607327894) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29962778528) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550823908) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30604961016) (Tr.node (17179869184, 29756163833) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524343976) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30078268520) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29564062989) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40236228031)`. -/
def tailBranch65768 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40236228031) tailBranch62183 tailBranch65767

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65781 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31400797962) (Tr.node (17179869184, 30216858093) (Tr.node
    (17179869184, 29607298470) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29962617631) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550767839) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30603546024) (Tr.node (17179869184, 29755649568) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524340602) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30077715834) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29563862446) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40176788700)`. -/
def tailBranch65782 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40176788700) tailBranch62197 tailBranch65781

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65795 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31389086916) (Tr.node (17179869184, 30215428296) (Tr.node
    (17179869184, 29607269053) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29962456794) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550711782) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30602132222) (Tr.node (17179869184, 29755135461) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524337228) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30077163397) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29563661950) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40117710704)`. -/
def tailBranch65796 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40117710704) tailBranch62211 tailBranch65795

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65809 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31374244597) (Tr.node (17179869184, 30213999339) (Tr.node
    (17179869184, 29607249939) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29962296015) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550666155) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30601127245) (Tr.node (17179869184, 29754679190) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524335767) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30076714744) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29563436189) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40101156232)`. -/
def tailBranch65810 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40101156232) tailBranch62225 tailBranch65809

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65823 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31355911345) (Tr.node (17179869184, 30212299763) (Tr.node
    (17179869184, 29607230830) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29962089447) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550610123) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30600460980) (Tr.node (17179869184, 29754165420) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524335430) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30076266294) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29563235781) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40043117265)`. -/
def tailBranch65824 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40043117265) tailBranch62239 tailBranch65823

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65837 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31341107820) (Tr.node (17179869184, 30210872332) (Tr.node
    (17179869184, 29607211726) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29961882954) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550554103) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30600063667) (Tr.node (17179869184, 29753590777) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524333970) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30075714704) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29563035421) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40026588004)`. -/
def tailBranch65838 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40026588004) tailBranch62253 tailBranch65837

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65851 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31326326049) (Tr.node (17179869184, 30209445738) (Tr.node
    (17179869184, 29607192627) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29961676537) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550498095) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30599666687) (Tr.node (17179869184, 29753016311) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524332510) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30075163362) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29562835107) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40010156840)`. -/
def tailBranch65852 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40010156840) tailBranch62267 tailBranch65851

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65865 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31314679295) (Tr.node (17179869184, 30207749483) (Tr.node
    (17179869184, 29607173533) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29961418717) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550430628) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30599002604) (Tr.node (17179869184, 29752377647) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524332173) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30074498428) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29562658605) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993822616)`. -/
def tailBranch65866 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993822616) tailBranch62281 tailBranch65865

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65879 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31299945668) (Tr.node (17179869184, 30206324410) (Tr.node
    (17179869184, 29607162509) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29961103830) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550350644) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30598003698) (Tr.node (17179869184, 29751671427) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524331835) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30073709385) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29562482144) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993471332)`. -/
def tailBranch65880 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993471332) tailBranch62295 tailBranch65879

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65893 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31281773356) (Tr.node (17179869184, 30205146637) (Tr.node
    (17179869184, 29607157350) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29960726222) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550270677) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30597340474) (Tr.node (17179869184, 29751033137) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524331833) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30072785746) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29562327967) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993122096)`. -/
def tailBranch65894 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993122096) tailBranch62309 tailBranch65893

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65907 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31263627592) (Tr.node (17179869184, 30203969553) (Tr.node
    (17179869184, 29607152193) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29960348752) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550190726) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30596677804) (Tr.node (17179869184, 29750395043) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524331831) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30071862524) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29562173827) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39992774885)`. -/
def tailBranch65908 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39992774885) tailBranch62323 tailBranch65907

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65921 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31248948902) (Tr.node (17179869184, 30202547282) (Tr.node
    (17179869184, 29607147037) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29960034166) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550097211) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30596015688) (Tr.node (17179869184, 29749821366) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524331494) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30071074430) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29562040448) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39985154378)`. -/
def tailBranch65922 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39985154378) tailBranch62337 tailBranch65921

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65935 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31234291593) (Tr.node (17179869184, 30201125843) (Tr.node
    (17179869184, 29607145540) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29959776699) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550017291) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30595619531) (Tr.node (17179869184, 29749308642) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524330038) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30070410670) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29561926322) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39948286605)`. -/
def tailBranch65936 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39948286605) tailBranch62351 tailBranch65935

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65949 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31222716910) (Tr.node (17179869184, 30199950549) (Tr.node
    (17179869184, 29607140388) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29959570597) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549949894) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30595421131) (Tr.node (17179869184, 29748735338) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524329701) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30069747209) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29561793011) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39911628905)`. -/
def tailBranch65950 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39911628905) tailBranch62365 tailBranch65949

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65963 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31211159038) (Tr.node (17179869184, 30198775942) (Tr.node
    (17179869184, 29607135237) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29959364571) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549882512) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30595222896) (Tr.node (17179869184, 29748162210) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524329364) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30069084046) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29561659731) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39875178899)`. -/
def tailBranch65964 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39875178899) tailBranch62379 tailBranch65963

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65977 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31202305316) (Tr.node (17179869184, 30197823596) (Tr.node
    (17179869184, 29607124247) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29959107425) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549802647) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594828113) (Tr.node (17179869184, 29747589258) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524329362) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30068421181) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29561505796) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39867422529)`. -/
def tailBranch65978 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39867422529) tailBranch62393 tailBranch65977

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch65991 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31195789645) (Tr.node (17179869184, 30197070004) (Tr.node
    (17179869184, 29607113260) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29958850373) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549709247) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594630072) (Tr.node (17179869184, 29747016483) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524328912) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30067635089) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29561372574) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39867236843)`. -/
def tailBranch65992 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39867236843) tailBranch62407 tailBranch65991

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66005 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31186965145) (Tr.node (17179869184, 30196316851) (Tr.node
    (17179869184, 29607108110) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29958536629) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549629413) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594561417) (Tr.node (17179869184, 29746504475) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524328910) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30066715394) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29561239383) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39859665570)`. -/
def tailBranch66006 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39859665570) tailBranch62421 tailBranch66005

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66019 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31178153388) (Tr.node (17179869184, 30195564136) (Tr.node
    (17179869184, 29607102963) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29958222999) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549549596) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594492818) (Tr.node (17179869184, 29745992625) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524328908) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30065796113) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29561106223) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39852136244)`. -/
def tailBranch66020 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39852136244) tailBranch62435 tailBranch66019

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66033 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31169354337) (Tr.node (17179869184, 30194986355) (Tr.node
    (17179869184, 29607091988) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29957847127) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549482272) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594486506) (Tr.node (17179869184, 29745538067) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524328906) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30064733015) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29560952447) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39817736109)`. -/
def tailBranch66034 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39817736109) tailBranch62449 tailBranch66033

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66047 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31162866971) (Tr.node (17179869184, 30194560242) (Tr.node
    (17179869184, 29607073010) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29957403432) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549426372) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594480199) (Tr.node (17179869184, 29745026549) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524328456) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30063814495) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29560819344) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39737595750)`. -/
def tailBranch66048 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39737595750) tailBranch62463 tailBranch66047

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66061 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31158334557) (Tr.node (17179869184, 30194134377) (Tr.node
    (17179869184, 29607043860) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29957027810) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549359078) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594469689) (Tr.node (17179869184, 29744454749) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524326779) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30062752417) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29560705415) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39703372985)`. -/
def tailBranch66062 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39703372985) tailBranch62477 tailBranch66061

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66075 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31153808650) (Tr.node (17179869184, 30193708760) (Tr.node
    (17179869184, 29607014717) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29956652325) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549291798) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594459188) (Tr.node (17179869184, 29743883125) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524325102) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30061690815) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29560591512) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39669335710)`. -/
def tailBranch66076 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39669335710) tailBranch62491 tailBranch66075

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66089 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31150879658) (Tr.node (17179869184, 30193132604) (Tr.node
    (17179869184, 29606973239) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29956276976) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549235930) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594452944) (Tr.node (17179869184, 29743372042) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524324653) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30060773405) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29560495276) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39661549026)`. -/
def tailBranch66090 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39661549026) tailBranch62505 tailBranch66089

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66103 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31149198404) (Tr.node (17179869184, 30192707400) (Tr.node
    (17179869184, 29606944109) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29955963902) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549168680) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594446705) (Tr.node (17179869184, 29742861116) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524322977) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30059712819) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29560415212) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39628064923)`. -/
def tailBranch66104 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39628064923) tailBranch62519 tailBranch66103

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66117 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31148418680) (Tr.node (17179869184, 30192132006) (Tr.node
    (17179869184, 29606914986) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29955707418) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549112832) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594436291) (Tr.node (17179869184, 29742407276) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524319296) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30058796168) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29560319025) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39620272119)`. -/
def tailBranch66118 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39620272119) tailBranch62533 tailBranch66117

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66131 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31147640070) (Tr.node (17179869184, 30191556947) (Tr.node
    (17179869184, 29606885871) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29955451027) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549056996) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594425886) (Tr.node (17179869184, 29741953575) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524315616) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30057879927) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29560222861) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39612520656)`. -/
def tailBranch66132 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39612520656) tailBranch62547 tailBranch66131

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66145 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31145969047) (Tr.node (17179869184, 30190982220) (Tr.node
    (17179869184, 29606856764) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29955138337) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549001172) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594419709) (Tr.node (17179869184, 29741443155) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524309156) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30057096897) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29560142845) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39604810097)`. -/
def tailBranch66146 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39604810097) tailBranch62561 tailBranch66145

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66159 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31144300402) (Tr.node (17179869184, 30190557760) (Tr.node
    (17179869184, 29606837808) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29954825762) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548933986) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594409351) (Tr.node (17179869184, 29740989716) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524302696) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30056436515) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29560077489) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39572561351)`. -/
def tailBranch66160 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39572561351) tailBranch62575 tailBranch66159

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66173 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31143523055) (Tr.node (17179869184, 30190260704) (Tr.node
    (17179869184, 29606818857) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29954451396) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548878182) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594399001) (Tr.node (17179869184, 29740479627) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524299018) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30055888244) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29560025305) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39499450992)`. -/
def tailBranch66174 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39499450992) tailBranch62589 tailBranch66173

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66187 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31142746812) (Tr.node (17179869184, 30189963820) (Tr.node
    (17179869184, 29606799911) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29954077167) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548822390) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594388660) (Tr.node (17179869184, 29739969694) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524295340) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30055340218) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29559973132) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39426720428)`. -/
def tailBranch66188 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39426720428) tailBranch62603 tailBranch66187

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66201 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31141088249) (Tr.node (17179869184, 30189540256) (Tr.node
    (17179869184, 29606788936) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29953635680) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548776917) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594382574) (Tr.node (17179869184, 29739399853) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524293664) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30054792436) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29559907829) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39297944429)`. -/
def tailBranch66202 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39297944429) tailBranch62617 tailBranch66201

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66215 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31140313188) (Tr.node (17179869184, 30188967748) (Tr.node
    (17179869184, 29606783767) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29953194354) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548731453) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594372280) (Tr.node (17179869184, 29738890215) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524293212) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30054346082) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29559827928) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39225713605)`. -/
def tailBranch66216 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39225713605) tailBranch62631 tailBranch66215

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66229 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31140088464) (Tr.node (17179869184, 30188544593) (Tr.node
    (17179869184, 29606772800) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29952680323) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548675701) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594293519) (Tr.node (17179869184, 29738380732) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524293210) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30053990704) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29559762651) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39098580488)`. -/
def tailBranch66230 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39098580488) tailBranch62645 tailBranch66229

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66243 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31139864057) (Tr.node (17179869184, 30188121683) (Tr.node
    (17179869184, 29606761835) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29952166479) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548619960) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594214823) (Tr.node (17179869184, 29737871406) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524293207) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30053635483) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29559697390) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38972094362)`. -/
def tailBranch66244 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38972094362) tailBranch62659 tailBranch66243

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66257 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31139094279) (Tr.node (17179869184, 30187550351) (Tr.node
    (17179869184, 29606756668) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29951725582) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548564230) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594204495) (Tr.node (17179869184, 29737302319) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524292879) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30053189811) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29559632144) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38776825810)`. -/
def tailBranch66258 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38776825810) tailBranch62673 tailBranch66257

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66271 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31137456171) (Tr.node (17179869184, 30186979347) (Tr.node
    (17179869184, 29606745712) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29951212138) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548508513) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594198569) (Tr.node (17179869184, 29736670197) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524291451) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30052643532) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29559552328) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38582540984)`. -/
def tailBranch66272 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38582540984) tailBranch62687 tailBranch66271

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66285 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31135820364) (Tr.node (17179869184, 30186557010) (Tr.node
    (17179869184, 29606726820) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29950771535) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548463088) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594133397) (Tr.node (17179869184, 29736101439) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524290022) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30052198213) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29559487109) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38306383649)`. -/
def tailBranch66286 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38306383649) tailBranch62701 tailBranch66285

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66299 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31134186854) (Tr.node (17179869184, 30186134916) (Tr.node
    (17179869184, 29606707933) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29950331092) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548417672) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594068277) (Tr.node (17179869184, 29735532855) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524288594) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30051753093) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29559421905) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38031603663)`. -/
def tailBranch66300 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38031603663) tailBranch62715 tailBranch66299

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66313 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31133418427) (Tr.node (17179869184, 30185713065) (Tr.node
    (17179869184, 29606696981) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29949957825) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548381492) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594003211) (Tr.node (17179869184, 29734901353) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524285295) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30051207637) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29559342153) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37839467127)`. -/
def tailBranch66314 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37839467127) tailBranch62729 tailBranch66313

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66327 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31133191629) (Tr.node (17179869184, 30185143650) (Tr.node
    (17179869184, 29606678106) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29949646138) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548336098) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593997237) (Tr.node (17179869184, 29734203672) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524283868) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30050662423) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29559246395) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37714633271)`. -/
def tailBranch66328 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37714633271) tailBranch62743 tailBranch66327

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66341 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31132426328) (Tr.node (17179869184, 30184722205) (Tr.node
    (17179869184, 29606667159) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29949334564) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548280449) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593987194) (Tr.node (17179869184, 29733506204) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524283539) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30050217811) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29559166676) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37642198939)`. -/
def tailBranch66342 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37642198939) tailBranch62757 tailBranch66341

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66355 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131662095) (Tr.node (17179869184, 30184301002) (Tr.node
    (17179869184, 29606656214) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29949023102) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548224812) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593977158) (Tr.node (17179869184, 29732808948) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524283210) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30049773396) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29559086976) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37570118810)`. -/
def tailBranch66356 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37570118810) tailBranch62771 tailBranch66355

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66369 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131435188) (Tr.node (17179869184, 30183732751) (Tr.node
    (17179869184, 29606645272) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29948650445) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548179442) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593971244) (Tr.node (17179869184, 29732042347) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524282881) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30049229002) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558991293) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37535624757)`. -/
def tailBranch66370 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37535624757) tailBranch62785 tailBranch66369

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66383 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131428852) (Tr.node (17179869184, 30182995681) (Tr.node
    (17179869184, 29606626425) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29948211158) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548143289) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593961253) (Tr.node (17179869184, 29731345497) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524281455) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30048684848) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558895632) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37524855622)`. -/
def tailBranch66384 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37524855622) tailBranch62799 tailBranch66383

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66397 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131203099) (Tr.node (17179869184, 30182068099) (Tr.node
    (17179869184, 29606615487) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29947699819) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548107143) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593955371) (Tr.node (17179869184, 29730579385) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524278163) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30048240941) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558815980) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37514138387)`. -/
def tailBranch66398 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37514138387) tailBranch62813 tailBranch66397

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66411 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130977659) (Tr.node (17179869184, 30181141049) (Tr.node
    (17179869184, 29606604552) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29947188664) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548071005) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593949493) (Tr.node (17179869184, 29729813506) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524274872) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30047797230) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558736347) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37503472554)`. -/
def tailBranch66412 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37503472554) tailBranch62827 tailBranch66411

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66425 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130971174) (Tr.node (17179869184, 30180405040) (Tr.node
    (17179869184, 29606585724) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29946600102) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548043029) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593943620) (Tr.node (17179869184, 29728975175) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524271581) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30047253893) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558671244) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37502930838)`. -/
def tailBranch66426 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37502930838) tailBranch62841 tailBranch66425

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66439 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130964698) (Tr.node (17179869184, 30179669453) (Tr.node
    (17179869184, 29606556877) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29945928740) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548006907) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593933748) (Tr.node (17179869184, 29728209741) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524265657) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30046600950) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558619203) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37499798650)`. -/
def tailBranch66440 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37499798650) tailBranch62855 tailBranch66439

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66453 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130867420) (Tr.node (17179869184, 30178744224) (Tr.node
    (17179869184, 29606538057) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29945340574) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547961606) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593927906) (Tr.node (17179869184, 29727444541) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524256333) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30045948297) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558578759) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37499279262)`. -/
def tailBranch66454 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37499279262) tailBranch62869 tailBranch66453

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66467 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130770276) (Tr.node (17179869184, 30177819525) (Tr.node
    (17179869184, 29606519242) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29944752620) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547916313) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593922069) (Tr.node (17179869184, 29726679574) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524247011) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30045295932) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558538325) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37498762318)`. -/
def tailBranch66468 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37498762318) tailBranch62883 tailBranch66467

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66481 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130673266) (Tr.node (17179869184, 30176683962) (Tr.node
    (17179869184, 29606490424) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29944242252) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547860811) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593858719) (Tr.node (17179869184, 29725914839) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524241089) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30044753417) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558508018) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37495755268)`. -/
def tailBranch66482 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37495755268) tailBranch62897 tailBranch66481

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66495 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130576390) (Tr.node (17179869184, 30175549048) (Tr.node
    (17179869184, 29606461614) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29943654750) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547794068) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593852870) (Tr.node (17179869184, 29725219520) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524231771) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30044101680) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558467604) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37478414075)`. -/
def tailBranch66496 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37478414075) tailBranch62911 tailBranch66495

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66509 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130570299) (Tr.node (17179869184, 30174625704) (Tr.node
    (17179869184, 29606442809) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29943067461) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547738587) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593789692) (Tr.node (17179869184, 29724455272) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524225851) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30043330820) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558427200) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37435224331)`. -/
def tailBranch66510 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37435224331) tailBranch62925 tailBranch66509

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66523 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130564217) (Tr.node (17179869184, 30173702887) (Tr.node
    (17179869184, 29606424009) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29942480383) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547683117) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593726566) (Tr.node (17179869184, 29723691257) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524219933) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30042560300) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558386805) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37392234079)`. -/
def tailBranch66524 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37392234079) tailBranch62939 tailBranch66523

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66537 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130558143) (Tr.node (17179869184, 30172570167) (Tr.node
    (17179869184, 29606395227) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29941810928) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547627659) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593720688) (Tr.node (17179869184, 29722996531) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524214015) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30041909325) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558356520) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37312568161)`. -/
def tailBranch66538 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37312568161) tailBranch62953 tailBranch66537

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66551 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130342318) (Tr.node (17179869184, 30171648288) (Tr.node
    (17179869184, 29606376434) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29941053755) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547582411) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593714815) (Tr.node (17179869184, 29722233001) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524210725) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30041367731) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558316146) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37185493764)`. -/
def tailBranch66552 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37185493764) tailBranch62967 tailBranch66551

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66565 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130336178) (Tr.node (17179869184, 30170726934) (Tr.node
    (17179869184, 29606347671) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29940384751) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547526978) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593705318) (Tr.node (17179869184, 29721397465) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524204810) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30040925381) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558285873) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37000576351)`. -/
def tailBranch66566 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37000576351) tailBranch62981 tailBranch66565

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66579 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130330046) (Tr.node (17179869184, 30169806104) (Tr.node
    (17179869184, 29606318915) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29939715988) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547471556) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593695829) (Tr.node (17179869184, 29720562182) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524198896) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30040483227) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558255606) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36816497568)`. -/
def tailBranch66580 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36816497568) tailBranch62995 tailBranch66579

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66593 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130116079) (Tr.node (17179869184, 30169073802) (Tr.node
    (17179869184, 29606300133) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29939047465) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547404927) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593690012) (Tr.node (17179869184, 29719651741) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524192983) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30040130131) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558233981) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36565069206)`. -/
def tailBranch66594 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36565069206) tailBranch63009 tailBranch66593

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66607 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130109882) (Tr.node (17179869184, 30168154133) (Tr.node
    (17179869184, 29606271395) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29938291479) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547349526) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593627679) (Tr.node (17179869184, 29718741577) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524183685) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30039856023) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558203730) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36382363349)`. -/
def tailBranch66608 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36382363349) tailBranch63023 tailBranch66607

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66621 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130103693) (Tr.node (17179869184, 30167026027) (Tr.node
    (17179869184, 29606242665) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29937535764) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547304315) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593621851) (Tr.node (17179869184, 29717753113) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524177774) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30039503274) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558182113) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36256965421)`. -/
def tailBranch66622 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36256965421) tailBranch63037 tailBranch66621

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66635 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130097512) (Tr.node (17179869184, 30165898562) (Tr.node
    (17179869184, 29606213942) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29936780320) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547259113) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593616027) (Tr.node (17179869184, 29716764950) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524171863) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30039150681) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558160500) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36132126061)`. -/
def tailBranch66636 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36132126061) tailBranch63051 tailBranch66635

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66649 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130005929) (Tr.node (17179869184, 30164980234) (Tr.node
    (17179869184, 29606195172) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29936112666) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547213920) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593553982) (Tr.node (17179869184, 29715855567) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524162572) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30038876870) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558146068) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36007840313)`. -/
def tailBranch66650 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36007840313) tailBranch63065 tailBranch66649

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66663 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129914470) (Tr.node (17179869184, 30164249407) (Tr.node
    (17179869184, 29606184242) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29935357797) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547158572) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593491986) (Tr.node (17179869184, 29715021647) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524153282) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30038671836) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558137368) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35829168689)`. -/
def tailBranch66664 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35829168689) tailBranch63079 tailBranch66663

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66677 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129908475) (Tr.node (17179869184, 30163684518) (Tr.node
    (17179869184, 29606179043) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29934690591) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547092044) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593430040) (Tr.node (17179869184, 29714259880) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524147374) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30038466893) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558122943) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35705756599)`. -/
def tailBranch66678 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35705756599) tailBranch63093 tailBranch66677

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66691 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129902488) (Tr.node (17179869184, 30163119949) (Tr.node
    (17179869184, 29606173845) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29934023625) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547025530) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593368144) (Tr.node (17179869184, 29713498344) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524141467) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30038262040) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558108522) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35582884607)`. -/
def tailBranch66692 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35582884607) tailBranch63107 tailBranch66691

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66705 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129695072) (Tr.node (17179869184, 30162699669) (Tr.node
    (17179869184, 29606162927) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29933269632) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546946819) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593362259) (Tr.node (17179869184, 29712805614) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524132184) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30038057277) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558094104) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35504360313)`. -/
def tailBranch66706 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35504360313) tailBranch63121 tailBranch66705

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66719 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129002071) (Tr.node (17179869184, 30162402297) (Tr.node
    (17179869184, 29606157731) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29932515910) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546880331) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593353216) (Tr.node (17179869184, 29712178394) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524122903) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30037911166) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558085409) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35460041032)`. -/
def tailBranch66720 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35460041032) tailBranch63135 tailBranch66719

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66733 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31127541622) (Tr.node (17179869184, 30161982568) (Tr.node
    (17179869184, 29606146821) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29931669961) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546801655) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593282128) (Tr.node (17179869184, 29711551365) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524116998) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30037706610) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558071000) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35440040791)`. -/
def tailBranch66734 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35440040791) tailBranch63149 tailBranch66733

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66747 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31126083136) (Tr.node (17179869184, 30161563077) (Tr.node
    (17179869184, 29606135914) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29930824316) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546722995) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593211097) (Tr.node (17179869184, 29710924525) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524111095) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30037502144) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558056593) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35420126572)`. -/
def tailBranch66748 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35420126572) tailBranch63163 tailBranch66747

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66761 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31125391244) (Tr.node (17179869184, 30161266082) (Tr.node
    (17179869184, 29606130719) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29929978973) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546631136) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30593019629) (Tr.node (17179869184, 29710232694) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524101820) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30037356179) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558042190) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35414789905)`. -/
def tailBranch66762 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35414789905) tailBranch63177 tailBranch66761

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66775 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31125182461) (Tr.node (17179869184, 30161070384) (Tr.node
    (17179869184, 29606119819) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29929036295) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546539295) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30592948638) (Tr.node (17179869184, 29709472709) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524088417) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30037258840) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558020648) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35409475997)`. -/
def tailBranch66776 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35409475997) tailBranch63191 tailBranch66775

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66789 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124973956) (Tr.node (17179869184, 30160773788) (Tr.node
    (17179869184, 29606101128) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29927991057) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546433243) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30592939502) (Tr.node (17179869184, 29708781276) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524075016) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30037113025) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29558006250) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35389976171)`. -/
def tailBranch66790 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35389976171) tailBranch63205 tailBranch66789

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66803 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124765731) (Tr.node (17179869184, 30160477359) (Tr.node
    (17179869184, 29606082443) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29926946192) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546327212) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30592930373) (Tr.node (17179869184, 29708090053) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524061618) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30036967274) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557991855) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35370558798)`. -/
def tailBranch66804 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35370558798) tailBranch63219 tailBranch66803

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66817 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124758684) (Tr.node (17179869184, 30160181097) (Tr.node
    (17179869184, 29606053889) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29925793627) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546205961) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30592859695) (Tr.node (17179869184, 29707330799) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524043340) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30036763394) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557983166) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35328489401)`. -/
def tailBranch66818 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35328489401) tailBranch63233 tailBranch66817

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66831 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124751646) (Tr.node (17179869184, 30159985687) (Tr.node
    (17179869184, 29606025344) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29924749471) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546068475) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30592669693) (Tr.node (17179869184, 29706639973) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524019428) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30036559603) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557968780) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35309157917)`. -/
def tailBranch66832 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35309157917) tailBranch63247 tailBranch66831

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66845 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124545152) (Tr.node (17179869184, 30159790387) (Tr.node
    (17179869184, 29605984859) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29923705688) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29545913743) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30592302869) (Tr.node (17179869184, 29706014305) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523989129) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30036413996) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557954397) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35303752979)`. -/
def tailBranch66846 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35303752979) tailBranch63261 tailBranch66845

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66859 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124338933) (Tr.node (17179869184, 30159595197) (Tr.node
    (17179869184, 29605944385) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29922662278) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29545759043) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30591936334) (Tr.node (17179869184, 29705388825) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523958835) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30036268454) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557940017) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298370515)`. -/
def tailBranch66860 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298370515) tailBranch63275 tailBranch66859

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66873 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124331758) (Tr.node (17179869184, 30159299789) (Tr.node
    (17179869184, 29605903922) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29921511478) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29545586093) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30591746549) (Tr.node (17179869184, 29704825204) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523921404) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30036171260) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557918522) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298293179)`. -/
def tailBranch66874 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298293179) tailBranch63289 tailBranch66873

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66887 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124126528) (Tr.node (17179869184, 30158883621) (Tr.node
    (17179869184, 29605875398) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29920248110) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29545413179) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30591675722) (Tr.node (17179869184, 29704200121) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523891120) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30036112659) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557897032) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298216161)`. -/
def tailBranch66888 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298216161) tailBranch63303 tailBranch66887

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66901 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124119289) (Tr.node (17179869184, 30158588483) (Tr.node
    (17179869184, 29605856725) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29918867011) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29545240300) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30591486353) (Tr.node (17179869184, 29703510437) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523853704) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30036015569) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557867009) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298139460)`. -/
def tailBranch66902 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298139460) tailBranch63317 tailBranch66901

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66915 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124112060) (Tr.node (17179869184, 30158293511) (Tr.node
    (17179869184, 29605838058) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29917486403) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29545067457) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30591297133) (Tr.node (17179869184, 29702820961) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523816295) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035918522) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557836994) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298063073)`. -/
def tailBranch66916 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298063073) tailBranch63331 tailBranch66915

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66929 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123908520) (Tr.node (17179869184, 30158098617) (Tr.node
    (17179869184, 29605827156) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29916224305) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29544875379) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30591108062) (Tr.node (17179869184, 29702063790) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523786026) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035859967) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557815515) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35297986997)`. -/
def tailBranch66930 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35297986997) tailBranch63345 tailBranch66929

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66943 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123901227) (Tr.node (17179869184, 30157903832) (Tr.node
    (17179869184, 29605808501) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29914844725) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29544702603) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30591037246) (Tr.node (17179869184, 29701235799) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523748632) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035830212) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557785515) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35295096646)`. -/
def tailBranch66944 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35295096646) tailBranch63359 tailBranch66943

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66957 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123698656) (Tr.node (17179869184, 30157609479) (Tr.node
    (17179869184, 29605797603) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29913583484) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29544510609) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30590848587) (Tr.node (17179869184, 29700479064) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523703366) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035800470) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557764044) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35295025506)`. -/
def tailBranch66958 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35295025506) tailBranch63373 tailBranch66957

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66971 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123496351) (Tr.node (17179869184, 30157315292) (Tr.node
    (17179869184, 29605786708) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29912322692) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29544318653) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30590660077) (Tr.node (17179869184, 29699722556) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523658108) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035770741) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557742578) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35294954652)`. -/
def tailBranch66972 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35294954652) tailBranch63387 tailBranch66971

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66985 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31122835720) (Tr.node (17179869184, 30157120734) (Tr.node
    (17179869184, 29605768071) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29911062350) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29544106483) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30590297733) (Tr.node (17179869184, 29698966276) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523620733) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035760114) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557712603) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35290090666)`. -/
def tailBranch66986 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35290090666) tailBranch63401 tailBranch66985

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch66999 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31121455452) (Tr.node (17179869184, 30156826937) (Tr.node
    (17179869184, 29605749440) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29909684861) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29543914602) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30589935674) (Tr.node (17179869184, 29698277925) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523575493) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035758970) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557672707) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285246096)`. -/
def tailBranch67000 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285246096) tailBranch63415 tailBranch66999

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67013 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31120795780) (Tr.node (17179869184, 30156413668) (Tr.node
    (17179869184, 29605721014) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29908425374) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29543702523) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30589573898) (Tr.node (17179869184, 29697654270) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523521643) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035757827) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557632821) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285167704)`. -/
def tailBranch67014 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285167704) tailBranch63429 tailBranch67013

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67027 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31120136971) (Tr.node (17179869184, 30156000630) (Tr.node
    (17179869184, 29605692595) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29907166335) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29543490488) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30589212406) (Tr.node (17179869184, 29697030802) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523467802) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035756685) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557592943) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285089622)`. -/
def tailBranch67028 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285089622) tailBranch63443 tailBranch67027

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41851769587)`. -/
def tailBranch67029 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41851769587) tailBranch67028 tailBranch65236

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67041 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31119479023) (Tr.node (17179869184, 30155448115) (Tr.node
    (17179869184, 29605673973) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29906019857) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29543298718) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30589024178) (Tr.node (17179869184, 29696407521) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523413972) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035755437) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557541744) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35280368197)`. -/
def tailBranch67042 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35280368197) tailBranch63457 tailBranch67041

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41827019801)`. -/
def tailBranch67043 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41827019801) tailBranch67042 tailBranch65250

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67055 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31119275751) (Tr.node (17179869184, 30154736060) (Tr.node
    (17179869184, 29605645572) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29904980595) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29543086774) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30588836097) (Tr.node (17179869184, 29695720058) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523350791) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30035754298) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29557490558) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35263953968)`. -/
def tailBranch67056 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35263953968) tailBranch63471 tailBranch67055

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802465666)`. -/
def tailBranch67057 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802465666) tailBranch67056 tailBranch65264

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35259237548)`. -/
def tailBranch67069 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35259237548) (Tr.node (17179869184, 31119267377) (Tr.node (17179869184,
    30154024402) (Tr.node (17179869184, 29605626958) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29904043217) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29542853656) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30588764942) (Tr.node (17179869184,
    29694965308) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523287622) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035753159) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557450703) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67070 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67069 tailBranch63485

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67071 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65278 tailBranch67070

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35254539516)`. -/
def tailBranch67083 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35254539516) (Tr.node (17179869184, 31119259013) (Tr.node (17179869184,
    30153313142) (Tr.node (17179869184, 29605608349) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29903106172) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29542620586) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30588693842) (Tr.node (17179869184,
    29694210785) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523224464) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035752020) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557410857) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67084 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67083 tailBranch63499

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67085 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65292 tailBranch67084

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35254441362)`. -/
def tailBranch67097 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35254441362) (Tr.node (17179869184, 31119057372) (Tr.node (17179869184,
    30152761609) (Tr.node (17179869184, 29605597460) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29902169460) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29542408764) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30588683808) (Tr.node (17179869184,
    29693523901) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523151220) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035741479) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557380918) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67098 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67097 tailBranch63513

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67099 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65306 tailBranch67098

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35252110978)`. -/
def tailBranch67111 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35252110978) (Tr.node (17179869184, 31119048945) (Tr.node (17179869184,
    30152349376) (Tr.node (17179869184, 29605578863) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29901329174) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29542217167) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30588612888) (Tr.node (17179869184,
    29692837224) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523067146) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035712054) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557341093) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67112 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67111 tailBranch63527

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67113 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65320 tailBranch67112

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35252017954)`. -/
def tailBranch67125 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35252017954) (Tr.node (17179869184, 31118978974) (Tr.node (17179869184,
    30152056080) (Tr.node (17179869184, 29605560271) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29900393162) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29542005436) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30588602844) (Tr.node (17179869184,
    29692214934) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522993927) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035654288) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557289979) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67126 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67125 tailBranch63541

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67127 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65334 tailBranch67126

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35251925288)`. -/
def tailBranch67139 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35251925288) (Tr.node (17179869184, 31118909093) (Tr.node (17179869184,
    30151762947) (Tr.node (17179869184, 29605541683) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29899457480) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29541793749) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30588592807) (Tr.node (17179869184,
    29691592831) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522920721) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035596548) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557238876) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67140 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67139 tailBranch63555

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67141 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65348 tailBranch67140

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35251832976)`. -/
def tailBranch67153 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35251832976) (Tr.node (17179869184, 31118900866) (Tr.node (17179869184,
    30151568355) (Tr.node (17179869184, 29605530801) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29898421055) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29541582105) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30588522190) (Tr.node (17179869184,
    29691031874) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522857614) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035567140) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557175090) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67154 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67153 tailBranch63569

end TernaryGoldbach.MinorArcs.G2TailNum
