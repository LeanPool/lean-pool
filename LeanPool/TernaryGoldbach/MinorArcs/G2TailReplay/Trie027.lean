/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie026
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33525350338)`. -/
def tailBranch104701 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33525350338) (Tr.node (17179869184, 31061185174) (Tr.node (17179869184,
    30141904866) (Tr.node (17179869184, 29595823116) (Tr.node (17179869184, 29449345887) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503158909) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29802068757) (Tr.node (17179869184, 29462539506) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525100700) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30468449644) (Tr.node (17179869184, 29635817455) (Tr.node (17179869184,
    29450573850) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516808954) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30014327829) (Tr.node (17179869184, 29488255654)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552831671) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33525345514)`. -/
def tailBranch104715 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33525345514) (Tr.node (17179869184, 31060878780) (Tr.node (17179869184,
    30141852081) (Tr.node (17179869184, 29595676856) (Tr.node (17179869184, 29449323252) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503157997) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29801637222) (Tr.node (17179869184, 29462451521) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525084503) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30465414163) (Tr.node (17179869184, 29635384687) (Tr.node (17179869184,
    29450562295) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516764692) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30013867082) (Tr.node (17179869184, 29488235708)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552826894) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524462047)`. -/
def tailBranch104729 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524462047) (Tr.node (17179869184, 31060806251) (Tr.node (17179869184,
    30141832736) (Tr.node (17179869184, 29595530633) (Tr.node (17179869184, 29449297340) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503155829) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29801140852) (Tr.node (17179869184, 29462371041) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525073345) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30462862419) (Tr.node (17179869184, 29635000010) (Tr.node (17179869184,
    29450553105) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516727948) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30013488763) (Tr.node (17179869184, 29488211471)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552817956) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524457603)`. -/
def tailBranch104743 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524457603) (Tr.node (17179869184, 31060500888) (Tr.node (17179869184,
    30141813401) (Tr.node (17179869184, 29595360195) (Tr.node (17179869184, 29449274710) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503151874) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29800575160) (Tr.node (17179869184, 29462283082) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525066288) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30459831599) (Tr.node (17179869184, 29634567507) (Tr.node (17179869184,
    29450546010) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516683704) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30013184696) (Tr.node (17179869184, 29488182528)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552809019) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524453171)`. -/
def tailBranch104757 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524453171) (Tr.node (17179869184, 31059803242) (Tr.node (17179869184,
    30141811044) (Tr.node (17179869184, 29595189799) (Tr.node (17179869184, 29449248805) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503145597) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29800079104) (Tr.node (17179869184, 29462187313) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525059233) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30456281281) (Tr.node (17179869184, 29634084405) (Tr.node (17179869184,
    29450536823) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516646972) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30012946727) (Tr.node (17179869184, 29488148462)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552794634) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524448750)`. -/
def tailBranch104771 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524448750) (Tr.node (17179869184, 31059106370) (Tr.node (17179869184,
    30141808687) (Tr.node (17179869184, 29595019447) (Tr.node (17179869184, 29449222903) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503139321) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29799583217) (Tr.node (17179869184, 29462091558) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525052179) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30452733477) (Tr.node (17179869184, 29633601444) (Tr.node (17179869184,
    29450527637) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516610247) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30012708856) (Tr.node (17179869184, 29488114402)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552780253) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33523588741)`. -/
def tailBranch104785 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33523588741) (Tr.node (17179869184, 31057860139) (Tr.node (17179869184,
    30141806333) (Tr.node (17179869184, 29594873354) (Tr.node (17179869184, 29449200281) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503133047) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29799152308) (Tr.node (17179869184, 29462003634) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525041033) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30449188182) (Tr.node (17179869184, 29633169287) (Tr.node (17179869184,
    29450520544) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516566029) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30012405220) (Tr.node (17179869184, 29488085470)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552771320) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33523584673)`. -/
def tailBranch104799 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33523584673) (Tr.node (17179869184, 31057164290) (Tr.node (17179869184,
    30141803979) (Tr.node (17179869184, 29594749646) (Tr.node (17179869184, 29449174386) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503123921) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29798721544) (Tr.node (17179869184, 29461907907) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525029889) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30446164872) (Tr.node (17179869184, 29632785085) (Tr.node (17179869184,
    29450511361) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516513628) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30012027869) (Tr.node (17179869184, 29488056543)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552766544) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33522482480)`. -/
def tailBranch104813 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33522482480) (Tr.node (17179869184, 31056858892) (Tr.node (17179869184,
    30141802242) (Tr.node (17179869184, 29594625969) (Tr.node (17179869184, 29449144997) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503111411) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29798351119) (Tr.node (17179869184, 29461812193) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525022838) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30442624968) (Tr.node (17179869184, 29632445993) (Tr.node (17179869184,
    29450504269) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516469426) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30011650671) (Tr.node (17179869184, 29488032324)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552764633) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33521383094)`. -/
def tailBranch104827 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33521383094) (Tr.node (17179869184, 31056553832) (Tr.node (17179869184,
    30141800506) (Tr.node (17179869184, 29594502323) (Tr.node (17179869184, 29449115612) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503098904) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29797980818) (Tr.node (17179869184, 29461716493) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525015788) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30439087563) (Tr.node (17179869184, 29632107000) (Tr.node (17179869184,
    29450497178) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516425231) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30011273629) (Tr.node (17179869184, 29488008108)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552762722) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33517279116)`. -/
def tailBranch104841 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33517279116) (Tr.node (17179869184, 31055861322) (Tr.node (17179869184,
    30141783162) (Tr.node (17179869184, 29594399172) (Tr.node (17179869184, 29449086231) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503086399) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29797550535) (Tr.node (17179869184, 29461612666) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525004653) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30434994455) (Tr.node (17179869184, 29631768104) (Tr.node (17179869184,
    29450491908) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516372862) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30010815074) (Tr.node (17179869184, 29487988180)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552760811) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33508290021)`. -/
def tailBranch104855 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33508290021) (Tr.node (17179869184, 31055556593) (Tr.node (17179869184,
    30141781424) (Tr.node (17179869184, 29594296048) (Tr.node (17179869184, 29449060347) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503077278) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29797055813) (Tr.node (17179869184, 29461508853) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524997605) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30430305992) (Tr.node (17179869184, 29631384386) (Tr.node (17179869184,
    29450488188) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516328682) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30010438308) (Tr.node (17179869184, 29487963972)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552756041) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33492563925)`. -/
def tailBranch104869 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33492563925) (Tr.node (17179869184, 31055482342) (Tr.node (17179869184,
    30141779099) (Tr.node (17179869184, 29594211544) (Tr.node (17179869184, 29449034466) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503068157) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29796492207) (Tr.node (17179869184, 29461413191) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524993714) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30426218245) (Tr.node (17179869184, 29631045673) (Tr.node (17179869184,
    29450482919) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516276333) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30010135247) (Tr.node (17179869184, 29487944050)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552751273) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33476877491)`. -/
def tailBranch104883 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33476877491) (Tr.node (17179869184, 31055408174) (Tr.node (17179869184,
    30141776775) (Tr.node (17179869184, 29594127061) (Tr.node (17179869184, 29449008589) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503059039) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29795928791) (Tr.node (17179869184, 29461317543) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524989823) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30422133375) (Tr.node (17179869184, 29630707058) (Tr.node (17179869184,
    29450477651) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516223994) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30009832310) (Tr.node (17179869184, 29487924130)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552746505) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33467927060)`. -/
def tailBranch104897 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33467927060) (Tr.node (17179869184, 31055334086) (Tr.node (17179869184,
    30141757743) (Tr.node (17179869184, 29594059331) (Tr.node (17179869184, 29448979224) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503052768) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29795292103) (Tr.node (17179869184, 29461229709) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524982781) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30418051379) (Tr.node (17179869184, 29630410595) (Tr.node (17179869184,
    29450473932) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516171664) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30009456070) (Tr.node (17179869184, 29487908076)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552737599) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33452338459)`. -/
def tailBranch104911 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33452338459) (Tr.node (17179869184, 31055031708) (Tr.node (17179869184,
    30141755418) (Tr.node (17179869184, 29593974896) (Tr.node (17179869184, 29448953352) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503046499) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29794729044) (Tr.node (17179869184, 29461149354) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524971662) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30413972253) (Tr.node (17179869184, 29630153461) (Tr.node (17179869184,
    29450468666) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516127512) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30009153353) (Tr.node (17179869184, 29487895470)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552732833) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33443418484)`. -/
def tailBranch104925 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33443418484) (Tr.node (17179869184, 31054957617) (Tr.node (17179869184,
    30141753093) (Tr.node (17179869184, 29593907196) (Tr.node (17179869184, 29448923994) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503037386) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29794235046) (Tr.node (17179869184, 29461061546) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524955541) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30410449608) (Tr.node (17179869184, 29629932838) (Tr.node (17179869184,
    29450464948) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516090841) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30008777451) (Tr.node (17179869184, 29487882866)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552723932) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33434520781)`. -/
def tailBranch104939 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33434520781) (Tr.node (17179869184, 31054883608) (Tr.node (17179869184,
    30141750769) (Tr.node (17179869184, 29593839513) (Tr.node (17179869184, 29448894640) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503028274) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29793741214) (Tr.node (17179869184, 29460973750) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524939423) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30406929435) (Tr.node (17179869184, 29629712279) (Tr.node (17179869184,
    29450461230) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516054176) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30008401704) (Tr.node (17179869184, 29487870264)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552715034) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33430401233)`. -/
def tailBranch104953 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33430401233) (Tr.node (17179869184, 31054582889) (Tr.node (17179869184,
    30141749064) (Tr.node (17179869184, 29593786704) (Tr.node (17179869184, 29448868778) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503015791) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29793247549) (Tr.node (17179869184, 29460878176) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524928309) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30403411732) (Tr.node (17179869184, 29629455388) (Tr.node (17179869184,
    29450457513) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516024293) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30008099300) (Tr.node (17179869184, 29487860690)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552710269) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33429232313)`. -/
def tailBranch104967 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33429232313) (Tr.node (17179869184, 31053903738) (Tr.node (17179869184,
    30141731983) (Tr.node (17179869184, 29593746921) (Tr.node (17179869184, 29448842918) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503006682) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29792818300) (Tr.node (17179869184, 29460790404) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524912199) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30400407609) (Tr.node (17179869184, 29629198572) (Tr.node (17179869184,
    29450455075) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516000497) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30007797020) (Tr.node (17179869184, 29487848092)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552701375) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33425142671)`. -/
def tailBranch104981 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33425142671) (Tr.node (17179869184, 31053603345) (Tr.node (17179869184,
    30141683581) (Tr.node (17179869184, 29593707148) (Tr.node (17179869184, 29448813576) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503000415) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29792324990) (Tr.node (17179869184, 29460694858) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524901088) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30397875926) (Tr.node (17179869184, 29628941829) (Tr.node (17179869184,
    29450451359) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515982094) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30007421796) (Tr.node (17179869184, 29487832056)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552696612) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33421063140)`. -/
def tailBranch104995 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33421063140) (Tr.node (17179869184, 31053303281) (Tr.node (17179869184,
    30141635204) (Tr.node (17179869184, 29593667385) (Tr.node (17179869184, 29448784237) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502994150) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29791831847) (Tr.node (17179869184, 29460599325) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524889980) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30395346015) (Tr.node (17179869184, 29628685161) (Tr.node (17179869184,
    29450447644) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515963695) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30007046724) (Tr.node (17179869184, 29487816023)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552691850) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33416993669)`. -/
def tailBranch105009 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33416993669) (Tr.node (17179869184, 31052627338) (Tr.node (17179869184,
    30141539662) (Tr.node (17179869184, 29593614640) (Tr.node (17179869184, 29448754902) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502990196) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29791402990) (Tr.node (17179869184, 29460511588) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524878874) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30393246985) (Tr.node (17179869184, 29628464878) (Tr.node (17179869184,
    29450445206) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515945298) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30006744757) (Tr.node (17179869184, 29487796139)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552689937) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33415821275)`. -/
def tailBranch105023 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33415821275) (Tr.node (17179869184, 31051952131) (Tr.node (17179869184,
    30141381134) (Tr.node (17179869184, 29593547091) (Tr.node (17179869184, 29448729054) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502983933) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29791033894) (Tr.node (17179869184, 29460431314) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524871837) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30390720925) (Tr.node (17179869184, 29628278184) (Tr.node (17179869184,
    29450443777) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515926905) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30006370022) (Tr.node (17179869184, 29487776259)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552689596) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33411780977)`. -/
def tailBranch105037 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33411780977) (Tr.node (17179869184, 31051652392) (Tr.node (17179869184,
    30141143846) (Tr.node (17179869184, 29593494369) (Tr.node (17179869184, 29448706472) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502977671) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29790605347) (Tr.node (17179869184, 29460358168) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524867943) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30388196630) (Tr.node (17179869184, 29628091543) (Tr.node (17179869184,
    29450442349) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515913206) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30006068273) (Tr.node (17179869184, 29487752117)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552687684) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33407750569)`. -/
def tailBranch105051 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33407750569) (Tr.node (17179869184, 31051352979) (Tr.node (17179869184,
    30140906680) (Tr.node (17179869184, 29593441660) (Tr.node (17179869184, 29448683894) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502971410) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29790176944) (Tr.node (17179869184, 29460285033) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524864050) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30385674096) (Tr.node (17179869184, 29627904955) (Tr.node (17179869184,
    29450440921) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515899510) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30005766647) (Tr.node (17179869184, 29487727979)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552685773) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33406576970)`. -/
def tailBranch105065 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33406576970) (Tr.node (17179869184, 31050680944) (Tr.node (17179869184,
    30140575131) (Tr.node (17179869184, 29593388964) (Tr.node (17179869184, 29448664359) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502962315) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29789684743) (Tr.node (17179869184, 29460211907) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524857019) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30383580070) (Tr.node (17179869184, 29627718421) (Tr.node (17179869184,
    29450440233) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515889815) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30005465144) (Tr.node (17179869184, 29487699170)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552681020) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33406550215)`. -/
def tailBranch105079 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33406550215) (Tr.node (17179869184, 31049488970) (Tr.node (17179869184,
    30140338164) (Tr.node (17179869184, 29593349243) (Tr.node (17179869184, 29448647647) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502949860) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29789192708) (Tr.node (17179869184, 29460145574) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524853127) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30381874177) (Tr.node (17179869184, 29627498495) (Tr.node (17179869184,
    29450439546) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515876124) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30005228577) (Tr.node (17179869184, 29487665277)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552672155) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33405387139)`. -/
def tailBranch105093 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33405387139) (Tr.node (17179869184, 31047630696) (Tr.node (17179869184,
    30140179861) (Tr.node (17179869184, 29593296577) (Tr.node (17179869184, 29448630938) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502940767) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29788632541) (Tr.node (17179869184, 29460085699) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524851453) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30380516212) (Tr.node (17179869184, 29627278632) (Tr.node (17179869184,
    29450439331) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515866432) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30004927347) (Tr.node (17179869184, 29487636475)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552657908) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33404226882)`. -/
def tailBranch105107 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33404226882) (Tr.node (17179869184, 31045774432) (Tr.node (17179869184,
    30140021639) (Tr.node (17179869184, 29593243925) (Tr.node (17179869184, 29448614230) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502931676) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29788072563) (Tr.node (17179869184, 29460025833) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524849779) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30379159191) (Tr.node (17179869184, 29627058832) (Tr.node (17179869184,
    29450439116) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515856741) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30004626239) (Tr.node (17179869184, 29487607678)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552643664) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33400289430)`. -/
def tailBranch105121 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33400289430) (Tr.node (17179869184, 31043920174) (Tr.node (17179869184,
    30139926151) (Tr.node (17179869184, 29593204227) (Tr.node (17179869184, 29448600124) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502919228) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29787580979) (Tr.node (17179869184, 29459959529) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524849399) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30377457368) (Tr.node (17179869184, 29626872485) (Tr.node (17179869184,
    29450438901) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515843060) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30004389911) (Tr.node (17179869184, 29487583555)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552629424) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33396361476)`. -/
def tailBranch105135 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33396361476) (Tr.node (17179869184, 31041257871) (Tr.node (17179869184,
    30139830712) (Tr.node (17179869184, 29593175653) (Tr.node (17179869184, 29448583421) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502902898) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29787153296) (Tr.node (17179869184, 29459899679) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524849020) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30375372311) (Tr.node (17179869184, 29626652821) (Tr.node (17179869184,
    29450438892) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515824703) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30004210483) (Tr.node (17179869184, 29487554768)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552620563) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33388058916)`. -/
def tailBranch105149 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33388058916) (Tr.node (17179869184, 31038598438) (Tr.node (17179869184,
    30139782166) (Tr.node (17179869184, 29593135978) (Tr.node (17179869184, 29448563903) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502890454) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29786725756) (Tr.node (17179869184, 29459845950) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524849017) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30373672598) (Tr.node (17179869184, 29626397124) (Tr.node (17179869184,
    29450438820) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515806348) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30004080093) (Tr.node (17179869184, 29487530651)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552615811) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33379776290)`. -/
def tailBranch105163 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33379776290) (Tr.node (17179869184, 31035941870) (Tr.node (17179869184,
    30139733645) (Tr.node (17179869184, 29593096313) (Tr.node (17179869184, 29448544387) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502878011) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29786298360) (Tr.node (17179869184, 29459792229) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524849013) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30371974066) (Tr.node (17179869184, 29626141500) (Tr.node (17179869184,
    29450438749) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515787998) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30003949757) (Tr.node (17179869184, 29487506539)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552611059) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33365563958)`. -/
def tailBranch105177 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33365563958) (Tr.node (17179869184, 31034093219) (Tr.node (17179869184,
    30139685149) (Tr.node (17179869184, 29593043743) (Tr.node (17179869184, 29448521839) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502861690) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29785930301) (Tr.node (17179869184, 29459744296) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524849009) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30369893907) (Tr.node (17179869184, 29625847152) (Tr.node (17179869184,
    29450438349) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515769650) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30003770590) (Tr.node (17179869184, 29487482430)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552602206) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33357308624)`. -/
def tailBranch105191 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33357308624) (Tr.node (17179869184, 31031443303) (Tr.node (17179869184,
    30139589989) (Tr.node (17179869184, 29593004095) (Tr.node (17179869184, 29448496039) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502845372) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29785617109) (Tr.node (17179869184, 29459696369) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524848463) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30368197478) (Tr.node (17179869184, 29625591664) (Tr.node (17179869184,
    29450438277) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515745949) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30003591495) (Tr.node (17179869184, 29487453662)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552587990) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33353385190)`. -/
def tailBranch105205 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33353385190) (Tr.node (17179869184, 31028796232) (Tr.node (17179869184,
    30139541523) (Tr.node (17179869184, 29592951555) (Tr.node (17179869184, 29448473496) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502824654) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29785304023) (Tr.node (17179869184, 29459648449) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524848459) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30366845237) (Tr.node (17179869184, 29625372265) (Tr.node (17179869184,
    29450438206) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515716212) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30003355914) (Tr.node (17179869184, 29487419825)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552579140) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33349471087)`. -/
def tailBranch105219 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33349471087) (Tr.node (17179869184, 31026152000) (Tr.node (17179869184,
    30139493081) (Tr.node (17179869184, 29592899029) (Tr.node (17179869184, 29448450956) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502803939) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29784991042) (Tr.node (17179869184, 29459600536) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524848455) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30365493933) (Tr.node (17179869184, 29625152929) (Tr.node (17179869184,
    29450438134) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515686480) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30003120427) (Tr.node (17179869184, 29487385994)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552570292) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33348275632)`. -/
def tailBranch105233 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33348275632) (Tr.node (17179869184, 31022569011) (Tr.node (17179869184,
    30139398123) (Tr.node (17179869184, 29592846515) (Tr.node (17179869184, 29448431451) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502787627) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29784728405) (Tr.node (17179869184, 29459546856) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524848078) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30364143563) (Tr.node (17179869184, 29624897681) (Tr.node (17179869184,
    29450437735) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515650034) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30002941508) (Tr.node (17179869184, 29487346687)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552556087) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33344388300)`. -/
def tailBranch105247 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33344388300) (Tr.node (17179869184, 31017907401) (Tr.node (17179869184,
    30139349711) (Tr.node (17179869184, 29592806898) (Tr.node (17179869184, 29448408916) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502775193) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29784511670) (Tr.node (17179869184, 29459498956) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524848074) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30363097187) (Tr.node (17179869184, 29624603824) (Tr.node (17179869184,
    29450436740) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515620312) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30002811361) (Tr.node (17179869184, 29487307385)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552541886) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33340510147)`. -/
def tailBranch105261 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33340510147) (Tr.node (17179869184, 31014330992) (Tr.node (17179869184,
    30139254877) (Tr.node (17179869184, 29592754414) (Tr.node (17179869184, 29448389415) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502766109) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29784336407) (Tr.node (17179869184, 29459445292) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524848070) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30362315753) (Tr.node (17179869184, 29624348712) (Tr.node (17179869184,
    29450434886) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515583880) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30002722211) (Tr.node (17179869184, 29487262200)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552521072) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33336641130)`. -/
def tailBranch105275 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33336641130) (Tr.node (17179869184, 31010758401) (Tr.node (17179869184,
    30139160091) (Tr.node (17179869184, 29592701943) (Tr.node (17179869184, 29448369917) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502757027) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29784161202) (Tr.node (17179869184, 29459391636) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524848066) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30361534858) (Tr.node (17179869184, 29624093673) (Tr.node (17179869184,
    29450433032) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515547454) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30002633097) (Tr.node (17179869184, 29487217022)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552500263) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33332781206)`. -/
def tailBranch105289 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33332781206) (Tr.node (17179869184, 31008123646) (Tr.node (17179869184,
    30139003561) (Tr.node (17179869184, 29592662349) (Tr.node (17179869184, 29448347391) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502747947) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29783944715) (Tr.node (17179869184, 29459343754) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524847689) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30360754502) (Tr.node (17179869184, 29623800090) (Tr.node (17179869184,
    29450432038) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515503642) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30002503144) (Tr.node (17179869184, 29487165555)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552471589) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33331581828)`. -/
def tailBranch105303 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33331581828) (Tr.node (17179869184, 31006282673) (Tr.node (17179869184,
    30138847110) (Tr.node (17179869184, 29592609908) (Tr.node (17179869184, 29448321622) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502741689) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29783769614) (Tr.node (17179869184, 29459301317) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524847686) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30359974684) (Tr.node (17179869184, 29623465278) (Tr.node (17179869184,
    29450431638) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515467228) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30002414087) (Tr.node (17179869184, 29487114096)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552450788) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33327747910)`. -/
def tailBranch105317 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33327747910) (Tr.node (17179869184, 31003654443) (Tr.node (17179869184,
    30138613678) (Tr.node (17179869184, 29592542825) (Tr.node (17179869184, 29448295856) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502732612) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29783631490) (Tr.node (17179869184, 29459258886) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524847142) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30359420019) (Tr.node (17179869184, 29623171852) (Tr.node (17179869184,
    29450431238) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515430821) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30002325067) (Tr.node (17179869184, 29487055941)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552422128) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33323922939)`. -/
def tailBranch105331 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33323922939) (Tr.node (17179869184, 31001029008) (Tr.node (17179869184,
    30138380364) (Tr.node (17179869184, 29592475759) (Tr.node (17179869184, 29448270093) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502723536) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29783493413) (Tr.node (17179869184, 29459216462) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524846599) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30358865737) (Tr.node (17179869184, 29622878510) (Tr.node (17179869184,
    29450430838) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515394420) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30002236082) (Tr.node (17179869184, 29486997796)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552393475) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33322723151)`. -/
def tailBranch105345 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33322723151) (Tr.node (17179869184, 30999192376) (Tr.node (17179869184,
    30138224082) (Tr.node (17179869184, 29592392268) (Tr.node (17179869184, 29448244333) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502717281) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29783355382) (Tr.node (17179869184, 29459168609) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524844606) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30358497872) (Tr.node (17179869184, 29622585251) (Tr.node (17179869184,
    29450430767) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515350644) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30002106393) (Tr.node (17179869184, 29486932551)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552364829) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33322666058)`. -/
def tailBranch105359 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33322666058) (Tr.node (17179869184, 30998002771) (Tr.node (17179869184,
    30137991048) (Tr.node (17179869184, 29592308797) (Tr.node (17179869184, 29448221820) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502713322) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29783249885) (Tr.node (17179869184, 29459115005) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524840253) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30357944493) (Tr.node (17179869184, 29622330585) (Tr.node (17179869184,
    29450430367) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515306875) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30002017465) (Tr.node (17179869184, 29486859799)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552327080) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33322289677)`. -/
def tailBranch105373 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33322289677) (Tr.node (17179869184, 30996170789) (Tr.node (17179869184,
    30137666084) (Tr.node (17179869184, 29592207123) (Tr.node (17179869184, 29448202334) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502711136) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29783172539) (Tr.node (17179869184, 29459067166) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524832632) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30357577019) (Tr.node (17179869184, 29622037505) (Tr.node (17179869184,
    29450429374) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515270492) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001961608) (Tr.node (17179869184, 29486787058)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552289340) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33321914165)`. -/
def tailBranch105387 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33321914165) (Tr.node (17179869184, 30994340747) (Tr.node (17179869184,
    30137341284) (Tr.node (17179869184, 29592105474) (Tr.node (17179869184, 29448182851) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502708951) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29783095219) (Tr.node (17179869184, 29459019333) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524825013) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30357209797) (Tr.node (17179869184, 29621744509) (Tr.node (17179869184,
    29450428382) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515234115) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001905773) (Tr.node (17179869184, 29486714329)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552251608) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33319787380)`. -/
def tailBranch105401 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33319787380) (Tr.node (17179869184, 30992512641) (Tr.node (17179869184,
    30136909534) (Tr.node (17179869184, 29591983848) (Tr.node (17179869184, 29448166176) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502704995) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29783041659) (Tr.node (17179869184, 29458965753) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524817395) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30356657837) (Tr.node (17179869184, 29621410451) (Tr.node (17179869184,
    29450427982) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515197745) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001875317) (Tr.node (17179869184, 29486633692)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552222981) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33314497303)`. -/
def tailBranch105415 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33314497303) (Tr.node (17179869184, 30991326247) (Tr.node (17179869184,
    30136585013) (Tr.node (17179869184, 29591862252) (Tr.node (17179869184, 29448146698) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502701039) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782964399) (Tr.node (17179869184, 29458906102) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524813044) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30356106255) (Tr.node (17179869184, 29621032663) (Tr.node (17179869184,
    29450427911) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515154012) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001819539) (Tr.node (17179869184, 29486560983)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552202200) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33304651422)`. -/
def tailBranch105429 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33304651422) (Tr.node (17179869184, 30990642460) (Tr.node (17179869184,
    30136260658) (Tr.node (17179869184, 29591718910) (Tr.node (17179869184, 29448130027) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502698854) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782910869) (Tr.node (17179869184, 29458852536) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524808694) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30355739560) (Tr.node (17179869184, 29620698782) (Tr.node (17179869184,
    29450427511) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515117653) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001789100) (Tr.node (17179869184, 29486488285)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552188009) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33294828098)`. -/
def tailBranch105443 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33294828098) (Tr.node (17179869184, 30989959394) (Tr.node (17179869184,
    30135936467) (Tr.node (17179869184, 29591575604) (Tr.node (17179869184, 29448113357) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502696669) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782857356) (Tr.node (17179869184, 29458798978) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524804345) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30355373117) (Tr.node (17179869184, 29620364997) (Tr.node (17179869184,
    29450427112) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515081301) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001758672) (Tr.node (17179869184, 29486415599)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552173821) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33289556689)`. -/
def tailBranch105457 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33289556689) (Tr.node (17179869184, 30988777947) (Tr.node (17179869184,
    30135703961) (Tr.node (17179869184, 29591408789) (Tr.node (17179869184, 29448099275) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502694485) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782803861) (Tr.node (17179869184, 29458751175) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524802351) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30354822945) (Tr.node (17179869184, 29620031307) (Tr.node (17179869184,
    29450426713) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515051639) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001702985) (Tr.node (17179869184, 29486335014)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552164966) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33279790070)`. -/
def tailBranch105471 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33279790070) (Tr.node (17179869184, 30987597742) (Tr.node (17179869184,
    30135380149) (Tr.node (17179869184, 29591265548) (Tr.node (17179869184, 29448085194) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502693548) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782769718) (Tr.node (17179869184, 29458708799) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524800357) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30354456890) (Tr.node (17179869184, 29619697712) (Tr.node (17179869184,
    29450426641) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515027984) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001614491) (Tr.node (17179869184, 29486246127)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552160191) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33264182941)`. -/
def tailBranch105485 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33264182941) (Tr.node (17179869184, 30985786349) (Tr.node (17179869184,
    30135056500) (Tr.node (17179869184, 29591122343) (Tr.node (17179869184, 29448068532) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502691365) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782716266) (Tr.node (17179869184, 29458671521) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524798364) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30354237396) (Tr.node (17179869184, 29619405221) (Tr.node (17179869184,
    29450426242) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515009656) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001558837) (Tr.node (17179869184, 29486165566)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552158245) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33248611244)`. -/
def tailBranch105499 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33248611244) (Tr.node (17179869184, 30983976858) (Tr.node (17179869184,
    30134733015) (Tr.node (17179869184, 29590979174) (Tr.node (17179869184, 29448051871) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502689182) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782662831) (Tr.node (17179869184, 29458634249) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524796372) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30354018052) (Tr.node (17179869184, 29619112813) (Tr.node (17179869184,
    29450425843) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514991331) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001503205) (Tr.node (17179869184, 29486085017)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552156299) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33233074816)`. -/
def tailBranch105513 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33233074816) (Tr.node (17179869184, 30982799184) (Tr.node (17179869184,
    30134303473) (Tr.node (17179869184, 29590836041) (Tr.node (17179869184, 29448032413) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502688246) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782585812) (Tr.node (17179869184, 29458601745) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524794379) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30353652971) (Tr.node (17179869184, 29618779527) (Tr.node (17179869184,
    29450425771) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514967692) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001472796) (Tr.node (17179869184, 29485996173)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552155933) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33210438793)`. -/
def tailBranch105527 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33210438793) (Tr.node (17179869184, 30981622743) (Tr.node (17179869184,
    30133980265) (Tr.node (17179869184, 29590714645) (Tr.node (17179869184, 29448015756) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502686064) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782480927) (Tr.node (17179869184, 29458569246) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524792388) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30353105501) (Tr.node (17179869184, 29618487274) (Tr.node (17179869184,
    29450425372) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514944056) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001460038) (Tr.node (17179869184, 29485898631)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552155899) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33179412200)`. -/
def tailBranch105541 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33179412200) (Tr.node (17179869184, 30979820390) (Tr.node (17179869184,
    30133748211) (Tr.node (17179869184, 29590571588) (Tr.node (17179869184, 29448001683) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502683882) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782403950) (Tr.node (17179869184, 29458541188) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524788048) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30352558404) (Tr.node (17179869184, 29618233339) (Tr.node (17179869184,
    29450424382) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514925739) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001457379) (Tr.node (17179869184, 29485809812)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552155533) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33148455408)`. -/
def tailBranch105555 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33148455408) (Tr.node (17179869184, 30978019920) (Tr.node (17179869184,
    30133516274) (Tr.node (17179869184, 29590428567) (Tr.node (17179869184, 29447987611) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502681701) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782326999) (Tr.node (17179869184, 29458513133) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524783709) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30352011679) (Tr.node (17179869184, 29617979476) (Tr.node (17179869184,
    29450423392) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514907426) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001454721) (Tr.node (17179869184, 29485721007)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552155167) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33125937026)`. -/
def tailBranch105569 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33125937026) (Tr.node (17179869184, 30976845997) (Tr.node (17179869184,
    30133193654) (Tr.node (17179869184, 29590262130) (Tr.node (17179869184, 29447973541) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502677756) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782273618) (Tr.node (17179869184, 29458485083) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524781717) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30351246686) (Tr.node (17179869184, 29617761200) (Tr.node (17179869184,
    29450422993) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514883805) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001452064) (Tr.node (17179869184, 29485640513)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552155133) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33110488313)`. -/
def tailBranch105583 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33110488313) (Tr.node (17179869184, 30975050005) (Tr.node (17179869184,
    30132765539) (Tr.node (17179869184, 29590119174) (Tr.node (17179869184, 29447961834) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502675576) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782220255) (Tr.node (17179869184, 29458452604) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524779726) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30350482212) (Tr.node (17179869184, 29617507492) (Tr.node (17179869184,
    29450422595) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514860189) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001439343) (Tr.node (17179869184, 29485551737)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552154768) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33100758570)`. -/
def tailBranch105597 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33100758570) (Tr.node (17179869184, 30972501897) (Tr.node (17179869184,
    30132217157) (Tr.node (17179869184, 29589997904) (Tr.node (17179869184, 29447950129) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502674639) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782186140) (Tr.node (17179869184, 29458415374) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524775391) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30349936330) (Tr.node (17179869184, 29617253857) (Tr.node (17179869184,
    29450422523) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514830594) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001436685) (Tr.node (17179869184, 29485462974)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552152829) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33091050522)`. -/
def tailBranch105611 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33091050522) (Tr.node (17179869184, 30969956441) (Tr.node (17179869184,
    30131669052) (Tr.node (17179869184, 29589876663) (Tr.node (17179869184, 29447938426) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502673703) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782152037) (Tr.node (17179869184, 29458378150) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524771056) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30349390819) (Tr.node (17179869184, 29617000293) (Tr.node (17179869184,
    29450422451) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514801005) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001434029) (Tr.node (17179869184, 29485374224)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552150890) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33075732997)`. -/
def tailBranch105625 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33075732997) (Tr.node (17179869184, 30967413633) (Tr.node (17179869184,
    30130986095) (Tr.node (17179869184, 29589775305) (Tr.node (17179869184, 29447924364) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502671524) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782098741) (Tr.node (17179869184, 29458340931) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524769066) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30348628223) (Tr.node (17179869184, 29616708699) (Tr.node (17179869184,
    29450422442) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514777399) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001433937) (Tr.node (17179869184, 29485293775)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552148952) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33060449472)`. -/
def tailBranch105639 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33060449472) (Tr.node (17179869184, 30965622966) (Tr.node (17179869184,
    30130438478) (Tr.node (17179869184, 29589692043) (Tr.node (17179869184, 29447907727) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502667585) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782064654) (Tr.node (17179869184, 29458308469) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524767075) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30348083317) (Tr.node (17179869184, 29616455269) (Tr.node (17179869184,
    29450422370) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514759099) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001428937) (Tr.node (17179869184, 29485221218)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552148586) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33050783892)`. -/
def tailBranch105653 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33050783892) (Tr.node (17179869184, 30963834157) (Tr.node (17179869184,
    30130011155) (Tr.node (17179869184, 29589590741) (Tr.node (17179869184, 29447888299) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502665406) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782011401) (Tr.node (17179869184, 29458271261) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524762745) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30347538780) (Tr.node (17179869184, 29616163853) (Tr.node (17179869184,
    29450422361) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514740803) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001423939) (Tr.node (17179869184, 29485156141)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552146650) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33041139671)`. -/
def tailBranch105667 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33041139671) (Tr.node (17179869184, 30962047202) (Tr.node (17179869184,
    30129584048) (Tr.node (17179869184, 29589489463) (Tr.node (17179869184, 29447868874) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502663227) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29781958165) (Tr.node (17179869184, 29458234058) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524758415) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30346994612) (Tr.node (17179869184, 29615872519) (Tr.node (17179869184,
    29450422352) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514722510) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001418944) (Tr.node (17179869184, 29485091075)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552144714) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33035797925)`. -/
def tailBranch105681 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33035797925) (Tr.node (17179869184, 30959517453) (Tr.node (17179869184,
    30129157155) (Tr.node (17179869184, 29589406255) (Tr.node (17179869184, 29447846444) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502659291) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29781924101) (Tr.node (17179869184, 29458191789) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524750848) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30346234557) (Tr.node (17179869184, 29615581267) (Tr.node (17179869184,
    29450422280) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514708844) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001401610) (Tr.node (17179869184, 29485026018)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552139971) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33033486242)`. -/
def tailBranch105695 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33033486242) (Tr.node (17179869184, 30956118072) (Tr.node (17179869184,
    30128835356) (Tr.node (17179869184, 29589305032) (Tr.node (17179869184, 29447824017) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502657113) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29781870908) (Tr.node (17179869184, 29458149526) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524746519) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30345222996) (Tr.node (17179869184, 29615328093) (Tr.node (17179869184,
    29450421882) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514699130) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001384283) (Tr.node (17179869184, 29484968030)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552135230) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33028175929)`. -/
def tailBranch105709 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33028175929) (Tr.node (17179869184, 30953592718) (Tr.node (17179869184,
    30128408948) (Tr.node (17179869184, 29589221860) (Tr.node (17179869184, 29447798370) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502653178) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29781817732) (Tr.node (17179869184, 29458112337) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524744529) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30344463811) (Tr.node (17179869184, 29615110311) (Tr.node (17179869184,
    29450421484) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514689417) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001379286) (Tr.node (17179869184, 29484902994)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552126451) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33022877248)`. -/
def tailBranch105723 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33022877248) (Tr.node (17179869184, 30951069972) (Tr.node (17179869184,
    30127982754) (Tr.node (17179869184, 29589138709) (Tr.node (17179869184, 29447772727) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502649244) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29781764574) (Tr.node (17179869184, 29458075154) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524742539) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30343705138) (Tr.node (17179869184, 29614892590) (Tr.node (17179869184,
    29450421087) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514679707) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001374291) (Tr.node (17179869184, 29484837968)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552117674) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33013391592)`. -/
def tailBranch105737 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33013391592) (Tr.node (17179869184, 30949288737) (Tr.node (17179869184,
    30127661341) (Tr.node (17179869184, 29589055579) (Tr.node (17179869184, 29447743649) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502647066) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29781730539) (Tr.node (17179869184, 29458042719) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524741990) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30343162139) (Tr.node (17179869184, 29614707561) (Tr.node (17179869184,
    29450420689) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514669998) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001374195) (Tr.node (17179869184, 29484765495)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552112935) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33008108202)`. -/
def tailBranch105751 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33008108202) (Tr.node (17179869184, 30948119170) (Tr.node (17179869184,
    30127235631) (Tr.node (17179869184, 29588954470) (Tr.node (17179869184, 29447718012) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502646130) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29781677423) (Tr.node (17179869184, 29458014705) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524740002) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30342404646) (Tr.node (17179869184, 29614552550) (Tr.node (17179869184,
    29450420617) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514656347) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001371594) (Tr.node (17179869184, 29484700488)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552108196) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33002836309)`. -/
def tailBranch105765 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33002836309) (Tr.node (17179869184, 30947432225) (Tr.node (17179869184,
    30126691119) (Tr.node (17179869184, 29588871377) (Tr.node (17179869184, 29447688942) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502645918) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29781601014) (Tr.node (17179869184, 29457990790) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524738013) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30341862246) (Tr.node (17179869184, 29614424888) (Tr.node (17179869184,
    29450420608) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514638086) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001371498) (Tr.node (17179869184, 29484628038)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552106259) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32997575865)`. -/
def tailBranch105779 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32997575865) (Tr.node (17179869184, 30946745985) (Tr.node (17179869184,
    30126146880) (Tr.node (17179869184, 29588788303) (Tr.node (17179869184, 29447659876) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502645706) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29781524632) (Tr.node (17179869184, 29457966877) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524736026) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30341320212) (Tr.node (17179869184, 29614297261) (Tr.node (17179869184,
    29450420599) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514619828) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001371403) (Tr.node (17179869184, 29484555600)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552104322) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32988203348)`. -/
def tailBranch105793 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32988203348) (Tr.node (17179869184, 30945581141) (Tr.node (17179869184,
    30125721697) (Tr.node (17179869184, 29588721463) (Tr.node (17179869184, 29447627164) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502645494) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29781420772) (Tr.node (17179869184, 29457946736) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524735476) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30340778542) (Tr.node (17179869184, 29614194303) (Tr.node (17179869184,
    29450420392) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514606183) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001366435) (Tr.node (17179869184, 29484490620)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552102386) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32982958025)`. -/
def tailBranch105807 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32982958025) (Tr.node (17179869184, 30943813175) (Tr.node (17179869184,
    30125296727) (Tr.node (17179869184, 29588654640) (Tr.node (17179869184, 29447590593) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502645492) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29781344431) (Tr.node (17179869184, 29457930042) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524734927) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30340023557) (Tr.node (17179869184, 29614066756) (Tr.node (17179869184,
    29450419723) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514587932) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001366339) (Tr.node (17179869184, 29484425649)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552097654) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32973636069)`. -/
def tailBranch105821 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32973636069) (Tr.node (17179869184, 30942047022) (Tr.node (17179869184,
    30124975939) (Tr.node (17179869184, 29588571637) (Tr.node (17179869184, 29447549947) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502645185) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29781240650) (Tr.node (17179869184, 29457913350) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524734921) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30339482484) (Tr.node (17179869184, 29613963850) (Tr.node (17179869184,
    29450418331) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514564410) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001366243) (Tr.node (17179869184, 29484353246)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552095718) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32964334182)`. -/
def tailBranch105835 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32964334182) (Tr.node (17179869184, 30940282677) (Tr.node (17179869184,
    30124655312) (Tr.node (17179869184, 29588488654) (Tr.node (17179869184, 29447509307) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502644878) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29781136903) (Tr.node (17179869184, 29457896661) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524734916) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30338941774) (Tr.node (17179869184, 29613860974) (Tr.node (17179869184,
    29450416939) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514540891) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001366147) (Tr.node (17179869184, 29484280853)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552093783) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32949840297)`. -/
def tailBranch105849 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32949840297) (Tr.node (17179869184, 30939120941) (Tr.node (17179869184,
    30124424072) (Tr.node (17179869184, 29588387758) (Tr.node (17179869184, 29447468671) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502643753) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29781033190) (Tr.node (17179869184, 29457876533) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524734367) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30338578984) (Tr.node (17179869184, 29613758126) (Tr.node (17179869184,
    29450414563) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514511437) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001361198) (Tr.node (17179869184, 29484215911)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552089055) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32940568365)`. -/
def tailBranch105863 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32940568365) (Tr.node (17179869184, 30938435519) (Tr.node (17179869184,
    30124103813) (Tr.node (17179869184, 29588286886) (Tr.node (17179869184, 29447423750) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502643447) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780897898) (Tr.node (17179869184, 29457852645) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524732385) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30338358564) (Tr.node (17179869184, 29613677241) (Tr.node (17179869184,
    29450413172) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514481989) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001361101) (Tr.node (17179869184, 29484143541)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552087120) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32926148803)`. -/
def tailBranch105877 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32926148803) (Tr.node (17179869184, 30937276704) (Tr.node (17179869184,
    30123872763) (Tr.node (17179869184, 29588166372) (Tr.node (17179869184, 29447383123) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502642322) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780794244) (Tr.node (17179869184, 29457832522) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524730402) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30338245105) (Tr.node (17179869184, 29613615675) (Tr.node (17179869184,
    29450412503) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514445942) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001356159) (Tr.node (17179869184, 29484078617)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552085186) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32911760019)`. -/
def tailBranch105891 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32911760019) (Tr.node (17179869184, 30936119070) (Tr.node (17179869184,
    30123641829) (Tr.node (17179869184, 29588045887) (Tr.node (17179869184, 29447342502) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502641198) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780690624) (Tr.node (17179869184, 29457812402) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524728420) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30338131722) (Tr.node (17179869184, 29613554125) (Tr.node (17179869184,
    29450411834) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514409902) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001351219) (Tr.node (17179869184, 29484013702)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552083251) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32902527804)`. -/
def tailBranch105905 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32902527804) (Tr.node (17179869184, 30934962616) (Tr.node (17179869184,
    30123322145) (Tr.node (17179869184, 29587904035) (Tr.node (17179869184, 29447297598) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502638744) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780614401) (Tr.node (17179869184, 29457792284) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524724116) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30338089950) (Tr.node (17179869184, 29613509245) (Tr.node (17179869184,
    29450410443) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514373868) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001334141) (Tr.node (17179869184, 29483955825)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552078530) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32888212262)`. -/
def tailBranch105919 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32888212262) (Tr.node (17179869184, 30933213076) (Tr.node (17179869184,
    30123091400) (Tr.node (17179869184, 29587783605) (Tr.node (17179869184, 29447252700) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502636291) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780561363) (Tr.node (17179869184, 29457768411) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524722134) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30338048207) (Tr.node (17179869184, 29613447735) (Tr.node (17179869184,
    29450408070) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514330578) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001297647) (Tr.node (17179869184, 29483904579)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552069802) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32879009580)`. -/
def tailBranch105933 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32879009580) (Tr.node (17179869184, 30932058432) (Tr.node (17179869184,
    30122860770) (Tr.node (17179869184, 29587682835) (Tr.node (17179869184, 29447203306) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502635167) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780527306) (Tr.node (17179869184, 29457740463) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524721585) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30338042982) (Tr.node (17179869184, 29613366994) (Tr.node (17179869184,
    29450406680) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514294556) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001234477) (Tr.node (17179869184, 29483853340)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552055845) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32869826376)`. -/
def tailBranch105947 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32869826376) (Tr.node (17179869184, 30930904961) (Tr.node (17179869184,
    30122630255) (Tr.node (17179869184, 29587582090) (Tr.node (17179869184, 29447153919) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502634043) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780493261) (Tr.node (17179869184, 29457712519) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524721036) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30338037761) (Tr.node (17179869184, 29613286275) (Tr.node (17179869184,
    29450405290) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514258541) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001171332) (Tr.node (17179869184, 29483802110)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552041892) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32864600940)`. -/
def tailBranch105961 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32864600940) (Tr.node (17179869184, 30929162073) (Tr.node (17179869184,
    30122399855) (Tr.node (17179869184, 29587461759) (Tr.node (17179869184, 29447099824) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502633736) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780459226) (Tr.node (17179869184, 29457680180) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524719056) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30337996173) (Tr.node (17179869184, 29613183738) (Tr.node (17179869184,
    29450403900) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514229121) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001134863) (Tr.node (17179869184, 29483757102)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552033167) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32855465888)`. -/
def tailBranch105975 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32855465888) (Tr.node (17179869184, 30928010403) (Tr.node (17179869184,
    30122081156) (Tr.node (17179869184, 29587361058) (Tr.node (17179869184, 29447045736) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502632613) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780406279) (Tr.node (17179869184, 29457652243) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524717077) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30337990946) (Tr.node (17179869184, 29613081230) (Tr.node (17179869184,
    29450401528) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514193119) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001117781) (Tr.node (17179869184, 29483705888)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552019221) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32846350048)`. -/
def tailBranch105989 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32846350048) (Tr.node (17179869184, 30927327082) (Tr.node (17179869184,
    30121850944) (Tr.node (17179869184, 29587260383) (Tr.node (17179869184, 29446996366) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502632306) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780372261) (Tr.node (17179869184, 29457628384) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524712782) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30337987445) (Tr.node (17179869184, 29613000568) (Tr.node (17179869184,
    29450400138) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514163709) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001100706) (Tr.node (17179869184, 29483648069)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552010498) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32837253338)`. -/
def tailBranch106003 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32837253338) (Tr.node (17179869184, 30926644452) (Tr.node (17179869184,
    30121620847) (Tr.node (17179869184, 29587159732) (Tr.node (17179869184, 29446947001) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502631999) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780338255) (Tr.node (17179869184, 29457604529) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524708488) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30337983948) (Tr.node (17179869184, 29612919929) (Tr.node (17179869184,
    29450398748) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514134304) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001083638) (Tr.node (17179869184, 29483590259)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552001778) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32828175679)`. -/
def tailBranch106017 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32828175679) (Tr.node (17179869184, 30925497339) (Tr.node (17179869184,
    30121464742) (Tr.node (17179869184, 29587076940) (Tr.node (17179869184, 29446892934) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502631996) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780285374) (Tr.node (17179869184, 29457584428) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524704194) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30337978756) (Tr.node (17179869184, 29612839312) (Tr.node (17179869184,
    29450398080) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514098324) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001066576) (Tr.node (17179869184, 29483539066)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551997058) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32822976804)`. -/
def tailBranch106031 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32822976804) (Tr.node (17179869184, 30924351384) (Tr.node (17179869184,
    30121368268) (Tr.node (17179869184, 29586976343) (Tr.node (17179869184, 29446833952) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502631788) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780232510) (Tr.node (17179869184, 29457567759) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524702215) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30337937520) (Tr.node (17179869184, 29612758718) (Tr.node (17179869184,
    29450396691) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514062351) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001061605) (Tr.node (17179869184, 29483494086)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551995119) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32813946156)`. -/
def tailBranch106045 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32813946156) (Tr.node (17179869184, 30923670003) (Tr.node (17179869184,
    30121317107) (Tr.node (17179869184, 29586893587) (Tr.node (17179869184, 29446769842) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502631580) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780198526) (Tr.node (17179869184, 29457554201) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524697924) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30337896311) (Tr.node (17179869184, 29612656380) (Tr.node (17179869184,
    29450394321) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514019146) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001056636) (Tr.node (17179869184, 29483454917)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551993180) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32804934303)`. -/
def tailBranch106059 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32804934303) (Tr.node (17179869184, 30922989309) (Tr.node (17179869184,
    30121265972) (Tr.node (17179869184, 29586810852) (Tr.node (17179869184, 29446705739) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502631372) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780164553) (Tr.node (17179869184, 29457540645) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524693634) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30337855129) (Tr.node (17179869184, 29612554071) (Tr.node (17179869184,
    29450391952) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513975948) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001051669) (Tr.node (17179869184, 29483415753)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551991242) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32799754090)`. -/
def tailBranch106073 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32799754090) (Tr.node (17179869184, 30921847866) (Tr.node (17179869184,
    30121245847) (Tr.node (17179869184, 29586710338) (Tr.node (17179869184, 29446646777) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502631370) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780111755) (Tr.node (17179869184, 29457527091) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524691655) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30337849914) (Tr.node (17179869184, 29612473534) (Tr.node (17179869184,
    29450390563) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513924862) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001046704) (Tr.node (17179869184, 29483376595)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551990866) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32797342132)`. -/
def tailBranch106087 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32797342132) (Tr.node (17179869184, 30921168136) (Tr.node (17179869184,
    30121194781) (Tr.node (17179869184, 29586590329) (Tr.node (17179869184, 29446582691) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502631063) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780058975) (Tr.node (17179869184, 29457510433) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524687367) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30337846512) (Tr.node (17179869184, 29612371289) (Tr.node (17179869184,
    29450389175) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513865230) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001029700) (Tr.node (17179869184, 29483342841)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551990839) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32792190115)`. -/
def tailBranch106101 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32792190115) (Tr.node (17179869184, 30920029508) (Tr.node (17179869184,
    30121098675) (Tr.node (17179869184, 29586470349) (Tr.node (17179869184, 29446518613) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502631061) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780025025) (Tr.node (17179869184, 29457493778) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524685389) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30337841316) (Tr.node (17179869184, 29612269073) (Tr.node (17179869184,
    29450386807) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513796394) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001024736) (Tr.node (17179869184, 29483309091)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551989947) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32787048732)`. -/
def tailBranch106115 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32787048732) (Tr.node (17179869184, 30918892023) (Tr.node (17179869184,
    30121002617) (Tr.node (17179869184, 29586350399) (Tr.node (17179869184, 29446454543) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502631059) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779991086) (Tr.node (17179869184, 29457477125) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524683411) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30337836124) (Tr.node (17179869184, 29612166885) (Tr.node (17179869184,
    29450384439) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513727571) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001019773) (Tr.node (17179869184, 29483275347)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551989055) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32784642515)`. -/
def tailBranch106129 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32784642515) (Tr.node (17179869184, 30918213536) (Tr.node (17179869184,
    30120847523) (Tr.node (17179869184, 29586249970) (Tr.node (17179869184, 29446395608) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502630851) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779971822) (Tr.node (17179869184, 29457463577) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524682860) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30337795254) (Tr.node (17179869184, 29612086421) (Tr.node (17179869184,
    29450380833) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513667967) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001002803) (Tr.node (17179869184, 29483246601)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551988163) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32782241245)`. -/
def tailBranch106143 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32782241245) (Tr.node (17179869184, 30917078845) (Tr.node (17179869184,
    30120751535) (Tr.node (17179869184, 29586167324) (Tr.node (17179869184, 29446341593) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502629930) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779963100) (Tr.node (17179869184, 29457452813) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524682309) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30337790056) (Tr.node (17179869184, 29612025078) (Tr.node (17179869184,
    29450378466) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513599170) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000997841) (Tr.node (17179869184, 29483212868)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551988135) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32777144720)`. -/
def tailBranch106157 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32777144720) (Tr.node (17179869184, 30915945290) (Tr.node (17179869184,
    30120655593) (Tr.node (17179869184, 29586066949) (Tr.node (17179869184, 29446292282) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502627788) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779960794) (Tr.node (17179869184, 29457444513) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524682303) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30337786715) (Tr.node (17179869184, 29611980257) (Tr.node (17179869184,
    29450374861) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513530385) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000992881) (Tr.node (17179869184, 29483184130)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551987762) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32772058629)`. -/
def tailBranch106171 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32772058629) (Tr.node (17179869184, 30914812869) (Tr.node (17179869184,
    30120559699) (Tr.node (17179869184, 29585966600) (Tr.node (17179869184, 29446242977) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502625646) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779958489) (Tr.node (17179869184, 29457436215) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524682297) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30337783376) (Tr.node (17179869184, 29611935448) (Tr.node (17179869184,
    29450371257) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513461612) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000987923) (Tr.node (17179869184, 29483155396)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551987388) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32769663118)`. -/
def tailBranch106185 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32769663118) (Tr.node (17179869184, 30914135901) (Tr.node (17179869184,
    30120463852) (Tr.node (17179869184, 29585846822) (Tr.node (17179869184, 29446198160) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502624725) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779949781) (Tr.node (17179869184, 29457430059) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524681956) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30337778214) (Tr.node (17179869184, 29611874166) (Tr.node (17179869184,
    29450368890) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513382998) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000970997) (Tr.node (17179869184, 29483126666)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551985461) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32767272492)`. -/
def tailBranch106199 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32767272492) (Tr.node (17179869184, 30913797305) (Tr.node (17179869184,
    30120309272) (Tr.node (17179869184, 29585746517) (Tr.node (17179869184, 29446148868) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502622585) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779941076) (Tr.node (17179869184, 29457423904) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524680401) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30337737686) (Tr.node (17179869184, 29611829379) (Tr.node (17179869184,
    29450367502) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513314248) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000954078) (Tr.node (17179869184, 29483092956)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551985088) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32762230327)`. -/
def tailBranch106213 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32762230327) (Tr.node (17179869184, 30913122080) (Tr.node (17179869184,
    30120213494) (Tr.node (17179869184, 29585646237) (Tr.node (17179869184, 29446104062) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502621664) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779932374) (Tr.node (17179869184, 29457419572) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524680060) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30337732518) (Tr.node (17179869184, 29611768136) (Tr.node (17179869184,
    29450366114) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513235663) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000949119) (Tr.node (17179869184, 29483064234)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551983162) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32757198399)`. -/
def tailBranch106227 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32757198399) (Tr.node (17179869184, 30912447528) (Tr.node (17179869184,
    30120117763) (Tr.node (17179869184, 29585545981) (Tr.node (17179869184, 29446059260) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502620743) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779923675) (Tr.node (17179869184, 29457415240) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524679719) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30337727353) (Tr.node (17179869184, 29611706911) (Tr.node (17179869184,
    29450364726) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513157092) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000944162) (Tr.node (17179869184, 29483035517)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551981237) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32754813550)`. -/
def tailBranch106241 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32754813550) (Tr.node (17179869184, 30912109387) (Tr.node (17179869184,
    30120066750) (Tr.node (17179869184, 29585445750) (Tr.node (17179869184, 29446009987) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502619823) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779921368) (Tr.node (17179869184, 29457412411) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524679713) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30337686974) (Tr.node (17179869184, 29611662153) (Tr.node (17179869184,
    29450362361) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29513068037) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000939207) (Tr.node (17179869184, 29483001823)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551980864) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32749808279)`. -/
def tailBranch106255 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32749808279) (Tr.node (17179869184, 30911436565) (Tr.node (17179869184,
    30119971140) (Tr.node (17179869184, 29585363232) (Tr.node (17179869184, 29445965197) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502619615) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779912677) (Tr.node (17179869184, 29457409583) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524679372) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30337578168) (Tr.node (17179869184, 29611600967) (Tr.node (17179869184,
    29450360973) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512989492) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000939090) (Tr.node (17179869184, 29482973114)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551980490) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32744813111)`. -/
def tailBranch106269 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32744813111) (Tr.node (17179869184, 30910316054) (Tr.node (17179869184,
    30119817101) (Tr.node (17179869184, 29585263055) (Tr.node (17179869184, 29445920411) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502618695) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779893526) (Tr.node (17179869184, 29457405253) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524679031) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30337469435) (Tr.node (17179869184, 29611556229) (Tr.node (17179869184,
    29450358609) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512900470) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000936724) (Tr.node (17179869184, 29482948989)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551978567) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32739828003)`. -/
def tailBranch106283 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32739828003) (Tr.node (17179869184, 30909196653) (Tr.node (17179869184,
    30119663138) (Tr.node (17179869184, 29585162902) (Tr.node (17179869184, 29445875632) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502617775) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779874381) (Tr.node (17179869184, 29457400924) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524678691) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30337360772) (Tr.node (17179869184, 29611511504) (Tr.node (17179869184,
    29450356245) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512811464) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000934360) (Tr.node (17179869184, 29482924867)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551976645) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32737449453)`. -/
def tailBranch106297 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32737449453) (Tr.node (17179869184, 30908525056) (Tr.node (17179869184,
    30119437033) (Tr.node (17179869184, 29585043398) (Tr.node (17179869184, 29445835117) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502616856) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779865693) (Tr.node (17179869184, 29457398096) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524677140) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30337252182) (Tr.node (17179869184, 29611450379) (Tr.node (17179869184,
    29450352647) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512711333) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000934243) (Tr.node (17179869184, 29482904929)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551976271) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32732490496)`. -/
def tailBranch106311 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32732490496) (Tr.node (17179869184, 30908186943) (Tr.node (17179869184,
    30119211040) (Tr.node (17179869184, 29584902846) (Tr.node (17179869184, 29445790349) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502616647) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779846565) (Tr.node (17179869184, 29457395269) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524673507) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30337042517) (Tr.node (17179869184, 29611405675) (Tr.node (17179869184,
    29450347557) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512611221) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000931883) (Tr.node (17179869184, 29482884994)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551976244) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32724029700)`. -/
def tailBranch106325 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32724029700) (Tr.node (17179869184, 30907517058) (Tr.node (17179869184,
    30119057240) (Tr.node (17179869184, 29584783396) (Tr.node (17179869184, 29445749844) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502616645) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779812939) (Tr.node (17179869184, 29457392442) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524671957) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30336934013) (Tr.node (17179869184, 29611374821) (Tr.node (17179869184,
    29450343960) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512499336) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000929524) (Tr.node (17179869184, 29482860885)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551975364) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32715585808)`. -/
def tailBranch106339 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32715585808) (Tr.node (17179869184, 30906847835) (Tr.node (17179869184,
    30118903515) (Tr.node (17179869184, 29584663975) (Tr.node (17179869184, 29445709344) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502616643) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779779324) (Tr.node (17179869184, 29457389615) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524670408) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30336825581) (Tr.node (17179869184, 29611343975) (Tr.node (17179869184,
    29450340363) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512387472) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000927165) (Tr.node (17179869184, 29482836779)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551974485) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32710644406)`. -/
def tailBranch106353 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32710644406) (Tr.node (17179869184, 30906510179) (Tr.node (17179869184,
    30118808031) (Tr.node (17179869184, 29584523537) (Tr.node (17179869184, 29445668849) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502616342) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779727176) (Tr.node (17179869184, 29457387970) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524670067) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30336717219) (Tr.node (17179869184, 29611313137) (Tr.node (17179869184,
    29450338000) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512287409) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000915537) (Tr.node (17179869184, 29482808106)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551974458) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32708264387)`. -/
def tailBranch106367 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32708264387) (Tr.node (17179869184, 30906172856) (Tr.node (17179869184,
    30118654489) (Tr.node (17179869184, 29584383133) (Tr.node (17179869184, 29445624104) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502616340) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779693577) (Tr.node (17179869184, 29457385144) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524668518) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30336676774) (Tr.node (17179869184, 29611268496) (Tr.node (17179869184,
    29450334404) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512198484) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000903914) (Tr.node (17179869184, 29482784007)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551974431) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32703348586)`. -/
def tailBranch106381 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32703348586) (Tr.node (17179869184, 30906054084) (Tr.node (17179869184,
    30118559074) (Tr.node (17179869184, 29584263790) (Tr.node (17179869184, 29445579365) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502616039) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779674460) (Tr.node (17179869184, 29457380821) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524664891) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30336568609) (Tr.node (17179869184, 29611223867) (Tr.node (17179869184,
    29450329318) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512120038) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000876026) (Tr.node (17179869184, 29482759912)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551974404) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32698442530)`. -/
def tailBranch106395 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32698442530) (Tr.node (17179869184, 30905935429) (Tr.node (17179869184,
    30118463705) (Tr.node (17179869184, 29584144476) (Tr.node (17179869184, 29445534631) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502615738) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779655349) (Tr.node (17179869184, 29457376498) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524661264) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30336460515) (Tr.node (17179869184, 29611179250) (Tr.node (17179869184,
    29450324233) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29512041606) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000848148) (Tr.node (17179869184, 29482735820)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551974378) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32696068409)`. -/
def tailBranch106409 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32696068409) (Tr.node (17179869184, 30905816890) (Tr.node (17179869184,
    30118310452) (Tr.node (17179869184, 29584004186) (Tr.node (17179869184, 29445485439) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502615438) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779646651) (Tr.node (17179869184, 29457373673) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524659716) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30336252346) (Tr.node (17179869184, 29611134646) (Tr.node (17179869184,
    29450320638) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29511963188) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000797040) (Tr.node (17179869184, 29482715902)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551973500) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32691187588)`. -/
def tailBranch106423 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32691187588) (Tr.node (17179869184, 30905481696) (Tr.node (17179869184,
    30118085729) (Tr.node (17179869184, 29583841234) (Tr.node (17179869184, 29445431577) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502615137) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779644317) (Tr.node (17179869184, 29457372028) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524656091) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30336044312) (Tr.node (17179869184, 29611073729) (Tr.node (17179869184,
    29450318276) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29511894581) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000769177) (Tr.node (17179869184, 29482695987)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551970578) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32686316385)`. -/
def tailBranch106437 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32686316385) (Tr.node (17179869184, 30905363231) (Tr.node (17179869184,
    30117861116) (Tr.node (17179869184, 29583653936) (Tr.node (17179869184, 29445372836) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502615135) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779635627) (Tr.node (17179869184, 29457369204) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524649522) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30335936321) (Tr.node (17179869184, 29610993975) (Tr.node (17179869184,
    29450315914) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29511816193) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000718119) (Tr.node (17179869184, 29482676074)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551969701) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32681454761)`. -/
def tailBranch106451 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32681454761) (Tr.node (17179869184, 30905244883) (Tr.node (17179869184,
    30117636612) (Tr.node (17179869184, 29583466683) (Tr.node (17179869184, 29445314102) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502615133) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779626940) (Tr.node (17179869184, 29457366381) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524642953) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30335828400) (Tr.node (17179869184, 29610914243) (Tr.node (17179869184,
    29450313552) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29511737818) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000667081) (Tr.node (17179869184, 29482656165)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551968824) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32673236257)`. -/
def tailBranch106465 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32673236257) (Tr.node (17179869184, 30905232772) (Tr.node (17179869184,
    30117327263) (Tr.node (17179869184, 29583253417) (Tr.node (17179869184, 29445250280) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502614832) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779618256) (Tr.node (17179869184, 29457364736) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524639330) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30335787871) (Tr.node (17179869184, 29610853367) (Tr.node (17179869184,
    29450311191) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29511649018) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000585930) (Tr.node (17179869184, 29482632094)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551968797) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32668387953)`. -/
def tailBranch106479 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32668387953) (Tr.node (17179869184, 30905217529) (Tr.node (17179869184,
    30116919601) (Tr.node (17179869184, 29583012459) (Tr.node (17179869184, 29445186465) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502613732) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29779599207) (Tr.node (17179869184, 29457363953) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524637781) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30335782352) (Tr.node (17179869184, 29610792509) (Tr.node (17179869184,
    29450309804) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29511570669) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30000534921) (Tr.node (17179869184, 29482603468)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551968770) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106493 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30905090426) (Tr.node (17179869184, 29779590526) (Tr.node
    (17179869184, 29457363716) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524637438) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30116400198) (Tr.node
    (17179869184, 29502611329) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29582771559) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29445127752) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106494 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32666017655) (Tr.node (17179869184, 30335741910) (Tr.node
    (17179869184, 29610747950) (Tr.node (17179869184, 29450307443) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29511481902) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000507074) (Tr.node (17179869184, 29482574847) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551967894) .nil .nil) .nil))) tailBranch106493

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106508 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30904963446) (Tr.node (17179869184, 29779581848) (Tr.node
    (17179869184, 29457363479) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524637095) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30115881048) (Tr.node
    (17179869184, 29502608926) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29582530719) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29445069045) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106509 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32663651982) (Tr.node (17179869184, 30335701493) (Tr.node
    (17179869184, 29610703404) (Tr.node (17179869184, 29450305083) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29511393151) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000479238) (Tr.node (17179869184, 29482546229) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551967018) .nil .nil) .nil))) tailBranch106508

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106523 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30904836590) (Tr.node (17179869184, 29779579509) (Tr.node
    (17179869184, 29457363471) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524636752) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30115236893) (Tr.node
    (17179869184, 29502607826) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29582317641) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29445005255) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106524 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32661290916) (Tr.node (17179869184, 30335594194) (Tr.node
    (17179869184, 29610672607) (Tr.node (17179869184, 29450303695) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29511293339) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000467585) (Tr.node (17179869184, 29482512667) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551964105) .nil .nil) .nil))) tailBranch106523

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106538 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30904709858) (Tr.node (17179869184, 29779570839) (Tr.node
    (17179869184, 29457363376) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524636747) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30114593052) (Tr.node
    (17179869184, 29502605424) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29582076925) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29444946563) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106539 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660515291) (Tr.node (17179869184, 30335388143) (Tr.node
    (17179869184, 29610653024) (Tr.node (17179869184, 29450303024) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29511193545) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000465174) (Tr.node (17179869184, 29482484057) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551963229) .nil .nil) .nil))) tailBranch106538

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106553 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30904694465) (Tr.node (17179869184, 29779562172) (Tr.node
    (17179869184, 29457362879) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524636404) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30113811014) (Tr.node
    (17179869184, 29502603023) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29581806901) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29444892754) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106554 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660463599) (Tr.node (17179869184, 30335182226) (Tr.node
    (17179869184, 29610622247) (Tr.node (17179869184, 29450302811) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29511093768) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000465080) (Tr.node (17179869184, 29482450506) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551963202) .nil .nil) .nil))) tailBranch106553

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106568 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30904679087) (Tr.node (17179869184, 29779553508) (Tr.node
    (17179869184, 29457362382) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524636062) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30113029358) (Tr.node
    (17179869184, 29502600622) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29581536943) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29444838952) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106569 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660412007) (Tr.node (17179869184, 30334976442) (Tr.node
    (17179869184, 29610591480) (Tr.node (17179869184, 29450302599) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29510994010) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000464986) (Tr.node (17179869184, 29482416960) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551963175) .nil .nil) .nil))) tailBranch106568

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106583 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30904663725) (Tr.node (17179869184, 29779551168) (Tr.node
    (17179869184, 29457361885) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524635719) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30112386329) (Tr.node
    (17179869184, 29502596421) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29581296389) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29444780282) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106584 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660234107) (Tr.node (17179869184, 30334640521) (Tr.node
    (17179869184, 29610547016) (Tr.node (17179869184, 29450302588) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29510882558) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000464892) (Tr.node (17179869184, 29482378081) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551962300) .nil .nil) .nil))) tailBranch106583

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106598 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30904537963) (Tr.node (17179869184, 29779548829) (Tr.node
    (17179869184, 29457361790) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524635714) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30111868293) (Tr.node
    (17179869184, 29502592221) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29581026570) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29444716535) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106599 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660183280) (Tr.node (17179869184, 30334434930) (Tr.node
    (17179869184, 29610516262) (Tr.node (17179869184, 29450302577) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29510758769) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000460215) (Tr.node (17179869184, 29482344544) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551962273) .nil .nil) .nil))) tailBranch106598

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106613 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30904195896) (Tr.node (17179869184, 29779540179) (Tr.node
    (17179869184, 29457361695) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524635372) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30111461651) (Tr.node
    (17179869184, 29502585721) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29580786126) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29444652795) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106614 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660007112) (Tr.node (17179869184, 30334327727) (Tr.node
    (17179869184, 29610485517) (Tr.node (17179869184, 29450302512) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29510647355) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000444079) (Tr.node (17179869184, 29482315952) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551961908) .nil .nil) .nil))) tailBranch106613

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106628 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30903854160) (Tr.node (17179869184, 29779531532) (Tr.node
    (17179869184, 29457361600) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524635030) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30111055207) (Tr.node
    (17179869184, 29502579223) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29580545741) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29444589063) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106629 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32659831283) (Tr.node (17179869184, 30334220593) (Tr.node
    (17179869184, 29610454780) (Tr.node (17179869184, 29450302447) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29510535960) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000427949) (Tr.node (17179869184, 29482287365) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551961543) .nil .nil) .nil))) tailBranch106628

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106643 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30903191503) (Tr.node (17179869184, 29779512602) (Tr.node
    (17179869184, 29457361593) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524633488) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30110648960) (Tr.node
    (17179869184, 29502569927) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29580333013) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29444520048) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106644 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32659781853) (Tr.node (17179869184, 30334179952) (Tr.node
    (17179869184, 29610435216) (Tr.node (17179869184, 29450302072) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29510436280) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000393514) (Tr.node (17179869184, 29482253844) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551961178) .nil .nil) .nil))) tailBranch106643

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106658 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30902103550) (Tr.node (17179869184, 29779479423) (Tr.node
    (17179869184, 29457361357) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524631947) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30110242911) (Tr.node
    (17179869184, 29502557337) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29580146240) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29444456331) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106659 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32659732517) (Tr.node (17179869184, 30334073010) (Tr.node
    (17179869184, 29610424307) (Tr.node (17179869184, 29450301130) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29510324926) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000377391) (Tr.node (17179869184, 29482225265) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551961151) .nil .nil) .nil))) tailBranch106658

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106673 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30901016647) (Tr.node (17179869184, 29779428037) (Tr.node
    (17179869184, 29457361349) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524628346) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30109726360) (Tr.node
    (17179869184, 29502548044) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29579959512) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29444387332) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106674 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32658993817) (Tr.node (17179869184, 30334032388) (Tr.node
    (17179869184, 29610404756) (Tr.node (17179869184, 29450299366) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29510213593) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000342992) (Tr.node (17179869184, 29482201232) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551960280) .nil .nil) .nil))) tailBranch106673

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106688 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30899930794) (Tr.node (17179869184, 29779376668) (Tr.node
    (17179869184, 29457361341) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524624745) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30109210060) (Tr.node
    (17179869184, 29502538752) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29579772830) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29444318343) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106689 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32658256525) (Tr.node (17179869184, 30333991793) (Tr.node
    (17179869184, 29610385211) (Tr.node (17179869184, 29450297603) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29510102279) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000308606) (Tr.node (17179869184, 29482177202) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551959410) .nil .nil) .nil))) tailBranch106688

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106703 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30899269614) (Tr.node (17179869184, 29779343511) (Tr.node
    (17179869184, 29457361246) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524623204) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30108694011) (Tr.node
    (17179869184, 29502532257) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29579610380) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29444254648) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106704 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32657520636) (Tr.node (17179869184, 30333985973) (Tr.node
    (17179869184, 29610374307) (Tr.node (17179869184, 29450295839) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29509978660) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000249144) (Tr.node (17179869184, 29482153175) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551959382) .nil .nil) .nil))) tailBranch106703

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106718 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30898186309) (Tr.node (17179869184, 29779324588) (Tr.node
    (17179869184, 29457361152) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524622861) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30108054550) (Tr.node
    (17179869184, 29502528058) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29579470468) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29444196035) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106719 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32657470058) (Tr.node (17179869184, 30333980156) (Tr.node
    (17179869184, 29610369538) (Tr.node (17179869184, 29450294898) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29509867384) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000189704) (Tr.node (17179869184, 29482133298) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551958512) .nil .nil) .nil))) tailBranch106718

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106733 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30896578306) (Tr.node (17179869184, 29779305671) (Tr.node
    (17179869184, 29457360657) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524622856) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30107538944) (Tr.node
    (17179869184, 29502525656) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29579308103) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29444132357) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106734 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32657305508) (Tr.node (17179869184, 30333977790) (Tr.node
    (17179869184, 29610358642) (Tr.node (17179869184, 29450293956) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29509767797) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000130288) (Tr.node (17179869184, 29482117175) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551958485) .nil .nil) .nil))) tailBranch106733

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106748 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30894971849) (Tr.node (17179869184, 29779286761) (Tr.node
    (17179869184, 29457360161) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524622851) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30107023588) (Tr.node
    (17179869184, 29502523254) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29579145777) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29444068686) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106749 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32657141270) (Tr.node (17179869184, 30333975426) (Tr.node
    (17179869184, 29610347749) (Tr.node (17179869184, 29450293015) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29509668228) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000070895) (Tr.node (17179869184, 29482101055) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551958458) .nil .nil) .nil))) tailBranch106748

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106763 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30893890756) (Tr.node (17179869184, 29779253662) (Tr.node
    (17179869184, 29457360067) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524622509) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30106618563) (Tr.node
    (17179869184, 29502522150) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29578983491) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29444010094) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106764 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656977342) (Tr.node (17179869184, 30333945411) (Tr.node
    (17179869184, 29610328244) (Tr.node (17179869184, 29450292639) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29509579693) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29999979706) (Tr.node (17179869184, 29482081188) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551958431) .nil .nil) .nil))) tailBranch106763

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106778 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30893230619) (Tr.node (17179869184, 29779234760) (Tr.node
    (17179869184, 29457359572) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524622504) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30106103762) (Tr.node
    (17179869184, 29502521846) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29578821244) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29443956368) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106779 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656928727) (Tr.node (17179869184, 30333943042) (Tr.node
    (17179869184, 29610297644) (Tr.node (17179869184, 29450291698) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29509491173) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29999849965) (Tr.node (17179869184, 29482057183) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551958403) .nil .nil) .nil))) tailBranch106778

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106793 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30892887627) (Tr.node (17179869184, 29779226098) (Tr.node
    (17179869184, 29457359477) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524622499) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30105699079) (Tr.node
    (17179869184, 29502520742) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29578681481) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29443897791) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106794 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656880203) (Tr.node (17179869184, 30333937305) (Tr.node
    (17179869184, 29610253469) (Tr.node (17179869184, 29450289937) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29509413032) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29999758833) (Tr.node (17179869184, 29482033183) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551957535) .nil .nil) .nil))) tailBranch106793

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106808 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30892544963) (Tr.node (17179869184, 29779217438) (Tr.node
    (17179869184, 29457359382) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524622494) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30105294592) (Tr.node
    (17179869184, 29502519639) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29578541752) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29443839221) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106809 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656831770) (Tr.node (17179869184, 30333931571) (Tr.node
    (17179869184, 29610209306) (Tr.node (17179869184, 29450288176) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29509334904) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29999667737) (Tr.node (17179869184, 29482009185) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551956668) .nil .nil) .nil))) tailBranch106808

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106823 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30891887422) (Tr.node (17179869184, 29779215067) (Tr.node
    (17179869184, 29457359375) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524622153) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30104986810) (Tr.node
    (17179869184, 29502518536) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29578422811) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29443775592) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106824 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656671888) (Tr.node (17179869184, 30333925841) (Tr.node
    (17179869184, 29610178725) (Tr.node (17179869184, 29450285340) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29509266502) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29999538179) (Tr.node (17179869184, 29481989328) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551953787) .nil .nil) .nil))) tailBranch106823

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106838 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30891545161) (Tr.node (17179869184, 29779215048) (Tr.node
    (17179869184, 29457359141) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524622148) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30104679176) (Tr.node
    (17179869184, 29502518231) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29578283155) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29443711971) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106839 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656624145) (Tr.node (17179869184, 30333923502) (Tr.node
    (17179869184, 29610159231) (Tr.node (17179869184, 29450283580) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29509207175) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29999363441) (Tr.node (17179869184, 29481969474) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551952919) .nil .nil) .nil))) tailBranch106838

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106853 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30891415846) (Tr.node (17179869184, 29779213452) (Tr.node
    (17179869184, 29457358906) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524621807) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30104275374) (Tr.node
    (17179869184, 29502518228) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29578164266) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29443653421) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106854 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656465780) (Tr.node (17179869184, 30333893822) (Tr.node
    (17179869184, 29610148335) (Tr.node (17179869184, 29450280745) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29509138799) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29999188770) (Tr.node (17179869184, 29481945489) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551950040) .nil .nil) .nil))) tailBranch106853

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106868 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30891286653) (Tr.node (17179869184, 29779211857) (Tr.node
    (17179869184, 29457358672) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524621466) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30103871767) (Tr.node
    (17179869184, 29502518225) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29578045407) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29443594878) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106869 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656307711) (Tr.node (17179869184, 30333864161) (Tr.node
    (17179869184, 29610137442) (Tr.node (17179869184, 29450277911) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29509070435) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29999014166) (Tr.node (17179869184, 29481921507) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551947161) .nil .nil) .nil))) tailBranch106868

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106883 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30890945871) (Tr.node (17179869184, 29779204767) (Tr.node
    (17179869184, 29457357899) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524621124) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30103359151) (Tr.node
    (17179869184, 29502518028) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29577945626) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29443536343) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106884 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32655287570) (Tr.node (17179869184, 30333861811) (Tr.node
    (17179869184, 29610126552) (Tr.node (17179869184, 29450273748) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29509011136) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29998884760) (Tr.node (17179869184, 29481893008) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551941102) .nil .nil) .nil))) tailBranch106883

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106898 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30890605414) (Tr.node (17179869184, 29779188274) (Tr.node
    (17179869184, 29457357665) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524621120) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30102955884) (Tr.node
    (17179869184, 29502518025) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29577845870) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29443482664) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106899 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32652662568) (Tr.node (17179869184, 30333832216) (Tr.node
    (17179869184, 29610115665) (Tr.node (17179869184, 29450270915) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29508942798) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29998793767) (Tr.node (17179869184, 29481859601) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551938224) .nil .nil) .nil))) tailBranch106898

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106913 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30889954046) (Tr.node (17179869184, 29779158473) (Tr.node
    (17179869184, 29457357657) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524620597) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30102552811) (Tr.node
    (17179869184, 29502518022) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29577727107) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29443433631) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106914 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32650042432) (Tr.node (17179869184, 30333829860) (Tr.node
    (17179869184, 29610096209) (Tr.node (17179869184, 29450266754) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29508883519) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29998664477) (Tr.node (17179869184, 29481831110) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551935347) .nil .nil) .nil))) tailBranch106913

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106928 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30889303298) (Tr.node (17179869184, 29779128683) (Tr.node
    (17179869184, 29457357649) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524620075) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30102149931) (Tr.node
    (17179869184, 29502518020) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29577608372) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29443384605) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106929 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32647427143) (Tr.node (17179869184, 30333827507) (Tr.node
    (17179869184, 29610076758) (Tr.node (17179869184, 29450262593) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29508824251) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29998535237) (Tr.node (17179869184, 29481802622) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551932470) .nil .nil) .nil))) tailBranch106928

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106943 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30888653167) (Tr.node (17179869184, 29779081702) (Tr.node
    (17179869184, 29457357555) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524620070) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30101638470) (Tr.node
    (17179869184, 29502517716) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29577489666) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29443340012) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106944 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32646407725) (Tr.node (17179869184, 30333821925) (Tr.node
    (17179869184, 29610065876) (Tr.node (17179869184, 29450259760) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29508764993) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29998361064) (Tr.node (17179869184, 29481769232) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551931602) .nil .nil) .nil))) tailBranch106943

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106958 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30887594671) (Tr.node (17179869184, 29779013649) (Tr.node
    (17179869184, 29457357547) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524620065) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30101005609) (Tr.node
    (17179869184, 29502517412) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29577389994) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29443290997) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106959 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32643805683) (Tr.node (17179869184, 30333816347) (Tr.node
    (17179869184, 29610061089) (Tr.node (17179869184, 29450258000) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29508714142) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29998135310) (Tr.node (17179869184, 29481740753) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551931574) .nil .nil) .nil))) tailBranch106958

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106973 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30886945432) (Tr.node (17179869184, 29778920646) (Tr.node
    (17179869184, 29457357454) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524619543) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30100373053) (Tr.node
    (17179869184, 29502517109) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29577271350) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29443237354) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106974 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32638902624) (Tr.node (17179869184, 30333814013) (Tr.node
    (17179869184, 29610059927) (Tr.node (17179869184, 29450257059) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29508654906) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29997961254) (Tr.node (17179869184, 29481712277) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551931219) .nil .nil) .nil))) tailBranch106973

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106988 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30886296807) (Tr.node (17179869184, 29778827673) (Tr.node
    (17179869184, 29457357360) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524619022) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30099740801) (Tr.node
    (17179869184, 29502516805) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29577152735) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29443183718) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch106989 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32634008570) (Tr.node (17179869184, 30333811680) (Tr.node
    (17179869184, 29610058766) (Tr.node (17179869184, 29450256117) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29508595681) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29997787264) (Tr.node (17179869184, 29481683806) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551930864) .nil .nil) .nil))) tailBranch106988

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107003 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30885956881) (Tr.node (17179869184, 29778734730) (Tr.node
    (17179869184, 29457356868) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524617133) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30099230157) (Tr.node
    (17179869184, 29502515707) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29577013519) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29443130088) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107004 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32626114751) (Tr.node (17179869184, 30333806136) (Tr.node
    (17179869184, 29610058765) (Tr.node (17179869184, 29450255176) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29508544855) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29997658193) (Tr.node (17179869184, 29481650438) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551930836) .nil .nil) .nil))) tailBranch107003

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107018 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30885617277) (Tr.node (17179869184, 29778613007) (Tr.node
    (17179869184, 29457356774) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524613027) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30098828046) (Tr.node
    (17179869184, 29502515404) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29576894957) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29443076465) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107019 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32614522438) (Tr.node (17179869184, 30333803814) (Tr.node
    (17179869184, 29610058764) (Tr.node (17179869184, 29450254799) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29508485652) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29997484356) (Tr.node (17179869184, 29481621975) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551930482) .nil .nil) .nil))) tailBranch107018

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107033 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30885486848) (Tr.node (17179869184, 29778458652) (Tr.node
    (17179869184, 29457356680) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524611139) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30098521432) (Tr.node
    (17179869184, 29502515401) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29576776424) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29443018009) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107034 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32606651331) (Tr.node (17179869184, 30333774683) (Tr.node
    (17179869184, 29610057466) (Tr.node (17179869184, 29450254732) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29508417439) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29997355368) (Tr.node (17179869184, 29481588618) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551928639) .nil .nil) .nil))) tailBranch107033

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107048 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30885356543) (Tr.node (17179869184, 29778304346) (Tr.node
    (17179869184, 29457356586) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524609250) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30098214965) (Tr.node
    (17179869184, 29502515398) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29576657919) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442959560) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107049 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32598794574) (Tr.node (17179869184, 30333745571) (Tr.node
    (17179869184, 29610056167) (Tr.node (17179869184, 29450254666) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29508349237) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29997226430) (Tr.node (17179869184, 29481555267) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551926796) .nil .nil) .nil))) tailBranch107048

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107063 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30885018383) (Tr.node (17179869184, 29778182721) (Tr.node
    (17179869184, 29457356578) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524607363) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097990919) (Tr.node
    (17179869184, 29502515202) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29576518853) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442905955) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107064 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32590952115) (Tr.node (17179869184, 30333716477) (Tr.node
    (17179869184, 29610051120) (Tr.node (17179869184, 29450254289) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29508290063) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29997097542) (Tr.node (17179869184, 29481516637) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551926442) .nil .nil) .nil))) tailBranch107063

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107078 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30884680542) (Tr.node (17179869184, 29778089876) (Tr.node
    (17179869184, 29457356346) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524606841) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097836351) (Tr.node
    (17179869184, 29502515199) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29576400401) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442856983) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107079 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32583123902) (Tr.node (17179869184, 30333714139) (Tr.node
    (17179869184, 29610049822) (Tr.node (17179869184, 29450253349) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29508230899) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29997006741) (Tr.node (17179869184, 29481483295) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551924600) .nil .nil) .nil))) tailBranch107078

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107093 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30884038858) (Tr.node (17179869184, 29778021916) (Tr.node
    (17179869184, 29457355577) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524604954) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097738353) (Tr.node
    (17179869184, 29502515197) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29576300901) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442812435) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107094 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32571665895) (Tr.node (17179869184, 30333711802) (Tr.node
    (17179869184, 29610044779) (Tr.node (17179869184, 29450251593) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29508162737) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29996877967) (Tr.node (17179869184, 29481444678) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551924246) .nil .nil) .nil))) tailBranch107093

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107108 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30883397777) (Tr.node (17179869184, 29777953977) (Tr.node
    (17179869184, 29457354809) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524603068) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097640403) (Tr.node
    (17179869184, 29502515194) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29576201425) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442767892) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107109 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32560228626) (Tr.node (17179869184, 30333709466) (Tr.node
    (17179869184, 29610039738) (Tr.node (17179869184, 29450249837) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29508094587) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29996749244) (Tr.node (17179869184, 29481406067) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551923891) .nil .nil) .nil))) tailBranch107108

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107123 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30882357859) (Tr.node (17179869184, 29777861239) (Tr.node
    (17179869184, 29457354040) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524602545) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097586114) (Tr.node
    (17179869184, 29502514998) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29576083069) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442727560) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107124 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32544505313) (Tr.node (17179869184, 30333704065) (Tr.node
    (17179869184, 29610034698) (Tr.node (17179869184, 29450248897) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29508035451) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29996620569) (Tr.node (17179869184, 29481372738) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551922052) .nil .nil) .nil))) tailBranch107123

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107138 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30880824122) (Tr.node (17179869184, 29777768530) (Tr.node
    (17179869184, 29457353807) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524600660) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097488281) (Tr.node
    (17179869184, 29502514995) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29575983637) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442691230) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107139 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32523834505) (Tr.node (17179869184, 30333701740) (Tr.node
    (17179869184, 29610029660) (Tr.node (17179869184, 29450247957) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507967327) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29996447414) (Tr.node (17179869184, 29481334139) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551920213) .nil .nil) .nil))) tailBranch107138

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107153 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30879785734) (Tr.node (17179869184, 29777700642) (Tr.node
    (17179869184, 29457353039) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524600138) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097434027) (Tr.node
    (17179869184, 29502514800) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29575865342) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442654905) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107154 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32508159466) (Tr.node (17179869184, 30333672914) (Tr.node
    (17179869184, 29610024622) (Tr.node (17179869184, 29450246202) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507899214) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29996223229) (Tr.node (17179869184, 29481300819) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551915733) .nil .nil) .nil))) tailBranch107153

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107168 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30878748318) (Tr.node (17179869184, 29777632776) (Tr.node
    (17179869184, 29457352271) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524599616) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097379798) (Tr.node
    (17179869184, 29502514605) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29575747076) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442618584) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107169 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32492512595) (Tr.node (17179869184, 30333644106) (Tr.node
    (17179869184, 29610019587) (Tr.node (17179869184, 29450244447) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507831114) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29995999129) (Tr.node (17179869184, 29481267504) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551911254) .nil .nil) .nil))) tailBranch107168

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107183 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30877219895) (Tr.node (17179869184, 29777540174) (Tr.node
    (17179869184, 29457350658) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524599611) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097356344) (Tr.node
    (17179869184, 29502513727) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29575647707) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442586053) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107184 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32481142545) (Tr.node (17179869184, 30333559414) (Tr.node
    (17179869184, 29610018287) (Tr.node (17179869184, 29450242692) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507753399) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29995717511) (Tr.node (17179869184, 29481228924) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551906776) .nil .nil) .nil))) tailBranch107183

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107198 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30875106814) (Tr.node (17179869184, 29777419018) (Tr.node
    (17179869184, 29457349890) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524599605) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097350942) (Tr.node
    (17179869184, 29502513532) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29575529503) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442557102) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107199 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32469792853) (Tr.node (17179869184, 30333389540) (Tr.node
    (17179869184, 29610016987) (Tr.node (17179869184, 29450241753) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507685321) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29995371862) (Tr.node (17179869184, 29481184695) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551898506) .nil .nil) .nil))) tailBranch107198

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107213 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30872995704) (Tr.node (17179869184, 29777326466) (Tr.node
    (17179869184, 29457349658) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524599084) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097327522) (Tr.node
    (17179869184, 29502512654) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29575430178) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442531522) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107214 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32454246221) (Tr.node (17179869184, 30333105298) (Tr.node
    (17179869184, 29610011958) (Tr.node (17179869184, 29450239998) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507617255) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29995090436) (Tr.node (17179869184, 29481134432) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551890238) .nil .nil) .nil))) tailBranch107213

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107228 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30870886563) (Tr.node (17179869184, 29777233944) (Tr.node
    (17179869184, 29457349425) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524598563) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097304114) (Tr.node
    (17179869184, 29502511776) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29575330876) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442505945) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107229 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32438727327) (Tr.node (17179869184, 30332821236) (Tr.node
    (17179869184, 29610006931) (Tr.node (17179869184, 29450238245) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507549201) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29994809118) (Tr.node (17179869184, 29481084176) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551881971) .nil .nil) .nil))) tailBranch107228

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107243 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30869362333) (Tr.node (17179869184, 29777166150) (Tr.node
    (17179869184, 29457349417) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524598557) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097280716) (Tr.node
    (17179869184, 29502509726) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29575248797) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442483529) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107244 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32427424472) (Tr.node (17179869184, 30332651557) (Tr.node
    (17179869184, 29609995751) (Tr.node (17179869184, 29450237305) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507490136) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29994585344) (Tr.node (17179869184, 29481033928) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551868766) .nil .nil) .nil))) tailBranch107243

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107258 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30867257704) (Tr.node (17179869184, 29777119236) (Tr.node
    (17179869184, 29457349409) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524598225) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097226749) (Tr.node
    (17179869184, 29502508849) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29575149548) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442464064) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107259 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32411968779) (Tr.node (17179869184, 30332367934) (Tr.node
    (17179869184, 29609975999) (Tr.node (17179869184, 29450235552) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507439422) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29994361656) (Tr.node (17179869184, 29480977267) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551849472) .nil .nil) .nil))) tailBranch107258

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107273 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30865155031) (Tr.node (17179869184, 29777072336) (Tr.node
    (17179869184, 29457349176) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524598220) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097203362) (Tr.node
    (17179869184, 29502506800) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29575031510) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442447342) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107274 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32400699222) (Tr.node (17179869184, 30332084490) (Tr.node
    (17179869184, 29609964823) (Tr.node (17179869184, 29450233799) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507396419) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29994080708) (Tr.node (17179869184, 29480927033) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551836271) .nil .nil) .nil))) tailBranch107273

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107288 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30863054312) (Tr.node (17179869184, 29777025451) (Tr.node
    (17179869184, 29457348944) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524598215) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097179986) (Tr.node
    (17179869184, 29502504751) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29574913500) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442430622) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107289 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32389449628) (Tr.node (17179869184, 30331801223) (Tr.node
    (17179869184, 29609953651) (Tr.node (17179869184, 29450232046) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507353424) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29993799867) (Tr.node (17179869184, 29480876806) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551823073) .nil .nil) .nil))) tailBranch107288

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107290 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103651 tailBranch107289

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107303 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30861534255) (Tr.node (17179869184, 29776978582) (Tr.node
    (17179869184, 29457348177) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524597883) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097126131) (Tr.node
    (17179869184, 29502503873) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29574795519) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442416436) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107304 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32374091743) (Tr.node (17179869184, 30331631785) (Tr.node
    (17179869184, 29609933920) (Tr.node (17179869184, 29450229228) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507317500) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29993576394) (Tr.node (17179869184, 29480820172) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551814811) .nil .nil) .nil))) tailBranch107303

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107305 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103665 tailBranch107304

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107318 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30860015607) (Tr.node (17179869184, 29776948718) (Tr.node
    (17179869184, 29457346568) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524597878) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30097029304) (Tr.node
    (17179869184, 29502503678) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29574677566) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442399720) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107319 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32354005313) (Tr.node (17179869184, 30331546997) (Tr.node
    (17179869184, 29609903220) (Tr.node (17179869184, 29450225094) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507274521) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29993295792) (Tr.node (17179869184, 29480769960) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551806551) .nil .nil) .nil))) tailBranch107318

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107320 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103679 tailBranch107319

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107333 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30858982221) (Tr.node (17179869184, 29776901885) (Tr.node
    (17179869184, 29457345802) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524597873) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30096877051) (Tr.node
    (17179869184, 29502503675) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29574578419) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442380269) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107334 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32333954277) (Tr.node (17179869184, 30331517794) (Tr.node
    (17179869184, 29609883498) (Tr.node (17179869184, 29450222277) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507231550) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29992951614) (Tr.node (17179869184, 29480725781) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551793363) .nil .nil) .nil))) tailBranch107333

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107335 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103693 tailBranch107334

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107348 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30857949792) (Tr.node (17179869184, 29776855066) (Tr.node
    (17179869184, 29457345036) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524597868) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30096724870) (Tr.node
    (17179869184, 29502503672) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29574479297) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442360821) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107349 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32313938511) (Tr.node (17179869184, 30331488609) (Tr.node
    (17179869184, 29609863781) (Tr.node (17179869184, 29450219460) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507188586) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29992607568) (Tr.node (17179869184, 29480681609) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551780179) .nil .nil) .nil))) tailBranch107348

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107350 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103707 tailBranch107349

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107363 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30857308183) (Tr.node (17179869184, 29776825222) (Tr.node
    (17179869184, 29457344270) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524597537) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30096504910) (Tr.node
    (17179869184, 29502503670) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29574361438) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442338431) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107364 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32298665227) (Tr.node (17179869184, 30331459443) (Tr.node
    (17179869184, 29609852613) (Tr.node (17179869184, 29450217707) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507152684) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29992327241) (Tr.node (17179869184, 29480637443) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551760926) .nil .nil) .nil))) tailBranch107363

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107365 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103721 tailBranch107364

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107378 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30856964410) (Tr.node (17179869184, 29776808539) (Tr.node
    (17179869184, 29457344037) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524597532) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30096285055) (Tr.node
    (17179869184, 29502503371) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29574223234) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442316043) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107379 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32278728426) (Tr.node (17179869184, 30331456856) (Tr.node
    (17179869184, 29609832910) (Tr.node (17179869184, 29450214891) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507123207) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29991983484) (Tr.node (17179869184, 29480593284) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551747746) .nil .nil) .nil))) tailBranch107378

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107380 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103735 tailBranch107379

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107393 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30856620954) (Tr.node (17179869184, 29776778718) (Tr.node
    (17179869184, 29457343805) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524597014) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30096065304) (Tr.node
    (17179869184, 29502502290) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29574063076) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442290509) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107394 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32263500940) (Tr.node (17179869184, 30331427752) (Tr.node
    (17179869184, 29609802269) (Tr.node (17179869184, 29450213139) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507099521) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29991639857) (Tr.node (17179869184, 29480543113) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551739489) .nil .nil) .nil))) tailBranch107393

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107395 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103749 tailBranch107394

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107408 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30856277815) (Tr.node (17179869184, 29776748907) (Tr.node
    (17179869184, 29457343572) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524596496) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095845657) (Tr.node
    (17179869184, 29502501209) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29573902956) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442264978) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107409 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32248300052) (Tr.node (17179869184, 30331398666) (Tr.node
    (17179869184, 29609771636) (Tr.node (17179869184, 29450211387) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507075839) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29991296362) (Tr.node (17179869184, 29480492949) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551731235) .nil .nil) .nil))) tailBranch107408

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107410 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103763 tailBranch107409

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107423 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30855639516) (Tr.node (17179869184, 29776702194) (Tr.node
    (17179869184, 29457342807) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524594629) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095693720) (Tr.node
    (17179869184, 29502498859) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29573719288) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442239450) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107424 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32228484883) (Tr.node (17179869184, 30331314555) (Tr.node
    (17179869184, 29609741012) (Tr.node (17179869184, 29450208573) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507057312) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29991016394) (Tr.node (17179869184, 29480448808) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551718066) .nil .nil) .nil))) tailBranch107423

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107425 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103777 tailBranch107424

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107438 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30854615982) (Tr.node (17179869184, 29776634811) (Tr.node
    (17179869184, 29457342574) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524594111) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095597004) (Tr.node
    (17179869184, 29502494752) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29573535663) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442210571) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107439 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32213329380) (Tr.node (17179869184, 30331146993) (Tr.node
    (17179869184, 29609721322) (Tr.node (17179869184, 29450205758) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507033640) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29990673186) (Tr.node (17179869184, 29480410303) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551698842) .nil .nil) .nil))) tailBranch107438

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107440 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103791 tailBranch107439

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107453 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30853117635) (Tr.node (17179869184, 29776543002) (Tr.node
    (17179869184, 29457342566) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524594106) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095543057) (Tr.node
    (17179869184, 29502492402) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29573326901) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442185048) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107454 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32198200211) (Tr.node (17179869184, 30330867663) (Tr.node
    (17179869184, 29609710157) (Tr.node (17179869184, 29450201631) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29507015118) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29990260361) (Tr.node (17179869184, 29480366175) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551679622) .nil .nil) .nil))) tailBranch107453

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107455 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103805 tailBranch107454

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107468 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30851620665) (Tr.node (17179869184, 29776451222) (Tr.node
    (17179869184, 29457342558) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524594101) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095489135) (Tr.node
    (17179869184, 29502490052) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29573118188) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442159529) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107469 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32183097286) (Tr.node (17179869184, 30330588507) (Tr.node
    (17179869184, 29609698995) (Tr.node (17179869184, 29450197504) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506996600) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29989847692) (Tr.node (17179869184, 29480322055) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551660407) .nil .nil) .nil))) tailBranch107468

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107470 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103819 tailBranch107469

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107483 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30850125069) (Tr.node (17179869184, 29776383890) (Tr.node
    (17179869184, 29457342467) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524593584) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095465537) (Tr.node
    (17179869184, 29502488971) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29572882751) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442130661) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107484 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32171990666) (Tr.node (17179869184, 30330169553) (Tr.node
    (17179869184, 29609693951) (Tr.node (17179869184, 29450194691) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506978084) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29989435181) (Tr.node (17179869184, 29480271933) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551634004) .nil .nil) .nil))) tailBranch107483

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107485 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103833 tailBranch107484

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107498 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30848067728) (Tr.node (17179869184, 29776337214) (Tr.node
    (17179869184, 29457341985) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524593578) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095459898) (Tr.node
    (17179869184, 29502487890) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29572674132) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442098239) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107499 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32160903245) (Tr.node (17179869184, 30329750861) (Tr.node
    (17179869184, 29609688908) (Tr.node (17179869184, 29450190565) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506954431) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29989092420) (Tr.node (17179869184, 29480227825) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551614795) .nil .nil) .nil))) tailBranch107498

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107500 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103847 tailBranch107499

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107513 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30845360541) (Tr.node (17179869184, 29776269932) (Tr.node
    (17179869184, 29457340805) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524593250) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095454261) (Tr.node
    (17179869184, 29502485542) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29572490699) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442062057) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107514 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32145893210) (Tr.node (17179869184, 30329472071) (Tr.node
    (17179869184, 29609687581) (Tr.node (17179869184, 29450187753) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506925014) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29988680251) (Tr.node (17179869184, 29480183723) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551595591) .nil .nil) .nil))) tailBranch107513

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107515 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103861 tailBranch107514

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107528 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30842655831) (Tr.node (17179869184, 29776202671) (Tr.node
    (17179869184, 29457339625) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524592922) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095448627) (Tr.node
    (17179869184, 29502483194) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29572307310) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29442025880) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107529 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32130909033) (Tr.node (17179869184, 30329193454) (Tr.node
    (17179869184, 29609686255) (Tr.node (17179869184, 29450184940) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506895602) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29988268238) (Tr.node (17179869184, 29480139628) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551576390) .nil .nil) .nil))) tailBranch107528

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107530 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103875 tailBranch107529

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107543 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30839215049) (Tr.node (17179869184, 29776135432) (Tr.node
    (17179869184, 29457339143) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524592917) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095425107) (Tr.node
    (17179869184, 29502479094) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29572123965) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29441985739) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107544 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32111441859) (Tr.node (17179869184, 30328775736) (Tr.node
    (17179869184, 29609686251) (Tr.node (17179869184, 29450182128) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506871959) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29987780541) (Tr.node (17179869184, 29480095539) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551563234) .nil .nil) .nil))) tailBranch107543

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107545 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103889 tailBranch107544

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107558 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30836514648) (Tr.node (17179869184, 29776043877) (Tr.node
    (17179869184, 29457337963) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524592589) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095419473) (Tr.node
    (17179869184, 29502472759) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29571964153) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29441945602) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107559 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32096501904) (Tr.node (17179869184, 30328191071) (Tr.node
    (17179869184, 29609686248) (Tr.node (17179869184, 29450179316) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506842559) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29987368815) (Tr.node (17179869184, 29480057073) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551554981) .nil .nil) .nil))) tailBranch107558

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107560 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103903 tailBranch107559

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107573 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30833080861) (Tr.node (17179869184, 29775924281) (Tr.node
    (17179869184, 29457337481) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524591107) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095395987) (Tr.node
    (17179869184, 29502463703) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29571804380) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29441909437) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107574 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32077109655) (Tr.node (17179869184, 30327411721) (Tr.node
    (17179869184, 29609684924) (Tr.node (17179869184, 29450177565) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506806775) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29986881518) (Tr.node (17179869184, 29480018613) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551541832) .nil .nil) .nil))) tailBranch107573

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107575 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103917 tailBranch107574

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107588 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30829650206) (Tr.node (17179869184, 29775804723) (Tr.node
    (17179869184, 29457336999) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524589625) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095372513) (Tr.node
    (17179869184, 29502454648) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29571644644) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29441873276) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107589 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32057750584) (Tr.node (17179869184, 30326632854) (Tr.node
    (17179869184, 29609683600) (Tr.node (17179869184, 29450175814) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506770998) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29986394407) (Tr.node (17179869184, 29479980159) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551528686) .nil .nil) .nil))) tailBranch107588

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107590 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103931 tailBranch107589

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107603 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30825401281) (Tr.node (17179869184, 29775713239) (Tr.node
    (17179869184, 29457335821) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524588144) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095366875) (Tr.node
    (17179869184, 29502442392) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29571506796) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29441833155) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107604 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32038424577) (Tr.node (17179869184, 30325631950) (Tr.node
    (17179869184, 29609678578) (Tr.node (17179869184, 29450173004) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506741610) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29985983094) (Tr.node (17179869184, 29479946940) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551520437) .nil .nil) .nil))) tailBranch107603

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107605 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103945 tailBranch107604

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107618 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30821156224) (Tr.node (17179869184, 29775621784) (Tr.node
    (17179869184, 29457333639) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524586662) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095343434) (Tr.node
    (17179869184, 29502433340) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29571389212) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29441788869) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107619 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32014119823) (Tr.node (17179869184, 30324853922) (Tr.node
    (17179869184, 29609667480) (Tr.node (17179869184, 29450171254) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506712228) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29985641123) (Tr.node (17179869184, 29479908498) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551515947) .nil .nil) .nil))) tailBranch107618

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107620 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103959 tailBranch107619

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107633 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30817733517) (Tr.node (17179869184, 29775502358) (Tr.node
    (17179869184, 29457332460) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524583198) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095290047) (Tr.node
    (17179869184, 29502424289) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29571290275) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29441740214) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107634 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31994851574) (Tr.node (17179869184, 30324076376) (Tr.node
    (17179869184, 29609647937) (Tr.node (17179869184, 29450170313) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506676472) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29985362051) (Tr.node (17179869184, 29479875287) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551507703) .nil .nil) .nil))) tailBranch107633

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107635 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103973 tailBranch107634

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107648 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30814313920) (Tr.node (17179869184, 29775382971) (Tr.node
    (17179869184, 29457331282) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524579734) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095236686) (Tr.node
    (17179869184, 29502415240) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29571191362) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29441691565) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107649 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31975616067) (Tr.node (17179869184, 30323299312) (Tr.node
    (17179869184, 29609628399) (Tr.node (17179869184, 29450169373) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506640722) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29985083085) (Tr.node (17179869184, 29479842082) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551499460) .nil .nil) .nil))) tailBranch107648

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107650 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103987 tailBranch107649

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107663 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30811625680) (Tr.node (17179869184, 29775231929) (Tr.node
    (17179869184, 29457330104) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524578253) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095183350) (Tr.node
    (17179869184, 29502402993) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29571073872) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29441647295) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107664 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31951452875) (Tr.node (17179869184, 30322301328) (Tr.node
    (17179869184, 29609617306) (Tr.node (17179869184, 29450167624) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506611353) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29984804225) (Tr.node (17179869184, 29479803659) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551494972) .nil .nil) .nil))) tailBranch107663

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107665 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104001 tailBranch107664

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107678 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30808212986) (Tr.node (17179869184, 29775080935) (Tr.node
    (17179869184, 29457327924) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524577924) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30095088046) (Tr.node
    (17179869184, 29502393946) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29570975002) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29441607195) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107679 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31932274605) (Tr.node (17179869184, 30321055145) (Tr.node
    (17179869184, 29609612282) (Tr.node (17179869184, 29450165875) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506587736) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29984462847) (Tr.node (17179869184, 29479770462) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551493106) .nil .nil) .nil))) tailBranch107678

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107680 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104015 tailBranch107679

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107693 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30803991057) (Tr.node (17179869184, 29774894614) (Tr.node
    (17179869184, 29457326746) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524576444) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094938737) (Tr.node
    (17179869184, 29502384901) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29570876155) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29441567100) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107694 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31908201944) (Tr.node (17179869184, 30319533588) (Tr.node
    (17179869184, 29609607260) (Tr.node (17179869184, 29450163068) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506569244) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29984184176) (Tr.node (17179869184, 29479732051) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551492729) .nil .nil) .nil))) tailBranch107693

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107695 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104029 tailBranch107694

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107708 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30799772950) (Tr.node (17179869184, 29774708353) (Tr.node
    (17179869184, 29457325568) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524574964) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094789498) (Tr.node
    (17179869184, 29502375857) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29570777332) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29441527010) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107709 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31884169911) (Tr.node (17179869184, 30318012972) (Tr.node
    (17179869184, 29609602239) (Tr.node (17179869184, 29450160261) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506550755) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29983905610) (Tr.node (17179869184, 29479693646) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551492351) .nil .nil) .nil))) tailBranch107708

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107710 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104043 tailBranch107709

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107723 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30794662946) (Tr.node (17179869184, 29774483107) (Tr.node
    (17179869184, 29457323389) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524571506) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094694284) (Tr.node
    (17179869184, 29502366815) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29570659969) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29441490882) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107724 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31865072966) (Tr.node (17179869184, 30316493296) (Tr.node
    (17179869184, 29609600909) (Tr.node (17179869184, 29450156147) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506527152) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29983564670) (Tr.node (17179869184, 29479649649) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551491974) .nil .nil) .nil))) tailBranch107723

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107725 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104057 tailBranch107724

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107738 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30788577417) (Tr.node (17179869184, 29774296952) (Tr.node
    (17179869184, 29457321211) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524568049) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094545213) (Tr.node
    (17179869184, 29502354580) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29570561189) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29441450803) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107739 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31846008144) (Tr.node (17179869184, 30315249707) (Tr.node
    (17179869184, 29609600905) (Tr.node (17179869184, 29450153341) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506497815) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29983155113) (Tr.node (17179869184, 29479599682) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551491956) .nil .nil) .nil))) tailBranch107738

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107740 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104071 tailBranch107739

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107753 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30782497383) (Tr.node (17179869184, 29774071862) (Tr.node
    (17179869184, 29457317726) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524564592) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094450065) (Tr.node
    (17179869184, 29502345540) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29570443886) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29441410728) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107754 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31831283967) (Tr.node (17179869184, 30313732086) (Tr.node
    (17179869184, 29609599864) (Tr.node (17179869184, 29450151593) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506468484) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29982670712) (Tr.node (17179869184, 29479555697) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551491579) .nil .nil) .nil))) tailBranch107753

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107755 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104085 tailBranch107754

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107768 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30776422834) (Tr.node (17179869184, 29773846843) (Tr.node
    (17179869184, 29457314242) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524561136) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094354962) (Tr.node
    (17179869184, 29502336501) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29570326612) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29441370658) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107769 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31816584474) (Tr.node (17179869184, 30312215402) (Tr.node
    (17179869184, 29609598823) (Tr.node (17179869184, 29450149844) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506439157) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29982186494) (Tr.node (17179869184, 29479511718) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551491202) .nil .nil) .nil))) tailBranch107768

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107770 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104099 tailBranch107769

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107783 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30769293482) (Tr.node (17179869184, 29773660841) (Tr.node
    (17179869184, 29457312065) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524559656) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094259904) (Tr.node
    (17179869184, 29502324273) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29570227894) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29441334546) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107784 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31797630679) (Tr.node (17179869184, 30310398190) (Tr.node
    (17179869184, 29609594390) (Tr.node (17179869184, 29450148904) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506415568) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29981702458) (Tr.node (17179869184, 29479467746) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551490826) .nil .nil) .nil))) tailBranch107783

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107785 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104113 tailBranch107784

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107798 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30763228957) (Tr.node (17179869184, 29773435978) (Tr.node
    (17179869184, 29457309887) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524559327) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094206608) (Tr.node
    (17179869184, 29502315237) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29570146129) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29441294486) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107799 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31782973620) (Tr.node (17179869184, 30308883198) (Tr.node
    (17179869184, 29609593350) (Tr.node (17179869184, 29450147156) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506397092) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29981218606) (Tr.node (17179869184, 29479429370) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551490807) .nil .nil) .nil))) tailBranch107798

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107800 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104127 tailBranch107799

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107813 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30758141499) (Tr.node (17179869184, 29773211185) (Tr.node
    (17179869184, 29457306405) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524557848) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094183053) (Tr.node
    (17179869184, 29502303014) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29570079712) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29441250274) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107814 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31772050188) (Tr.node (17179869184, 30307642637) (Tr.node
    (17179869184, 29609593345) (Tr.node (17179869184, 29450145408) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506383102) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29980809714) (Tr.node (17179869184, 29479396208) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551490431) .nil .nil) .nil))) tailBranch107813

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107815 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104141 tailBranch107814

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107828 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30753058615) (Tr.node (17179869184, 29772986464) (Tr.node
    (17179869184, 29457302923) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524556369) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094159509) (Tr.node
    (17179869184, 29502290792) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29570013312) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29441206068) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107829 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31761144947) (Tr.node (17179869184, 30306402839) (Tr.node
    (17179869184, 29609593341) (Tr.node (17179869184, 29450143661) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506369115) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29980400977) (Tr.node (17179869184, 29479363050) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551490055) .nil .nil) .nil))) tailBranch107828

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107830 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104155 tailBranch107829

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107843 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30747012248) (Tr.node (17179869184, 29772719280) (Tr.node
    (17179869184, 29457300746) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524556040) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094153705) (Tr.node
    (17179869184, 29502281759) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569946927) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29441161867) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107844 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31753405657) (Tr.node (17179869184, 30305163805) (Tr.node
    (17179869184, 29609592022) (Tr.node (17179869184, 29450142721) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506350650) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29979917731) (Tr.node (17179869184, 29479324693) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551488198) .nil .nil) .nil))) tailBranch107843

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107845 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104169 tailBranch107844

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107858 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30741937654) (Tr.node (17179869184, 29772405991) (Tr.node
    (17179869184, 29457299569) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524556035) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094130194) (Tr.node
    (17179869184, 29502269542) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569894279) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29441121825) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107859 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31748282981) (Tr.node (17179869184, 30303653067) (Tr.node
    (17179869184, 29609587043) (Tr.node (17179869184, 29450140974) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506327087) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29979434668) (Tr.node (17179869184, 29479291545) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551486342) .nil .nil) .nil))) tailBranch107858

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107860 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104183 tailBranch107859

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107873 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30737748243) (Tr.node (17179869184, 29772138961) (Tr.node
    (17179869184, 29457299086) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524556030) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094124390) (Tr.node
    (17179869184, 29502253661) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569853770) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29441085736) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107874 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31743168793) (Tr.node (17179869184, 30301844097) (Tr.node
    (17179869184, 29609582064) (Tr.node (17179869184, 29450140035) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506297809) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29978870988) (Tr.node (17179869184, 29479253200) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551485966) .nil .nil) .nil))) tailBranch107873

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107875 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104197 tailBranch107874

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107888 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30733562585) (Tr.node (17179869184, 29771872016) (Tr.node
    (17179869184, 29457298602) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524556026) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094118589) (Tr.node
    (17179869184, 29502237783) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569813272) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29441049651) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107889 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31738063066) (Tr.node (17179869184, 30300036239) (Tr.node
    (17179869184, 29609577087) (Tr.node (17179869184, 29450139095) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506268536) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29978307520) (Tr.node (17179869184, 29479214860) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551485590) .nil .nil) .nil))) tailBranch107888

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107890 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104211 tailBranch107889

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107903 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30728503263) (Tr.node (17179869184, 29771647586) (Tr.node
    (17179869184, 29457297425) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524555697) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094118588) (Tr.node
    (17179869184, 29502221907) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569783315) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29441009624) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107904 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31732965770) (Tr.node (17179869184, 30298229489) (Tr.node
    (17179869184, 29609566114) (Tr.node (17179869184, 29450138714) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506239268) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29977657351) (Tr.node (17179869184, 29479181725) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551485571) .nil .nil) .nil))) tailBranch107903

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107905 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104225 tailBranch107904

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107918 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30722489317) (Tr.node (17179869184, 29771380824) (Tr.node
    (17179869184, 29457295251) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524554223) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094118587) (Tr.node
    (17179869184, 29502209696) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569742838) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440973547) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107919 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31729921989) (Tr.node (17179869184, 30296098890) (Tr.node
    (17179869184, 29609546809) (Tr.node (17179869184, 29450138333) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506215720) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29976914352) (Tr.node (17179869184, 29479148595) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551484791) .nil .nil) .nil))) tailBranch107918

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107920 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104239 tailBranch107919

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107933 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30717438214) (Tr.node (17179869184, 29771156522) (Tr.node
    (17179869184, 29457293077) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524553894) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094112542) (Tr.node
    (17179869184, 29502200668) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569690268) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440941214) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107934 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31728401067) (Tr.node (17179869184, 30294294165) (Tr.node
    (17179869184, 29609535840) (Tr.node (17179869184, 29450137952) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506197267) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29976171634) (Tr.node (17179869184, 29479120287) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551484773) .nil .nil) .nil))) tailBranch107933

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107935 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104253 tailBranch107934

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107948 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30712391619) (Tr.node (17179869184, 29770932291) (Tr.node
    (17179869184, 29457290903) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524553565) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094106500) (Tr.node
    (17179869184, 29502191642) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569637710) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440908884) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107949 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31726882645) (Tr.node (17179869184, 30292490545) (Tr.node
    (17179869184, 29609524873) (Tr.node (17179869184, 29450137571) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506178818) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29975429194) (Tr.node (17179869184, 29479091983) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551484754) .nil .nil) .nil))) tailBranch107948

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107950 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104267 tailBranch107949

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107963 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30708220907) (Tr.node (17179869184, 29770746796) (Tr.node
    (17179869184, 29457287428) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524553560) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094106499) (Tr.node
    (17179869184, 29502182617) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569597257) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440876558) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107964 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31726358774) (Tr.node (17179869184, 30290985061) (Tr.node
    (17179869184, 29609513910) (Tr.node (17179869184, 29450136632) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506155283) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29974779903) (Tr.node (17179869184, 29479068120) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551483975) .nil .nil) .nil))) tailBranch107963

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107965 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104281 tailBranch107964

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107978 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30704841319) (Tr.node (17179869184, 29770596344) (Tr.node
    (17179869184, 29457282351) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524553232) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094100468) (Tr.node
    (17179869184, 29502176294) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569556813) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440847769) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107979 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31726311684) (Tr.node (17179869184, 30289183838) (Tr.node
    (17179869184, 29609494634) (Tr.node (17179869184, 29450136252) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506126047) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29974217455) (Tr.node (17179869184, 29479039825) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551483957) .nil .nil) .nil))) tailBranch107978

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107980 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104295 tailBranch107979

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107993 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30700678768) (Tr.node (17179869184, 29770477252) (Tr.node
    (17179869184, 29457277274) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524551760) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094100467) (Tr.node
    (17179869184, 29502172192) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569526883) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440822310) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107994 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31725790721) (Tr.node (17179869184, 30287060783) (Tr.node
    (17179869184, 29609483675) (Tr.node (17179869184, 29450136181) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506090494) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29973735560) (Tr.node (17179869184, 29479006723) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551483938) .nil .nil) .nil))) tailBranch107993

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch107995 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104309 tailBranch107994

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108008 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30696519919) (Tr.node (17179869184, 29770358198) (Tr.node
    (17179869184, 29457272197) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524550289) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094100466) (Tr.node
    (17179869184, 29502168090) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569496960) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440796854) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108009 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31725270609) (Tr.node (17179869184, 30284939026) (Tr.node
    (17179869184, 29609472718) (Tr.node (17179869184, 29450136111) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506054947) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29973253847) (Tr.node (17179869184, 29478973626) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551483920) .nil .nil) .nil))) tailBranch108008

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108010 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104323 tailBranch108009

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108023 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30692364764) (Tr.node (17179869184, 29770207909) (Tr.node
    (17179869184, 29457265216) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524546858) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094094749) (Tr.node
    (17179869184, 29502165730) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569475963) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440774522) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108024 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31725223034) (Tr.node (17179869184, 30282469874) (Tr.node
    (17179869184, 29609453463) (Tr.node (17179869184, 29450136103) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29506019407) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29972692096) (Tr.node (17179869184, 29478945343) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551483142) .nil .nil) .nil))) tailBranch108023

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108025 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104337 tailBranch108024

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108038 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30688995197) (Tr.node (17179869184, 29770057668) (Tr.node
    (17179869184, 29457260141) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524545386) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094089034) (Tr.node
    (17179869184, 29502163370) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569462311) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440749073) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108039 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31724705792) (Tr.node (17179869184, 30280002230) (Tr.node
    (17179869184, 29609423592) (Tr.node (17179869184, 29450136033) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505990188) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29972130556) (Tr.node (17179869184, 29478912256) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551480491) .nil .nil) .nil))) tailBranch108038

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108040 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104351 tailBranch108039

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108053 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30685628619) (Tr.node (17179869184, 29769907474) (Tr.node
    (17179869184, 29457253162) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524541957) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094083322) (Tr.node
    (17179869184, 29502159271) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569441326) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440720303) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108054 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31724658016) (Tr.node (17179869184, 30277883946) (Tr.node
    (17179869184, 29609404344) (Tr.node (17179869184, 29450136026) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505966670) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29971649327) (Tr.node (17179869184, 29478879175) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551474854) .nil .nil) .nil))) tailBranch108053

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108055 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104365 tailBranch108054

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108068 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30682265024) (Tr.node (17179869184, 29769757328) (Tr.node
    (17179869184, 29457246185) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524538528) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094077612) (Tr.node
    (17179869184, 29502155173) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569420345) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440691536) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108069 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31724610319) (Tr.node (17179869184, 30275766953) (Tr.node
    (17179869184, 29609385102) (Tr.node (17179869184, 29450136018) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505943157) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29971168279) (Tr.node (17179869184, 29478846098) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551469218) .nil .nil) .nil))) tailBranch108068

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108070 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104379 tailBranch108069

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108083 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30678126765) (Tr.node (17179869184, 29769607228) (Tr.node
    (17179869184, 29457237002) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524535100) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094077612) (Tr.node
    (17179869184, 29502152814) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569390470) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440666095) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108084 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31724532263) (Tr.node (17179869184, 30273971907) (Tr.node
    (17179869184, 29609355261) (Tr.node (17179869184, 29450136011) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505924723) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29970761240) (Tr.node (17179869184, 29478807846) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551459488) .nil .nil) .nil))) tailBranch108083

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108085 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104393 tailBranch108084

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108098 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30673135217) (Tr.node (17179869184, 29769488353) (Tr.node
    (17179869184, 29457225312) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524528901) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094071663) (Tr.node
    (17179869184, 29502150456) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569350135) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440640657) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108099 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31723930770) (Tr.node (17179869184, 30272471924) (Tr.node
    (17179869184, 29609325429) (Tr.node (17179869184, 29450135940) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29505910750) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29970421984) (Tr.node (17179869184, 29478769601) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29551444555) .nil .nil) .nil))) tailBranch108098

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108100 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch104407 tailBranch108099

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch108113 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30667212179) (Tr.node (17179869184, 29769369514) (Tr.node
    (17179869184, 29457213624) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524525473) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30094071663) (Tr.node
    (17179869184, 29502146360) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29569309811) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29440611902) .nil .nil) .nil)))

end TernaryGoldbach.MinorArcs.G2TailNum
