/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie000
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 53003185156)`. -/
def tailBranch15875 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 53003185156) tailBranch15490 tailBranch15874

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15876 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15875 tailBranch15683

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 98112967458)`. -/
def tailBranch15877 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 98112967458) tailBranch15780 tailBranch15876

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50819982877)`. -/
def tailBranch15885 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50819982877) (Tr.node (17179869184, 37495755268) (Tr.node (17179869184,
    32902527804) (Tr.node (17179869184, 30934962616) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338089950) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130673266) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30593858719) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 33846078427) (Tr.node (17179869184, 31076709962) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30555458918) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 31797630679) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30769293482) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15886 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15885 tailBranch15117

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 52990200922)`. -/
def tailBranch15887 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 52990200922) tailBranch15502 tailBranch15886

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15888 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15887 tailBranch15695

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 95165047638)`. -/
def tailBranch15889 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 95165047638) tailBranch15792 tailBranch15888

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50817983282)`. -/
def tailBranch15897 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50817983282) (Tr.node (17179869184, 37478414075) (Tr.node (17179869184,
    32888212262) (Tr.node (17179869184, 30933213076) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338048207) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130576390) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30593852870) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 33811618233) (Tr.node (17179869184, 31076638665) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30553276197) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 31782973620) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30763228957) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15898 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15897 tailBranch15129

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50669042356)`. -/
def tailBranch15899 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50669042356) tailBranch15514 tailBranch15898

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15900 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15899 tailBranch15707

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110572313052)`. -/
def tailBranch15901 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110572313052) tailBranch15804 tailBranch15900

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50754478517)`. -/
def tailBranch15909 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50754478517) (Tr.node (17179869184, 37435224331) (Tr.node (17179869184,
    32879009580) (Tr.node (17179869184, 30932058432) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338042982) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130570299) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30593789692) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 33777258359) (Tr.node (17179869184, 31076567450) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30551518082) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 31772050188) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30758141499) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15910 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15909 tailBranch15141

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50667487166)`. -/
def tailBranch15911 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50667487166) tailBranch15526 tailBranch15910

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110219816452)`. -/
def tailBranch15912 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110219816452) tailBranch15911 tailBranch15719

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15913 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15912 tailBranch15816

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50691691336)`. -/
def tailBranch15921 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50691691336) (Tr.node (17179869184, 37392234079) (Tr.node (17179869184,
    32869826376) (Tr.node (17179869184, 30930904961) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338037761) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130564217) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30593726566) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 33742998224) (Tr.node (17179869184, 31076496319) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30549761251) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 31761144947) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30753058615) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15922 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15921 tailBranch15153

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50665995471)`. -/
def tailBranch15923 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50665995471) tailBranch15538 tailBranch15922

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109908892417)`. -/
def tailBranch15924 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109908892417) tailBranch15923 tailBranch15731

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15925 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15924 tailBranch15828

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15926 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15877 tailBranch15925

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50690294537)`. -/
def tailBranch15933 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50690294537) (Tr.node (17179869184, 37312568161) (Tr.node (17179869184,
    32864600940) (Tr.node (17179869184, 30929162073) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337996173) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130558143) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30593720688) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 33721329082) (Tr.node (17179869184, 31076494916) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30548005703) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 31753405657) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30747012248) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15934 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15933 tailBranch15165

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50664562289)`. -/
def tailBranch15935 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50664562289) tailBranch15550 tailBranch15934

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109630761389)`. -/
def tailBranch15936 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109630761389) tailBranch15935 tailBranch15743

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15937 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15936 tailBranch15840

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(274877906944, 444918075802)`. -/
def tailBranch15938 : Tr (ℕ × ℕ) :=
  Tr.node (274877906944, 444918075802) tailBranch15889 tailBranch15937

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50688913173)`. -/
def tailBranch15945 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50688913173) (Tr.node (17179869184, 37185493764) (Tr.node (17179869184,
    32855465888) (Tr.node (17179869184, 30928010403) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337990946) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130342318) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30593714815) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 33687306763) (Tr.node (17179869184, 31076424139) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30546627289) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 31748282981) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30741937654) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15946 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15945 tailBranch15177

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 49133022635)`. -/
def tailBranch15947 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 49133022635) tailBranch15562 tailBranch15946

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923850639)`. -/
def tailBranch15948 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923850639) tailBranch15947 tailBranch15755

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15949 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15948 tailBranch15852

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(137438953472, 152299416690)`. -/
def tailBranch15950 : Tr (ℕ × ℕ) :=
  Tr.node (137438953472, 152299416690) tailBranch15901 tailBranch15949

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(549755813888, 1483286220167)`. -/
def tailBranch15951 : Tr (ℕ × ℕ) :=
  Tr.node (549755813888, 1483286220167) tailBranch15950 tailBranch15926

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50631215612)`. -/
def tailBranch15957 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50631215612) (Tr.node (17179869184, 37000576351) (Tr.node (17179869184,
    32846350048) (Tr.node (17179869184, 30927327082) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337987445) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130336178) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30593705318) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 33665730679) (Tr.node (17179869184, 31076422765) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30544874592) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 31743168793) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30737748243) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15958 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15957 tailBranch15189

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 47657187841)`. -/
def tailBranch15959 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 47657187841) tailBranch15574 tailBranch15958

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923376067)`. -/
def tailBranch15960 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923376067) tailBranch15959 tailBranch15767

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 188312024189)`. -/
def tailBranch15961 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 188312024189) tailBranch15960 tailBranch15864

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15962 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15961 tailBranch15913

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15963 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15938 tailBranch15962

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch15964 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch15951 tailBranch15963

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52391990500)`. -/
def tailBranch20433 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52391990500) (Tr.node (17179869184, 37503472554) (Tr.node (17179869184,
    32964334182) (Tr.node (17179869184, 30940282677) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338941774) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130977659) (Tr.node (17179869184, 30181141049) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593949493) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33948471104) (Tr.node (17179869184, 31079244316) (Tr.node (17179869184, 30145614945) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30562423409) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31884169911) (Tr.node (17179869184, 30318012972) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30799772950) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51936153529)`. -/
def tailBranch20445 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51936153529) (Tr.node (17179869184, 37502930838) (Tr.node (17179869184,
    32949840297) (Tr.node (17179869184, 30939120941) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338578984) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130971174) (Tr.node (17179869184, 30180405040) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593943620) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33936425413) (Tr.node (17179869184, 31078915306) (Tr.node (17179869184, 30145595935) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30561037183) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31865072966) (Tr.node (17179869184, 30316493296) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30794662946) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51815659838)`. -/
def tailBranch20457 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51815659838) (Tr.node (17179869184, 37499798650) (Tr.node (17179869184,
    32940568365) (Tr.node (17179869184, 30938435519) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338358564) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130964698) (Tr.node (17179869184, 30179669453) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593933748) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33924415307) (Tr.node (17179869184, 31078586684) (Tr.node (17179869184, 30145594015) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30559986162) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31846008144) (Tr.node (17179869184, 30315249707) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30788577417) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51375901540)`. -/
def tailBranch20469 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51375901540) (Tr.node (17179869184, 37499279262) (Tr.node (17179869184,
    32926148803) (Tr.node (17179869184, 30937276704) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338245105) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130867420) (Tr.node (17179869184, 30178744224) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593927906) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33902495230) (Tr.node (17179869184, 31077812014) (Tr.node (17179869184, 30145592097) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30558602232) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31831283967) (Tr.node (17179869184, 30313732086) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30782497383) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50941347603)`. -/
def tailBranch20481 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50941347603) (Tr.node (17179869184, 37498762318) (Tr.node (17179869184,
    32911760019) (Tr.node (17179869184, 30936119070) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338131722) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130770276) (Tr.node (17179869184, 30177819525) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593922069) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33880639530) (Tr.node (17179869184, 31077038254) (Tr.node (17179869184, 30145590180) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30557219315) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31816584474) (Tr.node (17179869184, 30312215402) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30776422834) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50819982877)`. -/
def tailBranch20493 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50819982877) (Tr.node (17179869184, 37495755268) (Tr.node (17179869184,
    32902527804) (Tr.node (17179869184, 30934962616) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338089950) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130673266) (Tr.node (17179869184, 30176683962) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593858719) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33846078427) (Tr.node (17179869184, 31076709962) (Tr.node (17179869184, 30145571251) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30555458918) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31797630679) (Tr.node (17179869184, 30310398190) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30769293482) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50817983282)`. -/
def tailBranch20505 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50817983282) (Tr.node (17179869184, 37478414075) (Tr.node (17179869184,
    32888212262) (Tr.node (17179869184, 30933213076) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338048207) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130576390) (Tr.node (17179869184, 30175549048) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593852870) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33811618233) (Tr.node (17179869184, 31076638665) (Tr.node (17179869184, 30145517762) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30553276197) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31782973620) (Tr.node (17179869184, 30308883198) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30763228957) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50754478517)`. -/
def tailBranch20517 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50754478517) (Tr.node (17179869184, 37435224331) (Tr.node (17179869184,
    32879009580) (Tr.node (17179869184, 30932058432) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338042982) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130570299) (Tr.node (17179869184, 30174625704) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593789692) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33777258359) (Tr.node (17179869184, 31076567450) (Tr.node (17179869184, 30145412220) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30551518082) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31772050188) (Tr.node (17179869184, 30307642637) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30758141499) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50691691336)`. -/
def tailBranch20529 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50691691336) (Tr.node (17179869184, 37392234079) (Tr.node (17179869184,
    32869826376) (Tr.node (17179869184, 30930904961) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338037761) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130564217) (Tr.node (17179869184, 30173702887) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593726566) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33742998224) (Tr.node (17179869184, 31076496319) (Tr.node (17179869184, 30145306734) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30549761251) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31761144947) (Tr.node (17179869184, 30306402839) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30753058615) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50690294537)`. -/
def tailBranch20541 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50690294537) (Tr.node (17179869184, 37312568161) (Tr.node (17179869184,
    32864600940) (Tr.node (17179869184, 30929162073) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337996173) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130558143) (Tr.node (17179869184, 30172570167) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593720688) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33721329082) (Tr.node (17179869184, 31076494916) (Tr.node (17179869184, 30145201303) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30548005703) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31753405657) (Tr.node (17179869184, 30305163805) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30747012248) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50688913173)`. -/
def tailBranch20553 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50688913173) (Tr.node (17179869184, 37185493764) (Tr.node (17179869184,
    32855465888) (Tr.node (17179869184, 30928010403) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337990946) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130342318) (Tr.node (17179869184, 30171648288) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593714815) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33687306763) (Tr.node (17179869184, 31076424139) (Tr.node (17179869184, 30145147859) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30546627289) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31748282981) (Tr.node (17179869184, 30303653067) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30741937654) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50631215612)`. -/
def tailBranch20565 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50631215612) (Tr.node (17179869184, 37000576351) (Tr.node (17179869184,
    32846350048) (Tr.node (17179869184, 30927327082) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337987445) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130336178) (Tr.node (17179869184, 30170726934) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593705318) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33665730679) (Tr.node (17179869184, 31076422765) (Tr.node (17179869184, 30145128881) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30544874592) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31743168793) (Tr.node (17179869184, 30301844097) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30737748243) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50574141820)`. -/
def tailBranch20577 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50574141820) (Tr.node (17179869184, 36816497568) (Tr.node (17179869184,
    32837253338) (Tr.node (17179869184, 30926644452) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337983948) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130330046) (Tr.node (17179869184, 30169806104) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593695829) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33644216506) (Tr.node (17179869184, 31076421392) (Tr.node (17179869184, 30145109913) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30543123171) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31738063066) (Tr.node (17179869184, 30300036239) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30733562585) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50318197363)`. -/
def tailBranch20589 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50318197363) (Tr.node (17179869184, 36565069206) (Tr.node (17179869184,
    32828175679) (Tr.node (17179869184, 30925497339) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337978756) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130116079) (Tr.node (17179869184, 30169073802) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593690012) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33632228599) (Tr.node (17179869184, 31076306525) (Tr.node (17179869184, 30145056600) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30541747255) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31732965770) (Tr.node (17179869184, 30298229489) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30728503263) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 49729520818)`. -/
def tailBranch20601 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 49729520818) (Tr.node (17179869184, 36382363349) (Tr.node (17179869184,
    32822976804) (Tr.node (17179869184, 30924351384) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337937520) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130109882) (Tr.node (17179869184, 30168154133) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593627679) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33620274894) (Tr.node (17179869184, 31076305129) (Tr.node (17179869184, 30144951642) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30540701143) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31729921989) (Tr.node (17179869184, 30296098890) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30722489317) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 48682784597)`. -/
def tailBranch20613 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 48682784597) (Tr.node (17179869184, 36256965421) (Tr.node (17179869184,
    32813946156) (Tr.node (17179869184, 30923670003) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337896311) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130103693) (Tr.node (17179869184, 30167026027) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593621851) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33608355197) (Tr.node (17179869184, 31076190764) (Tr.node (17179869184, 30144777795) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30539655792) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31728401067) (Tr.node (17179869184, 30294294165) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30717438214) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47646895579)`. -/
def tailBranch20625 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47646895579) (Tr.node (17179869184, 36132126061) (Tr.node (17179869184,
    32804934303) (Tr.node (17179869184, 30922989309) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337855129) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130097512) (Tr.node (17179869184, 30165898562) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593616027) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33596469314) (Tr.node (17179869184, 31076076530) (Tr.node (17179869184, 30144604040) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30538611201) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31726882645) (Tr.node (17179869184, 30292490545) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30712391619) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47068293000)`. -/
def tailBranch20637 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47068293000) (Tr.node (17179869184, 36007840313) (Tr.node (17179869184,
    32799754090) (Tr.node (17179869184, 30921847866) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337849914) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130005929) (Tr.node (17179869184, 30164980234) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593553982) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33591210641) (Tr.node (17179869184, 31076075088) (Tr.node (17179869184, 30144344304) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30537567368) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31726358774) (Tr.node (17179869184, 30290985061) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30708220907) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 46495564660)`. -/
def tailBranch20649 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 46495564660) (Tr.node (17179869184, 35829168689) (Tr.node (17179869184,
    32797342132) (Tr.node (17179869184, 30921168136) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337846512) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31129914470) (Tr.node (17179869184, 30164249407) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593491986) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33589898982) (Tr.node (17179869184, 31076006797) (Tr.node (17179869184, 30144084705) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30536806652) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31726311684) (Tr.node (17179869184, 30289183838) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30704841319) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45928592482)`. -/
def tailBranch20661 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45928592482) (Tr.node (17179869184, 35705756599) (Tr.node (17179869184,
    32792190115) (Tr.node (17179869184, 30920029508) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337841316) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31129908475) (Tr.node (17179869184, 30163684518) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593430040) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33584684609) (Tr.node (17179869184, 31075938584) (Tr.node (17179869184, 30143911144) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30535764553) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31725790721) (Tr.node (17179869184, 30287060783) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30700678768) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45367261911)`. -/
def tailBranch20673 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45367261911) (Tr.node (17179869184, 35582884607) (Tr.node (17179869184,
    32787048732) (Tr.node (17179869184, 30918892023) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337836124) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31129902488) (Tr.node (17179869184, 30163119949) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593368144) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33579484863) (Tr.node (17179869184, 31075870450) (Tr.node (17179869184, 30143737674) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30534723209) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31725270609) (Tr.node (17179869184, 30284939026) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30696519919) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45108774239)`. -/
def tailBranch20685 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45108774239) (Tr.node (17179869184, 35504360313) (Tr.node (17179869184,
    32784642515) (Tr.node (17179869184, 30918213536) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337795254) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31129695072) (Tr.node (17179869184, 30162699669) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593362259) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33578169645) (Tr.node (17179869184, 31075558401) (Tr.node (17179869184, 30143632850) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30533963769) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31725223034) (Tr.node (17179869184, 30282469874) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30692364764) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45034626924)`. -/
def tailBranch20697 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45034626924) (Tr.node (17179869184, 35460041032) (Tr.node (17179869184,
    32782241245) (Tr.node (17179869184, 30917078845) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337790056) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31129002071) (Tr.node (17179869184, 30162402297) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593353216) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33573013236) (Tr.node (17179869184, 31074826490) (Tr.node (17179869184, 30143579427) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30532924150) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31724705792) (Tr.node (17179869184, 30280002230) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30688995197) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45032967219)`. -/
def tailBranch20709 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45032967219) (Tr.node (17179869184, 35440040791) (Tr.node (17179869184,
    32777144720) (Tr.node (17179869184, 30915945290) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337786715) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31127541622) (Tr.node (17179869184, 30161982568) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593282128) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33571698165) (Tr.node (17179869184, 31073499982) (Tr.node (17179869184, 30143560218) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30531560952) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31724658016) (Tr.node (17179869184, 30277883946) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30685628619) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45031323397)`. -/
def tailBranch20721 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45031323397) (Tr.node (17179869184, 35420126572) (Tr.node (17179869184,
    32772058629) (Tr.node (17179869184, 30914812869) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337783376) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31126083136) (Tr.node (17179869184, 30161563077) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593211097) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33570386742) (Tr.node (17179869184, 31072174994) (Tr.node (17179869184, 30143541018) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30530198738) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31724610319) (Tr.node (17179869184, 30275766953) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30682265024) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44997704789)`. -/
def tailBranch20733 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44997704789) (Tr.node (17179869184, 35414789905) (Tr.node (17179869184,
    32769663118) (Tr.node (17179869184, 30914135901) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337778214) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31125391244) (Tr.node (17179869184, 30161266082) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593019629) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33569078946) (Tr.node (17179869184, 31070851523) (Tr.node (17179869184, 30143538884) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30528470277) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31724532263) (Tr.node (17179869184, 30273971907) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30678126765) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44996256144)`. -/
def tailBranch20745 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44996256144) (Tr.node (17179869184, 35409475997) (Tr.node (17179869184,
    32767272492) (Tr.node (17179869184, 30913797305) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337737686) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31125182461) (Tr.node (17179869184, 30161070384) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30592948638) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33564021128) (Tr.node (17179869184, 31070121223) (Tr.node (17179869184, 30143519718) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30526743062) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31723930770) (Tr.node (17179869184, 30272471924) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30673135217) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44964004112)`. -/
def tailBranch20757 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44964004112) (Tr.node (17179869184, 35389976171) (Tr.node (17179869184,
    32762230327) (Tr.node (17179869184, 30913122080) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337732518) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31124973956) (Tr.node (17179869184, 30160773788) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30592939502) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33558977224) (Tr.node (17179869184, 31069391757) (Tr.node (17179869184, 30143500563) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30524607275) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31722317537) (Tr.node (17179869184, 30271240218) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30667212179) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44932049338)`. -/
def tailBranch20769 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44932049338) (Tr.node (17179869184, 35370558798) (Tr.node (17179869184,
    32757198399) (Tr.node (17179869184, 30912447528) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337727353) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31124765731) (Tr.node (17179869184, 30160477359) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30592930373) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33553947157) (Tr.node (17179869184, 31068663123) (Tr.node (17179869184, 30143481417) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30522473026) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31720706904) (Tr.node (17179869184, 30270009261) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30661294371) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44780367088)`. -/
def tailBranch20781 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44780367088) (Tr.node (17179869184, 35328489401) (Tr.node (17179869184,
    32754813550) (Tr.node (17179869184, 30912109387) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337686974) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31124758684) (Tr.node (17179869184, 30160181097) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30592859695) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33542837956) (Tr.node (17179869184, 31068350151) (Tr.node (17179869184, 30143428348) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30519888217) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31719098863) (Tr.node (17179869184, 30268512353) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30656314456) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44424736831)`. -/
def tailBranch20793 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44424736831) (Tr.node (17179869184, 35309157917) (Tr.node (17179869184,
    32749808279) (Tr.node (17179869184, 30911436565) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337578168) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31124751646) (Tr.node (17179869184, 30159985687) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30592669693) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33537821986) (Tr.node (17179869184, 31067623746) (Tr.node (17179869184, 30143324489) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30517756728) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31718497546) (Tr.node (17179869184, 30267282737) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30651338930) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44274327414)`. -/
def tailBranch20805 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44274327414) (Tr.node (17179869184, 35303752979) (Tr.node (17179869184,
    32744813111) (Tr.node (17179869184, 30910316054) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337469435) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31124545152) (Tr.node (17179869184, 30159790387) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30592302869) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33536494485) (Tr.node (17179869184, 31066313905) (Tr.node (17179869184, 30143271454) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30515175975) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31718416670) (Tr.node (17179869184, 30266053867) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30647217520) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44125254987)`. -/
def tailBranch20817 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44125254987) (Tr.node (17179869184, 35298370515) (Tr.node (17179869184,
    32739828003) (Tr.node (17179869184, 30909196653) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337360772) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31124338933) (Tr.node (17179869184, 30159595197) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30591936334) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33535170587) (Tr.node (17179869184, 31065005551) (Tr.node (17179869184, 30143218446) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30512597074) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31718335924) (Tr.node (17179869184, 30264825743) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30643099737) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43783261201)`. -/
def tailBranch20829 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43783261201) (Tr.node (17179869184, 35298293179) (Tr.node (17179869184,
    32737449453) (Tr.node (17179869184, 30908525056) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337252182) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31124331758) (Tr.node (17179869184, 30159299789) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30591746549) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33533850271) (Tr.node (17179869184, 31064280489) (Tr.node (17179869184, 30143114813) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30509527437) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31718255307) (Tr.node (17179869184, 30263837800) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30639753085) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43174824277)`. -/
def tailBranch20841 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43174824277) (Tr.node (17179869184, 35298216161) (Tr.node (17179869184,
    32732490496) (Tr.node (17179869184, 30908186943) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337042517) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31124126528) (Tr.node (17179869184, 30158883621) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30591675722) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33533844459) (Tr.node (17179869184, 31063556248) (Tr.node (17179869184, 30143061838) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30506951898) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31718214012) (Tr.node (17179869184, 30262850455) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30637096546) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42836764224)`. -/
def tailBranch20853 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42836764224) (Tr.node (17179869184, 35298139460) (Tr.node (17179869184,
    32724029700) (Tr.node (17179869184, 30907517058) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30336934013) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31124119289) (Tr.node (17179869184, 30158588483) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30591486353) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33532537852) (Tr.node (17179869184, 31063242811) (Tr.node (17179869184, 30142958345) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30504378204) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31718134091) (Tr.node (17179869184, 30262076688) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30635049519) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42501606009)`. -/
def tailBranch20865 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42501606009) (Tr.node (17179869184, 35298063073) (Tr.node (17179869184,
    32715585808) (Tr.node (17179869184, 30906847835) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30336825581) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31124112060) (Tr.node (17179869184, 30158293511) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30591297133) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33531234753) (Tr.node (17179869184, 31062929728) (Tr.node (17179869184, 30142854906) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30501806354) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31718054298) (Tr.node (17179869184, 30261303390) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30633004288) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42169300240)`. -/
def tailBranch20877 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42169300240) (Tr.node (17179869184, 35297986997) (Tr.node (17179869184,
    32710644406) (Tr.node (17179869184, 30906510179) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30336717219) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31123908520) (Tr.node (17179869184, 30158098617) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30591108062) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33531228088) (Tr.node (17179869184, 31062857087) (Tr.node (17179869184, 30142801971) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30498746603) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31718013822) (Tr.node (17179869184, 30260318109) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30631487499) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42020150900)`. -/
def tailBranch20889 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42020150900) (Tr.node (17179869184, 35295096646) (Tr.node (17179869184,
    32708264387) (Tr.node (17179869184, 30906172856) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30336676774) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31123901227) (Tr.node (17179869184, 30157903832) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30591037246) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33530282143) (Tr.node (17179869184, 31062545076) (Tr.node (17179869184, 30142698671) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30496178095) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31717973411) (Tr.node (17179869184, 30259545625) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30630419601) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41980504147)`. -/
def tailBranch20901 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41980504147) (Tr.node (17179869184, 35295025506) (Tr.node (17179869184,
    32703348586) (Tr.node (17179869184, 30906054084) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30336568609) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31123698656) (Tr.node (17179869184, 30157609479) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30590848587) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33529338717) (Tr.node (17179869184, 31062472424) (Tr.node (17179869184, 30142595424) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30494057263) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31717894856) (Tr.node (17179869184, 30258959871) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30629352638) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41941186417)`. -/
def tailBranch20913 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41941186417) (Tr.node (17179869184, 35294954652) (Tr.node (17179869184,
    32698442530) (Tr.node (17179869184, 30905935429) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30336460515) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31123496351) (Tr.node (17179869184, 30157315292) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30590660077) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33528397797) (Tr.node (17179869184, 31062399853) (Tr.node (17179869184, 30142492232) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30491937945) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31717816426) (Tr.node (17179869184, 30258374470) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30628286606) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41902192292)`. -/
def tailBranch20925 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41902192292) (Tr.node (17179869184, 35290090666) (Tr.node (17179869184,
    32696068409) (Tr.node (17179869184, 30905816890) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30336252346) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31122835720) (Tr.node (17179869184, 30157120734) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30590297733) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33528392490) (Tr.node (17179869184, 31062089617) (Tr.node (17179869184, 30142322222) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30489375601) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31717776812) (Tr.node (17179869184, 30257603624) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30627589108) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41901868767)`. -/
def tailBranch20937 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41901868767) (Tr.node (17179869184, 35285246096) (Tr.node (17179869184,
    32691187588) (Tr.node (17179869184, 30905481696) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30336044312) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31121455452) (Tr.node (17179869184, 30156826937) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30589935674) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33528387197) (Tr.node (17179869184, 31062017036) (Tr.node (17179869184, 30142219107) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30486328936) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31717319015) (Tr.node (17179869184, 30257018825) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30626525290) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41876718170)`. -/
def tailBranch20949 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41876718170) (Tr.node (17179869184, 35285167704) (Tr.node (17179869184,
    32686316385) (Tr.node (17179869184, 30905363231) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30335936321) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31120795780) (Tr.node (17179869184, 30156413668) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30589573898) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33527464277) (Tr.node (17179869184, 31061944535) (Tr.node (17179869184, 30142166206) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30482756833) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31715990344) (Tr.node (17179869184, 30256249027) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30625828721) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41851769587)`. -/
def tailBranch20961 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41851769587) (Tr.node (17179869184, 35285089622) (Tr.node (17179869184,
    32681454761) (Tr.node (17179869184, 30905244883) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30335828400) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31120136971) (Tr.node (17179869184, 30156000630) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30589212406) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33526543783) (Tr.node (17179869184, 31061872116) (Tr.node (17179869184, 30142113333) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30479187272) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31714663761) (Tr.node (17179869184, 30255479693) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30625132759) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41827019801)`. -/
def tailBranch20973 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41827019801) (Tr.node (17179869184, 35280368197) (Tr.node (17179869184,
    32673236257) (Tr.node (17179869184, 30905232772) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30335787871) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31119479023) (Tr.node (17179869184, 30155448115) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30589024178) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33526539287) (Tr.node (17179869184, 31061564339) (Tr.node (17179869184, 30142060487) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30475052154) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31713339258) (Tr.node (17179869184, 30254895742) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30624725672) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802465666)`. -/
def tailBranch20985 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802465666) (Tr.node (17179869184, 35263953968) (Tr.node (17179869184,
    32668387953) (Tr.node (17179869184, 30905217529) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30335782352) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31119275751) (Tr.node (17179869184, 30154736060) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30588836097) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    33525355174) (Tr.node (17179869184, 31061491910) (Tr.node (17179869184, 30141957679) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30471487280) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31712881308) (Tr.node (17179869184, 30254127453) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30624318938) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch20997 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41802317817) (Tr.node (17179869184, 33525350338) (Tr.node
    (17179869184, 31061185174) (Tr.node (17179869184, 30141904866) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30468449644) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31712424074) (Tr.node (17179869184, 30253149844) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30623625355) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 35259237548) (Tr.node (17179869184, 31119267377) (Tr.node (17179869184,
    30154024402) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30588764942) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32666017655) (Tr.node (17179869184, 30335741910)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30905090426) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21009 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41802171118) (Tr.node (17179869184, 33525345514) (Tr.node
    (17179869184, 31060878780) (Tr.node (17179869184, 30141852081) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30465414163) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31711967553) (Tr.node (17179869184, 30252172824) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30622932374) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 35254539516) (Tr.node (17179869184, 31119259013) (Tr.node (17179869184,
    30153313142) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30588693842) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32663651982) (Tr.node (17179869184, 30335701493)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30904963446) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21021 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41778980782) (Tr.node (17179869184, 33524462047) (Tr.node
    (17179869184, 31060806251) (Tr.node (17179869184, 30141832736) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30462862419) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31711925444) (Tr.node (17179869184, 30251196389) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30621877805) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 35254441362) (Tr.node (17179869184, 31119057372) (Tr.node (17179869184,
    30152761609) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30588683808) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32661290916) (Tr.node (17179869184, 30335594194)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30904836590) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21033 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41778865018) (Tr.node (17179869184, 33524457603) (Tr.node
    (17179869184, 31060500888) (Tr.node (17179869184, 30141813401) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30459831599) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31711855860) (Tr.node (17179869184, 30250220541) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30621185744) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 35252110978) (Tr.node (17179869184, 31119048945) (Tr.node (17179869184,
    30152349376) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30588612888) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32660515291) (Tr.node (17179869184, 30335388143)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30904709858) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21045 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41749513580) (Tr.node (17179869184, 33524453171) (Tr.node
    (17179869184, 31059803242) (Tr.node (17179869184, 30141811044) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30456281281) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31711321027) (Tr.node (17179869184, 30249011350) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30620779695) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 35252017954) (Tr.node (17179869184, 31118978974) (Tr.node (17179869184,
    30152056080) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30588602844) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32660463599) (Tr.node (17179869184, 30335182226)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30904694465) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21057 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41720383665) (Tr.node (17179869184, 33524448750) (Tr.node
    (17179869184, 31059106370) (Tr.node (17179869184, 30141808687) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30452733477) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31710787025) (Tr.node (17179869184, 30247802883) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30620373998) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 35251925288) (Tr.node (17179869184, 31118909093) (Tr.node (17179869184,
    30151762947) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30588592807) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32660412007) (Tr.node (17179869184, 30334976442)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30904679087) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21069 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41720213760) (Tr.node (17179869184, 33523588741) (Tr.node
    (17179869184, 31057860139) (Tr.node (17179869184, 30141806333) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30449188182) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31709357193) (Tr.node (17179869184, 30246336724) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30620177882) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 35251832976) (Tr.node (17179869184, 31118900866) (Tr.node (17179869184,
    30151568355) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30588522190) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32660234107) (Tr.node (17179869184, 30334640521)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30904663725) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21081 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41699975431) (Tr.node (17179869184, 33523584673) (Tr.node
    (17179869184, 31057164290) (Tr.node (17179869184, 30141803979) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30446164872) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31706603859) (Tr.node (17179869184, 30244588341) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30619773097) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 35247420600) (Tr.node (17179869184, 31118892650) (Tr.node (17179869184,
    30151275608) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30588336395) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32660183280) (Tr.node (17179869184, 30334434930)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30904537963) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21093 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41679886464) (Tr.node (17179869184, 33522482480) (Tr.node
    (17179869184, 31056858892) (Tr.node (17179869184, 30141802242) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30442624968) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31702103325) (Tr.node (17179869184, 30243123774) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30619577172) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 35247324813) (Tr.node (17179869184, 31118884445) (Tr.node (17179869184,
    30151081183) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30588150745) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32660007112) (Tr.node (17179869184, 30334327727)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30904195896) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21105 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41659944670) (Tr.node (17179869184, 33521383094) (Tr.node
    (17179869184, 31056553832) (Tr.node (17179869184, 30141800506) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30439087563) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31697609731) (Tr.node (17179869184, 30241660084) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30619381415) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 35247229388) (Tr.node (17179869184, 31118876251) (Tr.node (17179869184,
    30150886866) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30587965238) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32659831283) (Tr.node (17179869184, 30334220593)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30903854160) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21117 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41659854772) (Tr.node (17179869184, 33517279116) (Tr.node
    (17179869184, 31055861322) (Tr.node (17179869184, 30141783162) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30434994455) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31694864391) (Tr.node (17179869184, 30240454494) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30619185827) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 35242922819) (Tr.node (17179869184, 31118680348) (Tr.node (17179869184,
    30150594727) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30587894636) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32659781853) (Tr.node (17179869184, 30334179952)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30903191503) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21129 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41634890113) (Tr.node (17179869184, 33508290021) (Tr.node
    (17179869184, 31055556593) (Tr.node (17179869184, 30141781424) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30430305992) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31692123272) (Tr.node (17179869184, 30239249625) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30618783069) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 35242823985) (Tr.node (17179869184, 31118672092) (Tr.node (17179869184,
    30150185034) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30587709527) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32659732517) (Tr.node (17179869184, 30334073010)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30902103550) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21141 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41542236021) (Tr.node (17179869184, 33492563925) (Tr.node
    (17179869184, 31055482342) (Tr.node (17179869184, 30141779099) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30426218245) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31687656353) (Tr.node (17179869184, 30238045474) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30618099667) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 35238576729) (Tr.node (17179869184, 31118604500) (Tr.node (17179869184,
    30149893160) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30587638966) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32658993817) (Tr.node (17179869184, 30334032388)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30901016647) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21153 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41450241394) (Tr.node (17179869184, 33476877491) (Tr.node
    (17179869184, 31055408174) (Tr.node (17179869184, 30141776775) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30422133375) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31683196280) (Tr.node (17179869184, 30236842042) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30617416852) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 35234345292) (Tr.node (17179869184, 31118536994) (Tr.node (17179869184,
    30149601447) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30587568460) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32658256525) (Tr.node (17179869184, 30333991793)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30899930794) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21165 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41425154676) (Tr.node (17179869184, 33467927060) (Tr.node
    (17179869184, 31055334086) (Tr.node (17179869184, 30141757743) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30418051379) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31676605189) (Tr.node (17179869184, 30235383356) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30617014712) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 35234239300) (Tr.node (17179869184, 31118165998) (Tr.node (17179869184,
    30149309896) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30587383999) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32657520636) (Tr.node (17179869184, 30333985973)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30899269614) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21177 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41424914378) (Tr.node (17179869184, 33452338459) (Tr.node
    (17179869184, 31055031708) (Tr.node (17179869184, 30141755418) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30413972253) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31667476680) (Tr.node (17179869184, 30234181213) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30616333340) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 35234133699) (Tr.node (17179869184, 31118098433) (Tr.node (17179869184,
    30149115932) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30587032118) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32657470058) (Tr.node (17179869184, 30333980156)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30898186309) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21189 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41409190848) (Tr.node (17179869184, 33443418484) (Tr.node
    (17179869184, 31054957617) (Tr.node (17179869184, 30141753093) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30410449608) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31660902133) (Tr.node (17179869184, 30233210559) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30615931680) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 35232217635) (Tr.node (17179869184, 31118030954) (Tr.node (17179869184,
    30148999664) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30586847832) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32657305508) (Tr.node (17179869184, 30333977790)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30896578306) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21201 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41393576131) (Tr.node (17179869184, 33434520781) (Tr.node
    (17179869184, 31054883608) (Tr.node (17179869184, 30141750769) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30406929435) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31654337600) (Tr.node (17179869184, 30232240483) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30615530365) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 35230308601) (Tr.node (17179869184, 31117963561) (Tr.node (17179869184,
    30148883460) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30586663690) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32657141270) (Tr.node (17179869184, 30333975426)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30894971849) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21202 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch20433 tailBranch21201

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21213 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41324686109) (Tr.node (17179869184, 33430401233) (Tr.node
    (17179869184, 31054582889) (Tr.node (17179869184, 30141749064) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30403411732) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31647783051) (Tr.node (17179869184, 30231270984) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30615334664) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 35220889824) (Tr.node (17179869184, 31117596070) (Tr.node (17179869184,
    30148767320) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30586593120) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32656977342) (Tr.node (17179869184, 30333945411)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30893890756) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21214 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch20445 tailBranch21213

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21225 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41166203321) (Tr.node (17179869184, 33429232313) (Tr.node
    (17179869184, 31053903738) (Tr.node (17179869184, 30141731983) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30400407609) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31638722455) (Tr.node (17179869184, 30230302062) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30615139130) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 35218977712) (Tr.node (17179869184, 31117528619) (Tr.node (17179869184,
    30148573930) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30586582628) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32656928727) (Tr.node (17179869184, 30333943042)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30893230619) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21226 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch20457 tailBranch21225

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21237 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 41008795001) (Tr.node (17179869184, 33425142671) (Tr.node
    (17179869184, 31053603345) (Tr.node (17179869184, 30141683581) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30397875926) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31626760449) (Tr.node (17179869184, 30229333715) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30614739254) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 35217072541) (Tr.node (17179869184, 31117521239) (Tr.node (17179869184,
    30148283817) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30586512233) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32656880203) (Tr.node (17179869184, 30333937305)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30892887627) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21238 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch20469 tailBranch21237

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21249 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40852446677) (Tr.node (17179869184, 33421063140) (Tr.node
    (17179869184, 31053303281) (Tr.node (17179869184, 30141635204) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30395346015) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31614816553) (Tr.node (17179869184, 30228365942) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30614339719) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 35215174261) (Tr.node (17179869184, 31117513869) (Tr.node (17179869184,
    30147993864) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30586441893) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32656831770) (Tr.node (17179869184, 30333931571)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30892544963) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21250 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch20481 tailBranch21249

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21261 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40783983280) (Tr.node (17179869184, 33416993669) (Tr.node
    (17179869184, 31052627338) (Tr.node (17179869184, 30141539662) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30393246985) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31599589773) (Tr.node (17179869184, 30227603508) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30613664552) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 35206001234) (Tr.node (17179869184, 31117447127) (Tr.node (17179869184,
    30147704071) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30586431373) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32656671888) (Tr.node (17179869184, 30333925841)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30891887422) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21262 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch20493 tailBranch21261

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21273 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40715974792) (Tr.node (17179869184, 33415821275) (Tr.node
    (17179869184, 31051952131) (Tr.node (17179869184, 30141381134) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30390720925) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31587677259) (Tr.node (17179869184, 30226637012) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30613265493) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 35204100250) (Tr.node (17179869184, 31117439850) (Tr.node (17179869184,
    30147510963) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30586361207) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32656624145) (Tr.node (17179869184, 30333923502)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30891545161) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21274 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch20505 tailBranch21273

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21285 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40699045548) (Tr.node (17179869184, 33411780977) (Tr.node
    (17179869184, 31051652392) (Tr.node (17179869184, 30141143846) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30388196630) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31572501634) (Tr.node (17179869184, 30225875367) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30612866774) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 35202206068) (Tr.node (17179869184, 31117373501) (Tr.node (17179869184,
    30147317962) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30586350678) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32656465780) (Tr.node (17179869184, 30333893822)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30891415846) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21286 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch20517 tailBranch21285

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21297 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40682227316) (Tr.node (17179869184, 33407750569) (Tr.node
    (17179869184, 31051352979) (Tr.node (17179869184, 30140906680) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30385674096) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31557348848) (Tr.node (17179869184, 30225114173) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30612468394) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 35200318638) (Tr.node (17179869184, 31117307235) (Tr.node (17179869184,
    30147125066) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30586340158) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32656307711) (Tr.node (17179869184, 30333864161)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30891286653) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21298 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch20529 tailBranch21297

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21309 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40665518650) (Tr.node (17179869184, 33406576970) (Tr.node
    (17179869184, 31050680944) (Tr.node (17179869184, 30140575131) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30383580070) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31538561302) (Tr.node (17179869184, 30224533056) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30612273025) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 35191380678) (Tr.node (17179869184, 31116948674) (Tr.node (17179869184,
    30147009067) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30586329645) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32655287570) (Tr.node (17179869184, 30333861811)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30890945871) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21310 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch20541 tailBranch21309

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21321 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40665510789) (Tr.node (17179869184, 33406550215) (Tr.node
    (17179869184, 31049488970) (Tr.node (17179869184, 30140338164) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30381874177) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31519801944) (Tr.node (17179869184, 30223952283) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30611875523) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 35170275862) (Tr.node (17179869184, 31116066353) (Tr.node (17179869184,
    30146893132) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30586259890) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32652662568) (Tr.node (17179869184, 30333832216)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30890605414) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21322 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch20553 tailBranch21321

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21333 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40649224561) (Tr.node (17179869184, 33405387139) (Tr.node
    (17179869184, 31047630696) (Tr.node (17179869184, 30140179861) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30380516212) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31504706915) (Tr.node (17179869184, 30223526973) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30611478358) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 35131996631) (Tr.node (17179869184, 31115708181) (Tr.node (17179869184,
    30146834534) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30586249368) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32650042432) (Tr.node (17179869184, 30333829860)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30889954046) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21334 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch20565 tailBranch21333

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21345 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40633042400) (Tr.node (17179869184, 33404226882) (Tr.node
    (17179869184, 31045774432) (Tr.node (17179869184, 30140021639) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30379159191) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31489634466) (Tr.node (17179869184, 30223101914) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30611081529) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 35093851950) (Tr.node (17179869184, 31115350458) (Tr.node (17179869184,
    30146775969) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30586238854) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32647427143) (Tr.node (17179869184, 30333827507)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30889303298) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21346 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch20577 tailBranch21345

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21357 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40633023417) (Tr.node (17179869184, 33400289430) (Tr.node
    (17179869184, 31043920174) (Tr.node (17179869184, 30139926151) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30377457368) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31477809958) (Tr.node (17179869184, 30222522367) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30610413030) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 35033795181) (Tr.node (17179869184, 31115283506) (Tr.node (17179869184,
    30146755299) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30586235425) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32646407725) (Tr.node (17179869184, 30333821925)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30888653167) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21358 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch20589 tailBranch21357

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21369 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40617240155) (Tr.node (17179869184, 33396361476) (Tr.node
    (17179869184, 31041257871) (Tr.node (17179869184, 30139830712) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30375372311) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31462787564) (Tr.node (17179869184, 30221943162) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30609403053) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34947079704) (Tr.node (17179869184, 31114927186) (Tr.node (17179869184,
    30146753215) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30586187279) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32643805683) (Tr.node (17179869184, 30333816347)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30887594671) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21370 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch20601 tailBranch21369

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21381 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40557026794) (Tr.node (17179869184, 33388058916) (Tr.node
    (17179869184, 31038598438) (Tr.node (17179869184, 30139782166) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30373672598) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31450993776) (Tr.node (17179869184, 30221186012) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30608393929) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34887356024) (Tr.node (17179869184, 31114054355) (Tr.node (17179869184,
    30146732584) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30586042853) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32638902624) (Tr.node (17179869184, 30333814013)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30886945432) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 41702404677)`. -/
def tailBranch21382 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 41702404677) tailBranch20613 tailBranch21381

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21393 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40497188596) (Tr.node (17179869184, 33379776290) (Tr.node
    (17179869184, 31035941870) (Tr.node (17179869184, 30139733645) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30371974066) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31439217526) (Tr.node (17179869184, 30220429309) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30607385658) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34827839359) (Tr.node (17179869184, 31113182615) (Tr.node (17179869184,
    30146711963) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30585898538) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32634008570) (Tr.node (17179869184, 30333811680)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30886296807) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 38177924936)`. -/
def tailBranch21394 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 38177924936) tailBranch20625 tailBranch21393

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21405 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40366305594) (Tr.node (17179869184, 33365563958) (Tr.node
    (17179869184, 31034093219) (Tr.node (17179869184, 30139685149) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30369893907) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31424272116) (Tr.node (17179869184, 30219471356) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30605967904) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34768528279) (Tr.node (17179869184, 31112311962) (Tr.node (17179869184,
    30146691354) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30585850394) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32626114751) (Tr.node (17179869184, 30333806136)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30885956881) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37264160492)`. -/
def tailBranch21406 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37264160492) tailBranch20637 tailBranch21405

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21417 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40236228031) (Tr.node (17179869184, 33357308624) (Tr.node
    (17179869184, 31031443303) (Tr.node (17179869184, 30139589989) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30368197478) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31412526345) (Tr.node (17179869184, 30218288731) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30604961016) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34683304980) (Tr.node (17179869184, 31110703336) (Tr.node (17179869184,
    30146633137) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30585802288) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32614522438) (Tr.node (17179869184, 30333803814)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30885617277) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37256474546)`. -/
def tailBranch21418 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37256474546) tailBranch20649 tailBranch21417

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21429 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40176788700) (Tr.node (17179869184, 33353385190) (Tr.node
    (17179869184, 31028796232) (Tr.node (17179869184, 30139541523) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30366845237) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31400797962) (Tr.node (17179869184, 30216858093) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30603546024) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34624319530) (Tr.node (17179869184, 31108134659) (Tr.node (17179869184,
    30146574951) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30585798773) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32606651331) (Tr.node (17179869184, 30333774683)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30885486848) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36721125082)`. -/
def tailBranch21430 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36721125082) tailBranch20661 tailBranch21429

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21441 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40117710704) (Tr.node (17179869184, 33349471087) (Tr.node
    (17179869184, 31026152000) (Tr.node (17179869184, 30139493081) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30365493933) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31389086916) (Tr.node (17179869184, 30215428296) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30602132222) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34565535739) (Tr.node (17179869184, 31105569175) (Tr.node (17179869184,
    30146516797) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30585795261) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32598794574) (Tr.node (17179869184, 30333745571)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30885356543) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36200444588)`. -/
def tailBranch21442 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36200444588) tailBranch20673 tailBranch21441

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21453 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40101156232) (Tr.node (17179869184, 33348275632) (Tr.node
    (17179869184, 31022569011) (Tr.node (17179869184, 30139398123) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30364143563) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31374244597) (Tr.node (17179869184, 30213999339) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30601127245) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34481375321) (Tr.node (17179869184, 31103964435) (Tr.node (17179869184,
    30146496187) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30585785189) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32590952115) (Tr.node (17179869184, 30333716477)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30885018383) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36198758414)`. -/
def tailBranch21454 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36198758414) tailBranch20685 tailBranch21453

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21465 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40043117265) (Tr.node (17179869184, 33344388300) (Tr.node
    (17179869184, 31017907401) (Tr.node (17179869184, 30139349711) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30363097187) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31355911345) (Tr.node (17179869184, 30212299763) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30600460980) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34397500677) (Tr.node (17179869184, 31103094534) (Tr.node (17179869184,
    30146494063) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30585717726) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32583123902) (Tr.node (17179869184, 30333714139)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30884680542) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 35732226025)`. -/
def tailBranch21466 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 35732226025) tailBranch20697 tailBranch21465

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21477 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40026588004) (Tr.node (17179869184, 33340510147) (Tr.node
    (17179869184, 31014330992) (Tr.node (17179869184, 30139254877) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30362315753) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31341107820) (Tr.node (17179869184, 30210872332) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30600063667) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34339156900) (Tr.node (17179869184, 31101494812) (Tr.node (17179869184,
    30146473491) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30585707646) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32571665895) (Tr.node (17179869184, 30333711802)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30884038858) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 67708721175)`. -/
def tailBranch21478 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 67708721175) tailBranch20709 tailBranch21477

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21489 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 40010156840) (Tr.node (17179869184, 33336641130) (Tr.node
    (17179869184, 31010758401) (Tr.node (17179869184, 30139160091) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30361534858) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31326326049) (Tr.node (17179869184, 30209445738) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30599666687) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34281009897) (Tr.node (17179869184, 31099897069) (Tr.node (17179869184,
    30146452930) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30585697573) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32560228626) (Tr.node (17179869184, 30333709466)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30883397777) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 64045733940)`. -/
def tailBranch21490 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 64045733940) tailBranch20721 tailBranch21489

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21501 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39993822616) (Tr.node (17179869184, 33332781206) (Tr.node
    (17179869184, 31008123646) (Tr.node (17179869184, 30139003561) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30360754502) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31314679295) (Tr.node (17179869184, 30207749483) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30599002604) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34223058347) (Tr.node (17179869184, 31099028862) (Tr.node (17179869184,
    30146395063) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30585694145) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32544505313) (Tr.node (17179869184, 30333704065)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30882357859) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63090765716)`. -/
def tailBranch21502 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63090765716) tailBranch20733 tailBranch21501

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21513 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39993471332) (Tr.node (17179869184, 33331581828) (Tr.node
    (17179869184, 31006282673) (Tr.node (17179869184, 30138847110) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30359974684) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31299945668) (Tr.node (17179869184, 30206324410) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30598003698) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34185628575) (Tr.node (17179869184, 31098161726) (Tr.node (17179869184,
    30146281078) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30585684112) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32523834505) (Tr.node (17179869184, 30333701740)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30880824122) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63083626260)`. -/
def tailBranch21514 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63083626260) tailBranch20745 tailBranch21513

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21525 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39993122096) (Tr.node (17179869184, 33327747910) (Tr.node
    (17179869184, 31003654443) (Tr.node (17179869184, 30138613678) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30359420019) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31281773356) (Tr.node (17179869184, 30205146637) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30597340474) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34164160668) (Tr.node (17179869184, 31097801257) (Tr.node (17179869184,
    30146223248) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30585674086) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32508159466) (Tr.node (17179869184, 30333672914)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30879785734) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 62495028173)`. -/
def tailBranch21526 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 62495028173) tailBranch20757 tailBranch21525

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21537 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39992774885) (Tr.node (17179869184, 33323922939) (Tr.node
    (17179869184, 31001029008) (Tr.node (17179869184, 30138380364) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30358865737) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31263627592) (Tr.node (17179869184, 30203969553) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30596677804) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34142764203) (Tr.node (17179869184, 31097441232) (Tr.node (17179869184,
    30146165449) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30585664067) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32492512595) (Tr.node (17179869184, 30333644106)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30878748318) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61919658134)`. -/
def tailBranch21538 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61919658134) tailBranch20769 tailBranch21537

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21549 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39985154378) (Tr.node (17179869184, 33322723151) (Tr.node
    (17179869184, 30999192376) (Tr.node (17179869184, 30138224082) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30358497872) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31248948902) (Tr.node (17179869184, 30202547282) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30596015688) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34132789985) (Tr.node (17179869184, 31096578801) (Tr.node (17179869184,
    30146144869) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30585654057) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32481142545) (Tr.node (17179869184, 30333559414)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30877219895) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356934621)`. -/
def tailBranch21550 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356934621) tailBranch20781 tailBranch21549

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21561 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39948286605) (Tr.node (17179869184, 33322666058) (Tr.node
    (17179869184, 30998002771) (Tr.node (17179869184, 30137991048) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30357944493) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31234291593) (Tr.node (17179869184, 30201125843) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30595619531) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34129898425) (Tr.node (17179869184, 31096219176) (Tr.node (17179869184,
    30146142696) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30585587496) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32469792853) (Tr.node (17179869184, 30333389540)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30875106814) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356199286)`. -/
def tailBranch21562 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356199286) tailBranch20793 tailBranch21561

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21573 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39911628905) (Tr.node (17179869184, 33322289677) (Tr.node
    (17179869184, 30996170789) (Tr.node (17179869184, 30137666084) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30357577019) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31222716910) (Tr.node (17179869184, 30199950549) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30595421131) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34129834759) (Tr.node (17179869184, 31095359607) (Tr.node (17179869184,
    30146140183) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30585577477) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32454246221) (Tr.node (17179869184, 30333105298)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30872995704) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60840684598)`. -/
def tailBranch21574 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60840684598) tailBranch20805 tailBranch21573

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21585 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39875178899) (Tr.node (17179869184, 33321914165) (Tr.node
    (17179869184, 30994340747) (Tr.node (17179869184, 30137341284) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30357209797) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31211159038) (Tr.node (17179869184, 30198775942) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30595222896) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34129771302) (Tr.node (17179869184, 31094501092) (Tr.node (17179869184,
    30146137671) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30585567465) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32438727327) (Tr.node (17179869184, 30332821236)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30870886563) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60335799840)`. -/
def tailBranch21586 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60335799840) tailBranch20817 tailBranch21585

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60507100976)`. -/
def tailBranch21587 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60507100976) tailBranch21586 tailBranch21202

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21597 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39867422529) (Tr.node (17179869184, 33319787380) (Tr.node
    (17179869184, 30992512641) (Tr.node (17179869184, 30136909534) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30356657837) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31202305316) (Tr.node (17179869184, 30197823596) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30594828113) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34128379716) (Tr.node (17179869184, 31092932085) (Tr.node (17179869184,
    30146116158) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30585501177) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32427424472) (Tr.node (17179869184, 30332651557)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30869362333) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59841115476)`. -/
def tailBranch21598 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59841115476) tailBranch20829 tailBranch21597

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60500995781)`. -/
def tailBranch21599 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60500995781) tailBranch21598 tailBranch21214

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21609 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39867236843) (Tr.node (17179869184, 33314497303) (Tr.node
    (17179869184, 30991326247) (Tr.node (17179869184, 30136585013) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30356106255) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31195789645) (Tr.node (17179869184, 30197070004) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30594630072) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34126992671) (Tr.node (17179869184, 31090442499) (Tr.node (17179869184,
    30146113644) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30585329257) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32411968779) (Tr.node (17179869184, 30332367934)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30867257704) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59356227488)`. -/
def tailBranch21610 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59356227488) tailBranch20841 tailBranch21609

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60495220763)`. -/
def tailBranch21611 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60495220763) tailBranch21610 tailBranch21226

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21621 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39859665570) (Tr.node (17179869184, 33304651422) (Tr.node
    (17179869184, 30990642460) (Tr.node (17179869184, 30136260658) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30355739560) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31186965145) (Tr.node (17179869184, 30196316851) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30594561417) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34126934406) (Tr.node (17179869184, 31087955951) (Tr.node (17179869184,
    30146092170) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30585157466) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32400699222) (Tr.node (17179869184, 30332084490)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30865155031) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59355307223)`. -/
def tailBranch21622 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59355307223) tailBranch20853 tailBranch21621

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 56655513447)`. -/
def tailBranch21623 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 56655513447) tailBranch21622 tailBranch21238

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21633 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39852136244) (Tr.node (17179869184, 33294828098) (Tr.node
    (17179869184, 30989959394) (Tr.node (17179869184, 30135936467) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30355373117) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31178153388) (Tr.node (17179869184, 30195564136) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30594492818) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34126876329) (Tr.node (17179869184, 31085472433) (Tr.node (17179869184,
    30146070707) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30584985804) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32389449628) (Tr.node (17179869184, 30331801223)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30863054312) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59354404487)`. -/
def tailBranch21634 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59354404487) tailBranch20865 tailBranch21633

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 53003185156)`. -/
def tailBranch21635 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 53003185156) tailBranch21634 tailBranch21250

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21645 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39817736109) (Tr.node (17179869184, 33289556689) (Tr.node
    (17179869184, 30988777947) (Tr.node (17179869184, 30135703961) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30354822945) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31169354337) (Tr.node (17179869184, 30194986355) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30594486506) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34125524077) (Tr.node (17179869184, 31083908093) (Tr.node (17179869184,
    30146049256) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30584659877) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32374091743) (Tr.node (17179869184, 30331631785)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30861534255) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58929135870)`. -/
def tailBranch21646 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58929135870) tailBranch20877 tailBranch21645

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 52990200922)`. -/
def tailBranch21647 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 52990200922) tailBranch21646 tailBranch21262

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21657 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39737595750) (Tr.node (17179869184, 33279790070) (Tr.node
    (17179869184, 30987597742) (Tr.node (17179869184, 30135380149) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30354456890) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31162866971) (Tr.node (17179869184, 30194560242) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30594480199) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34125468526) (Tr.node (17179869184, 31083049979) (Tr.node (17179869184,
    30146046732) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30584488376) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32354005313) (Tr.node (17179869184, 30331546997)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30860015607) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58511670788)`. -/
def tailBranch21658 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58511670788) tailBranch20889 tailBranch21657

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50669042356)`. -/
def tailBranch21659 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50669042356) tailBranch21658 tailBranch21274

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21669 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39703372985) (Tr.node (17179869184, 33264182941) (Tr.node
    (17179869184, 30985786349) (Tr.node (17179869184, 30135056500) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30354237396) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31158334557) (Tr.node (17179869184, 30194134377) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30594469689) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34122827026) (Tr.node (17179869184, 31082686683) (Tr.node (17179869184,
    30146044628) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30584422023) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32333954277) (Tr.node (17179869184, 30331517794)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30858982221) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58509024506)`. -/
def tailBranch21670 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58509024506) tailBranch20901 tailBranch21669

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50667487166)`. -/
def tailBranch21671 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50667487166) tailBranch21670 tailBranch21286

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21681 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39669335710) (Tr.node (17179869184, 33248611244) (Tr.node
    (17179869184, 30983976858) (Tr.node (17179869184, 30134733015) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30354018052) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31153808650) (Tr.node (17179869184, 30193708760) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30594459188) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34120193979) (Tr.node (17179869184, 31082323828) (Tr.node (17179869184,
    30146042525) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30584355719) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32313938511) (Tr.node (17179869184, 30331488609)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30857949792) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58506425063)`. -/
def tailBranch21682 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58506425063) tailBranch20913 tailBranch21681

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50665995471)`. -/
def tailBranch21683 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50665995471) tailBranch21682 tailBranch21298

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21693 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39661549026) (Tr.node (17179869184, 33233074816) (Tr.node
    (17179869184, 30982799184) (Tr.node (17179869184, 30134303473) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30353652971) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31150879658) (Tr.node (17179869184, 30193132604) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30594452944) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34111213540) (Tr.node (17179869184, 31081961413) (Tr.node (17179869184,
    30146040423) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30584184795) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32298665227) (Tr.node (17179869184, 30331459443)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30857308183) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58248709796)`. -/
def tailBranch21694 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58248709796) tailBranch20925 tailBranch21693

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50664562289)`. -/
def tailBranch21695 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50664562289) tailBranch21694 tailBranch21310

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21705 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39628064923) (Tr.node (17179869184, 33210438793) (Tr.node
    (17179869184, 30981622743) (Tr.node (17179869184, 30133980265) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30353105501) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31149198404) (Tr.node (17179869184, 30192707400) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30594446705) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34108583058) (Tr.node (17179869184, 31081882810) (Tr.node (17179869184,
    30146038322) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30584118531) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32278728426) (Tr.node (17179869184, 30331456856)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30856964410) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 57152162210)`. -/
def tailBranch21706 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 57152162210) tailBranch20937 tailBranch21705

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 49133022635)`. -/
def tailBranch21707 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 49133022635) tailBranch21706 tailBranch21322

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21717 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39620272119) (Tr.node (17179869184, 33179412200) (Tr.node
    (17179869184, 30979820390) (Tr.node (17179869184, 30133748211) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30352558404) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31148418680) (Tr.node (17179869184, 30192132006) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30594436291) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34105960913) (Tr.node (17179869184, 31081881169) (Tr.node (17179869184,
    30146035825) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30583947958) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32263500940) (Tr.node (17179869184, 30331427752)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30856620954) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56893903635)`. -/
def tailBranch21718 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56893903635) tailBranch20949 tailBranch21717

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 47657187841)`. -/
def tailBranch21719 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 47657187841) tailBranch21718 tailBranch21334

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21729 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39612520656) (Tr.node (17179869184, 33148455408) (Tr.node
    (17179869184, 30978019920) (Tr.node (17179869184, 30133516274) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30352011679) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31147640070) (Tr.node (17179869184, 30191556947) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30594425886) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34103347053) (Tr.node (17179869184, 31081879530) (Tr.node (17179869184,
    30146033330) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30583777513) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32248300052) (Tr.node (17179869184, 30331398666)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30856277815) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639913992)`. -/
def tailBranch21730 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639913992) tailBranch20961 tailBranch21729

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46233147546)`. -/
def tailBranch21731 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46233147546) tailBranch21730 tailBranch21346

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21741 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39604810097) (Tr.node (17179869184, 33125937026) (Tr.node
    (17179869184, 30976845997) (Tr.node (17179869184, 30133193654) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30351246686) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31145969047) (Tr.node (17179869184, 30190982220) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30594419709) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34094556443) (Tr.node (17179869184, 31081749929) (Tr.node (17179869184,
    30146012138) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30583607195) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32228484883) (Tr.node (17179869184, 30331314555)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30855639516) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639893876)`. -/
def tailBranch21742 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639893876) tailBranch20973 tailBranch21741

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46225086814)`. -/
def tailBranch21743 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46225086814) tailBranch21742 tailBranch21358

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21753 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 39572561351) (Tr.node (17179869184, 33110488313) (Tr.node
    (17179869184, 30975050005) (Tr.node (17179869184, 30132765539) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30350482212) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 31144300402) (Tr.node (17179869184, 30190557760) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 30594409351) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 34076027069) (Tr.node (17179869184, 31081289229) (Tr.node (17179869184,
    30145990957) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30583540949) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32213329380) (Tr.node (17179869184, 30331146993)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30854615982) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56401969326)`. -/
def tailBranch21754 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56401969326) tailBranch20985 tailBranch21753

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 45338791172)`. -/
def tailBranch21755 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 45338791172) tailBranch21754 tailBranch21370

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56167791775)`. -/
def tailBranch21765 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56167791775) (Tr.node (17179869184, 39499450992) (Tr.node (17179869184,
    33100758570) (Tr.node (17179869184, 30972501897) (Tr.node (17179869184, 30132217157) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30349936330) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31143523055) (Tr.node (17179869184, 30190260704) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30594399001) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 34067266596) (Tr.node (17179869184, 31081159664) (Tr.node (17179869184,
    30145988455) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30583370980) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32198200211) (Tr.node (17179869184, 30330867663)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30853117635) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21766 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21765 tailBranch20997

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21767 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21382 tailBranch21766

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55937245030)`. -/
def tailBranch21777 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55937245030) (Tr.node (17179869184, 39426720428) (Tr.node (17179869184,
    33091050522) (Tr.node (17179869184, 30969956441) (Tr.node (17179869184, 30131669052) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30349390819) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31142746812) (Tr.node (17179869184, 30189963820) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30594388660) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 34058533458) (Tr.node (17179869184, 31081030254) (Tr.node (17179869184,
    30145985955) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30583201137) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32183097286) (Tr.node (17179869184, 30330588507)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30851620665) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21778 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21777 tailBranch21009

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21779 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21394 tailBranch21778

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21780 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21587 tailBranch21779

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55062831137)`. -/
def tailBranch21789 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55062831137) (Tr.node (17179869184, 39297944429) (Tr.node (17179869184,
    33075732997) (Tr.node (17179869184, 30967413633) (Tr.node (17179869184, 30130986095) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30348628223) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31141088249) (Tr.node (17179869184, 30189540256) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30594382574) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 34055892693) (Tr.node (17179869184, 31080901000) (Tr.node (17179869184,
    30145964838) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30582880091) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32171990666) (Tr.node (17179869184, 30330169553)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30850125069) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21790 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21789 tailBranch21021

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21791 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21406 tailBranch21790

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21792 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21599 tailBranch21791

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54832648480)`. -/
def tailBranch21801 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54832648480) (Tr.node (17179869184, 39225713605) (Tr.node (17179869184,
    33060449472) (Tr.node (17179869184, 30965622966) (Tr.node (17179869184, 30130438478) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30348083317) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31140313188) (Tr.node (17179869184, 30188967748) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30594372280) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 34047237914) (Tr.node (17179869184, 31080444055) (Tr.node (17179869184,
    30145906985) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30582360442) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32160903245) (Tr.node (17179869184, 30329750861)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30848067728) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21802 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21801 tailBranch21033

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21803 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21418 tailBranch21802

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21804 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21611 tailBranch21803

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54831211280)`. -/
def tailBranch21813 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54831211280) (Tr.node (17179869184, 39098580488) (Tr.node (17179869184,
    33050783892) (Tr.node (17179869184, 30963834157) (Tr.node (17179869184, 30130011155) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30347538780) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31140088464) (Tr.node (17179869184, 30188544593) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30594293519) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 34044600244) (Tr.node (17179869184, 31080314837) (Tr.node (17179869184,
    30145849164) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30581594997) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32145893210) (Tr.node (17179869184, 30329472071)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30845360541) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21814 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21813 tailBranch21045

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21815 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21430 tailBranch21814

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21816 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21623 tailBranch21815

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54829795061)`. -/
def tailBranch21825 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54829795061) (Tr.node (17179869184, 38972094362) (Tr.node (17179869184,
    33041139671) (Tr.node (17179869184, 30962047202) (Tr.node (17179869184, 30129584048) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30346994612) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31139864057) (Tr.node (17179869184, 30188121683) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30594214823) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 34041970703) (Tr.node (17179869184, 31080185775) (Tr.node (17179869184,
    30145791373) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30580830120) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32130909033) (Tr.node (17179869184, 30329193454)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30842655831) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21826 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21825 tailBranch21057

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21827 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21442 tailBranch21826

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21828 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21635 tailBranch21827

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54621143406)`. -/
def tailBranch21837 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54621143406) (Tr.node (17179869184, 38776825810) (Tr.node (17179869184,
    33035797925) (Tr.node (17179869184, 30959517453) (Tr.node (17179869184, 30129157155) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30346234557) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31139094279) (Tr.node (17179869184, 30187550351) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30594204495) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 34039349240) (Tr.node (17179869184, 31080056866) (Tr.node (17179869184,
    30145770257) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30579772920) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32111441859) (Tr.node (17179869184, 30328775736)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30839215049) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21838 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21837 tailBranch21069

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21839 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21454 tailBranch21838

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21840 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21647 tailBranch21839

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54619290608)`. -/
def tailBranch21849 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54619290608) (Tr.node (17179869184, 38582540984) (Tr.node (17179869184,
    33033486242) (Tr.node (17179869184, 30956118072) (Tr.node (17179869184, 30128835356) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30345222996) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31137456171) (Tr.node (17179869184, 30186979347) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30594198569) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 34039245923) (Tr.node (17179869184, 31080054893) (Tr.node (17179869184,
    30145749153) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30578716502) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32096501904) (Tr.node (17179869184, 30328191071)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30836514648) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21850 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21849 tailBranch21081

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21851 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21466 tailBranch21850

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21852 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21659 tailBranch21851

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54490319955)`. -/
def tailBranch21861 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54490319955) (Tr.node (17179869184, 38306383649) (Tr.node (17179869184,
    33028175929) (Tr.node (17179869184, 30953592718) (Tr.node (17179869184, 30128408948) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30344463811) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31135820364) (Tr.node (17179869184, 30186557010) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30594133397) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 34038308297) (Tr.node (17179869184, 31079926560) (Tr.node (17179869184,
    30145728059) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30577321613) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32077109655) (Tr.node (17179869184, 30327411721)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30833080861) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21862 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21861 tailBranch21093

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21863 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21478 tailBranch21862

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110219816452)`. -/
def tailBranch21864 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110219816452) tailBranch21671 tailBranch21863

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54363128265)`. -/
def tailBranch21873 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54363128265) (Tr.node (17179869184, 38031603663) (Tr.node (17179869184,
    33022877248) (Tr.node (17179869184, 30951069972) (Tr.node (17179869184, 30127982754) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30343705138) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31134186854) (Tr.node (17179869184, 30186134916) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30594068277) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 34037373526) (Tr.node (17179869184, 31079798379) (Tr.node (17179869184,
    30145706977) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30575927756) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32057750584) (Tr.node (17179869184, 30326632854)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30829650206) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21874 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21873 tailBranch21105

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21875 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21490 tailBranch21874

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109908892417)`. -/
def tailBranch21876 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109908892417) tailBranch21683 tailBranch21875

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21877 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21876 tailBranch21780

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53815961573)`. -/
def tailBranch21885 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53815961573) (Tr.node (17179869184, 37839467127) (Tr.node (17179869184,
    33013391592) (Tr.node (17179869184, 30949288737) (Tr.node (17179869184, 30127661341) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30343162139) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31133418427) (Tr.node (17179869184, 30185713065) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30594003211) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 34032342995) (Tr.node (17179869184, 31079670351) (Tr.node (17179869184,
    30145649439) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30574873213) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32038424577) (Tr.node (17179869184, 30325631950)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30825401281) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21886 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21885 tailBranch21117

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21887 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21502 tailBranch21886

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109630761389)`. -/
def tailBranch21888 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109630761389) tailBranch21695 tailBranch21887

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21889 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21888 tailBranch21792

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53688516837)`. -/
def tailBranch21897 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53688516837) (Tr.node (17179869184, 37714633271) (Tr.node (17179869184,
    33008108202) (Tr.node (17179869184, 30948119170) (Tr.node (17179869184, 30127235631) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30342404646) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31133191629) (Tr.node (17179869184, 30185143650) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30593997237) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 34020014428) (Tr.node (17179869184, 31079668288) (Tr.node (17179869184,
    30145628365) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30573481681) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 32014119823) (Tr.node (17179869184, 30324853922)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30821156224) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21898 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21897 tailBranch21129

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21899 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21514 tailBranch21898

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923850639)`. -/
def tailBranch21900 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923850639) tailBranch21707 tailBranch21899

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21901 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21900 tailBranch21804

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53562760162)`. -/
def tailBranch21909 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53562760162) (Tr.node (17179869184, 37642198939) (Tr.node (17179869184,
    33002836309) (Tr.node (17179869184, 30947432225) (Tr.node (17179869184, 30126691119) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30341862246) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31132426328) (Tr.node (17179869184, 30184722205) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30593987194) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 34014997076) (Tr.node (17179869184, 31079597417) (Tr.node (17179869184,
    30145625808) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30571707111) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31994851574) (Tr.node (17179869184, 30324076376)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30817733517) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21910 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21909 tailBranch21141

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21911 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21526 tailBranch21910

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923376067)`. -/
def tailBranch21912 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923376067) tailBranch21719 tailBranch21911

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 188312024189)`. -/
def tailBranch21913 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 188312024189) tailBranch21912 tailBranch21816

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438647411)`. -/
def tailBranch21921 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438647411) (Tr.node (17179869184, 37570118810) (Tr.node (17179869184,
    32997575865) (Tr.node (17179869184, 30946745985) (Tr.node (17179869184, 30126146880) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30341320212) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31131662095) (Tr.node (17179869184, 30184301002) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30593977158) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 34009994814) (Tr.node (17179869184, 31079526630) (Tr.node (17179869184,
    30145623252) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30569933848) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31975616067) (Tr.node (17179869184, 30323299312)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30814313920) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21922 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21921 tailBranch21153

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21923 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21538 tailBranch21922

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86922939503)`. -/
def tailBranch21924 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86922939503) tailBranch21731 tailBranch21923

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 98112967458)`. -/
def tailBranch21925 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 98112967458) tailBranch21924 tailBranch21828

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21926 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21925 tailBranch21877

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438612564)`. -/
def tailBranch21933 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438612564) (Tr.node (17179869184, 37535624757) (Tr.node (17179869184,
    32988203348) (Tr.node (17179869184, 30945581141) (Tr.node (17179869184, 30125721697) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30340778542) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31131435188) (Tr.node (17179869184, 30183732751) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30593971244) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 34005007551) (Tr.node (17179869184, 31079455926) (Tr.node (17179869184,
    30145621328) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30567732354) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31951452875) (Tr.node (17179869184, 30322301328)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30811625680) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21934 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21933 tailBranch21165

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21935 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21550 tailBranch21934

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 74016607389)`. -/
def tailBranch21936 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 74016607389) tailBranch21743 tailBranch21935

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 95165047638)`. -/
def tailBranch21937 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 95165047638) tailBranch21936 tailBranch21840

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(274877906944, 444918075802)`. -/
def tailBranch21938 : Tr (ℕ × ℕ) :=
  Tr.node (274877906944, 444918075802) tailBranch21937 tailBranch21889

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53320795053)`. -/
def tailBranch21945 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53320795053) (Tr.node (17179869184, 37524855622) (Tr.node (17179869184,
    32982958025) (Tr.node (17179869184, 30943813175) (Tr.node (17179869184, 30125296727) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30340023557) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31131428852) (Tr.node (17179869184, 30182995681) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30593961253) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 33992905298) (Tr.node (17179869184, 31079385306) (Tr.node (17179869184,
    30145618780) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30565961404) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31932274605) (Tr.node (17179869184, 30321055145)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30808212986) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21946 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21945 tailBranch21177

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21947 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21562 tailBranch21946

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 73946059550)`. -/
def tailBranch21948 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 73946059550) tailBranch21755 tailBranch21947

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110572313052)`. -/
def tailBranch21949 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110572313052) tailBranch21948 tailBranch21852

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(137438953472, 152299416690)`. -/
def tailBranch21950 : Tr (ℕ × ℕ) :=
  Tr.node (137438953472, 152299416690) tailBranch21949 tailBranch21901

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(549755813888, 1483286220167)`. -/
def tailBranch21951 : Tr (ℕ × ℕ) :=
  Tr.node (549755813888, 1483286220167) tailBranch21950 tailBranch21926

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52853490187)`. -/
def tailBranch21957 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52853490187) (Tr.node (17179869184, 37514138387) (Tr.node (17179869184,
    32973636069) (Tr.node (17179869184, 30942047022) (Tr.node (17179869184, 30124975939) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30339482484) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 31131203099) (Tr.node (17179869184, 30182068099) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 30593955371) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 33970655140) (Tr.node (17179869184, 31079314770) (Tr.node (17179869184,
    30145616862) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30564191756) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 31908201944) (Tr.node (17179869184, 30319533588)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30803991057) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21958 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21957 tailBranch21189

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 67016459577)`. -/
def tailBranch21959 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 67016459577) tailBranch21574 tailBranch21958

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21960 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21959 tailBranch21767

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21961 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21864 tailBranch21960

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21962 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21913 tailBranch21961

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21963 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21938 tailBranch21962

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch21964 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch21951 tailBranch21963

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38972094362)`. -/
def tailBranch25086 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38972094362) (Tr.node (17179869184, 33041139671) (Tr.node (17179869184,
    30962047202) (Tr.node (17179869184, 30129584048) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30346994612) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31139864057) (Tr.node (17179869184, 30188121683) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30594214823) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30053635483) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38776825810)`. -/
def tailBranch25099 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38776825810) (Tr.node (17179869184, 33035797925) (Tr.node (17179869184,
    30959517453) (Tr.node (17179869184, 30129157155) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30346234557) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31139094279) (Tr.node (17179869184, 30187550351) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30594204495) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30053189811) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38582540984)`. -/
def tailBranch25112 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38582540984) (Tr.node (17179869184, 33033486242) (Tr.node (17179869184,
    30956118072) (Tr.node (17179869184, 30128835356) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30345222996) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31137456171) (Tr.node (17179869184, 30186979347) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30594198569) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30052643532) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38306383649)`. -/
def tailBranch25125 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38306383649) (Tr.node (17179869184, 33028175929) (Tr.node (17179869184,
    30953592718) (Tr.node (17179869184, 30128408948) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30344463811) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31135820364) (Tr.node (17179869184, 30186557010) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30594133397) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30052198213) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38031603663)`. -/
def tailBranch25138 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38031603663) (Tr.node (17179869184, 33022877248) (Tr.node (17179869184,
    30951069972) (Tr.node (17179869184, 30127982754) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30343705138) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31134186854) (Tr.node (17179869184, 30186134916) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30594068277) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30051753093) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37839467127)`. -/
def tailBranch25151 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37839467127) (Tr.node (17179869184, 33013391592) (Tr.node (17179869184,
    30949288737) (Tr.node (17179869184, 30127661341) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30343162139) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31133418427) (Tr.node (17179869184, 30185713065) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30594003211) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30051207637) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37714633271)`. -/
def tailBranch25164 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37714633271) (Tr.node (17179869184, 33008108202) (Tr.node (17179869184,
    30948119170) (Tr.node (17179869184, 30127235631) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30342404646) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31133191629) (Tr.node (17179869184, 30185143650) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593997237) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30050662423) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37642198939)`. -/
def tailBranch25177 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37642198939) (Tr.node (17179869184, 33002836309) (Tr.node (17179869184,
    30947432225) (Tr.node (17179869184, 30126691119) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30341862246) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31132426328) (Tr.node (17179869184, 30184722205) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593987194) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30050217811) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37570118810)`. -/
def tailBranch25190 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37570118810) (Tr.node (17179869184, 32997575865) (Tr.node (17179869184,
    30946745985) (Tr.node (17179869184, 30126146880) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30341320212) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31131662095) (Tr.node (17179869184, 30184301002) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593977158) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30049773396) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37535624757)`. -/
def tailBranch25203 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37535624757) (Tr.node (17179869184, 32988203348) (Tr.node (17179869184,
    30945581141) (Tr.node (17179869184, 30125721697) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30340778542) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31131435188) (Tr.node (17179869184, 30183732751) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593971244) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30049229002) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37524855622)`. -/
def tailBranch25216 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37524855622) (Tr.node (17179869184, 32982958025) (Tr.node (17179869184,
    30943813175) (Tr.node (17179869184, 30125296727) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30340023557) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31131428852) (Tr.node (17179869184, 30182995681) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593961253) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30048684848) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37514138387)`. -/
def tailBranch25229 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37514138387) (Tr.node (17179869184, 32973636069) (Tr.node (17179869184,
    30942047022) (Tr.node (17179869184, 30124975939) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30339482484) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31131203099) (Tr.node (17179869184, 30182068099) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593955371) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30048240941) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37503472554)`. -/
def tailBranch25242 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37503472554) (Tr.node (17179869184, 32964334182) (Tr.node (17179869184,
    30940282677) (Tr.node (17179869184, 30124655312) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338941774) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130977659) (Tr.node (17179869184, 30181141049) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593949493) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30047797230) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37502930838)`. -/
def tailBranch25255 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37502930838) (Tr.node (17179869184, 32949840297) (Tr.node (17179869184,
    30939120941) (Tr.node (17179869184, 30124424072) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338578984) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130971174) (Tr.node (17179869184, 30180405040) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593943620) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30047253893) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37499798650)`. -/
def tailBranch25268 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37499798650) (Tr.node (17179869184, 32940568365) (Tr.node (17179869184,
    30938435519) (Tr.node (17179869184, 30124103813) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338358564) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130964698) (Tr.node (17179869184, 30179669453) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593933748) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30046600950) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37499279262)`. -/
def tailBranch25281 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37499279262) (Tr.node (17179869184, 32926148803) (Tr.node (17179869184,
    30937276704) (Tr.node (17179869184, 30123872763) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338245105) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130867420) (Tr.node (17179869184, 30178744224) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593927906) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30045948297) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37498762318)`. -/
def tailBranch25294 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37498762318) (Tr.node (17179869184, 32911760019) (Tr.node (17179869184,
    30936119070) (Tr.node (17179869184, 30123641829) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338131722) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130770276) (Tr.node (17179869184, 30177819525) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593922069) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30045295932) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37495755268)`. -/
def tailBranch25307 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37495755268) (Tr.node (17179869184, 32902527804) (Tr.node (17179869184,
    30934962616) (Tr.node (17179869184, 30123322145) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338089950) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130673266) (Tr.node (17179869184, 30176683962) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593858719) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30044753417) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37478414075)`. -/
def tailBranch25320 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37478414075) (Tr.node (17179869184, 32888212262) (Tr.node (17179869184,
    30933213076) (Tr.node (17179869184, 30123091400) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338048207) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130576390) (Tr.node (17179869184, 30175549048) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593852870) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30044101680) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37435224331)`. -/
def tailBranch25333 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37435224331) (Tr.node (17179869184, 32879009580) (Tr.node (17179869184,
    30932058432) (Tr.node (17179869184, 30122860770) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338042982) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130570299) (Tr.node (17179869184, 30174625704) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593789692) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30043330820) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37392234079)`. -/
def tailBranch25346 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37392234079) (Tr.node (17179869184, 32869826376) (Tr.node (17179869184,
    30930904961) (Tr.node (17179869184, 30122630255) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30338037761) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130564217) (Tr.node (17179869184, 30173702887) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593726566) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30042560300) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37312568161)`. -/
def tailBranch25359 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37312568161) (Tr.node (17179869184, 32864600940) (Tr.node (17179869184,
    30929162073) (Tr.node (17179869184, 30122399855) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337996173) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130558143) (Tr.node (17179869184, 30172570167) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593720688) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30041909325) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37185493764)`. -/
def tailBranch25372 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37185493764) (Tr.node (17179869184, 32855465888) (Tr.node (17179869184,
    30928010403) (Tr.node (17179869184, 30122081156) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337990946) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130342318) (Tr.node (17179869184, 30171648288) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593714815) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30041367731) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37000576351)`. -/
def tailBranch25385 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37000576351) (Tr.node (17179869184, 32846350048) (Tr.node (17179869184,
    30927327082) (Tr.node (17179869184, 30121850944) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337987445) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130336178) (Tr.node (17179869184, 30170726934) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593705318) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30040925381) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36816497568)`. -/
def tailBranch25398 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36816497568) (Tr.node (17179869184, 32837253338) (Tr.node (17179869184,
    30926644452) (Tr.node (17179869184, 30121620847) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337983948) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130330046) (Tr.node (17179869184, 30169806104) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593695829) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30040483227) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36565069206)`. -/
def tailBranch25411 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36565069206) (Tr.node (17179869184, 32828175679) (Tr.node (17179869184,
    30925497339) (Tr.node (17179869184, 30121464742) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337978756) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130116079) (Tr.node (17179869184, 30169073802) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593690012) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30040130131) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36382363349)`. -/
def tailBranch25424 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36382363349) (Tr.node (17179869184, 32822976804) (Tr.node (17179869184,
    30924351384) (Tr.node (17179869184, 30121368268) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337937520) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130109882) (Tr.node (17179869184, 30168154133) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593627679) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30039856023) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36256965421)`. -/
def tailBranch25437 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36256965421) (Tr.node (17179869184, 32813946156) (Tr.node (17179869184,
    30923670003) (Tr.node (17179869184, 30121317107) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337896311) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130103693) (Tr.node (17179869184, 30167026027) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593621851) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30039503274) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36132126061)`. -/
def tailBranch25450 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36132126061) (Tr.node (17179869184, 32804934303) (Tr.node (17179869184,
    30922989309) (Tr.node (17179869184, 30121265972) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337855129) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130097512) (Tr.node (17179869184, 30165898562) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593616027) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30039150681) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36007840313)`. -/
def tailBranch25463 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36007840313) (Tr.node (17179869184, 32799754090) (Tr.node (17179869184,
    30921847866) (Tr.node (17179869184, 30121245847) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337849914) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31130005929) (Tr.node (17179869184, 30164980234) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593553982) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30038876870) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35829168689)`. -/
def tailBranch25476 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35829168689) (Tr.node (17179869184, 32797342132) (Tr.node (17179869184,
    30921168136) (Tr.node (17179869184, 30121194781) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337846512) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31129914470) (Tr.node (17179869184, 30164249407) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593491986) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30038671836) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35705756599)`. -/
def tailBranch25489 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35705756599) (Tr.node (17179869184, 32792190115) (Tr.node (17179869184,
    30920029508) (Tr.node (17179869184, 30121098675) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337841316) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31129908475) (Tr.node (17179869184, 30163684518) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593430040) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30038466893) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35582884607)`. -/
def tailBranch25502 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35582884607) (Tr.node (17179869184, 32787048732) (Tr.node (17179869184,
    30918892023) (Tr.node (17179869184, 30121002617) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337836124) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31129902488) (Tr.node (17179869184, 30163119949) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593368144) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30038262040) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35504360313)`. -/
def tailBranch25515 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35504360313) (Tr.node (17179869184, 32784642515) (Tr.node (17179869184,
    30918213536) (Tr.node (17179869184, 30120847523) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337795254) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31129695072) (Tr.node (17179869184, 30162699669) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593362259) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30038057277) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35460041032)`. -/
def tailBranch25528 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35460041032) (Tr.node (17179869184, 32782241245) (Tr.node (17179869184,
    30917078845) (Tr.node (17179869184, 30120751535) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337790056) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31129002071) (Tr.node (17179869184, 30162402297) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593353216) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30037911166) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35440040791)`. -/
def tailBranch25541 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35440040791) (Tr.node (17179869184, 32777144720) (Tr.node (17179869184,
    30915945290) (Tr.node (17179869184, 30120655593) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337786715) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31127541622) (Tr.node (17179869184, 30161982568) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593282128) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30037706610) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35420126572)`. -/
def tailBranch25554 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35420126572) (Tr.node (17179869184, 32772058629) (Tr.node (17179869184,
    30914812869) (Tr.node (17179869184, 30120559699) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337783376) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31126083136) (Tr.node (17179869184, 30161563077) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593211097) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30037502144) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35414789905)`. -/
def tailBranch25567 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35414789905) (Tr.node (17179869184, 32769663118) (Tr.node (17179869184,
    30914135901) (Tr.node (17179869184, 30120463852) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337778214) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31125391244) (Tr.node (17179869184, 30161266082) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30593019629) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30037356179) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35409475997)`. -/
def tailBranch25580 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35409475997) (Tr.node (17179869184, 32767272492) (Tr.node (17179869184,
    30913797305) (Tr.node (17179869184, 30120309272) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337737686) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31125182461) (Tr.node (17179869184, 30161070384) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30592948638) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30037258840) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35389976171)`. -/
def tailBranch25593 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35389976171) (Tr.node (17179869184, 32762230327) (Tr.node (17179869184,
    30913122080) (Tr.node (17179869184, 30120213494) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337732518) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31124973956) (Tr.node (17179869184, 30160773788) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30592939502) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30037113025) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35370558798)`. -/
def tailBranch25606 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35370558798) (Tr.node (17179869184, 32757198399) (Tr.node (17179869184,
    30912447528) (Tr.node (17179869184, 30120117763) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337727353) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31124765731) (Tr.node (17179869184, 30160477359) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30592930373) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30036967274) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35328489401)`. -/
def tailBranch25619 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35328489401) (Tr.node (17179869184, 32754813550) (Tr.node (17179869184,
    30912109387) (Tr.node (17179869184, 30120066750) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337686974) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31124758684) (Tr.node (17179869184, 30160181097) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30592859695) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30036763394) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35309157917)`. -/
def tailBranch25632 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35309157917) (Tr.node (17179869184, 32749808279) (Tr.node (17179869184,
    30911436565) (Tr.node (17179869184, 30119971140) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337578168) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31124751646) (Tr.node (17179869184, 30159985687) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30592669693) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30036559603) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35303752979)`. -/
def tailBranch25645 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35303752979) (Tr.node (17179869184, 32744813111) (Tr.node (17179869184,
    30910316054) (Tr.node (17179869184, 30119817101) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337469435) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31124545152) (Tr.node (17179869184, 30159790387) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30592302869) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30036413996) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298370515)`. -/
def tailBranch25658 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298370515) (Tr.node (17179869184, 32739828003) (Tr.node (17179869184,
    30909196653) (Tr.node (17179869184, 30119663138) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337360772) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31124338933) (Tr.node (17179869184, 30159595197) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30591936334) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30036268454) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298293179)`. -/
def tailBranch25671 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298293179) (Tr.node (17179869184, 32737449453) (Tr.node (17179869184,
    30908525056) (Tr.node (17179869184, 30119437033) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337252182) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31124331758) (Tr.node (17179869184, 30159299789) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30591746549) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30036171260) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298216161)`. -/
def tailBranch25684 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298216161) (Tr.node (17179869184, 32732490496) (Tr.node (17179869184,
    30908186943) (Tr.node (17179869184, 30119211040) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30337042517) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31124126528) (Tr.node (17179869184, 30158883621) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30591675722) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30036112659) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298139460)`. -/
def tailBranch25697 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298139460) (Tr.node (17179869184, 32724029700) (Tr.node (17179869184,
    30907517058) (Tr.node (17179869184, 30119057240) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30336934013) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31124119289) (Tr.node (17179869184, 30158588483) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30591486353) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30036015569) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298063073)`. -/
def tailBranch25710 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298063073) (Tr.node (17179869184, 32715585808) (Tr.node (17179869184,
    30906847835) (Tr.node (17179869184, 30118903515) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30336825581) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31124112060) (Tr.node (17179869184, 30158293511) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30591297133) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035918522) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35297986997)`. -/
def tailBranch25723 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35297986997) (Tr.node (17179869184, 32710644406) (Tr.node (17179869184,
    30906510179) (Tr.node (17179869184, 30118808031) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30336717219) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31123908520) (Tr.node (17179869184, 30158098617) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30591108062) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035859967) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35295096646)`. -/
def tailBranch25736 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35295096646) (Tr.node (17179869184, 32708264387) (Tr.node (17179869184,
    30906172856) (Tr.node (17179869184, 30118654489) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30336676774) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31123901227) (Tr.node (17179869184, 30157903832) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30591037246) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035830212) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35295025506)`. -/
def tailBranch25749 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35295025506) (Tr.node (17179869184, 32703348586) (Tr.node (17179869184,
    30906054084) (Tr.node (17179869184, 30118559074) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30336568609) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31123698656) (Tr.node (17179869184, 30157609479) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30590848587) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035800470) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35294954652)`. -/
def tailBranch25762 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35294954652) (Tr.node (17179869184, 32698442530) (Tr.node (17179869184,
    30905935429) (Tr.node (17179869184, 30118463705) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30336460515) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31123496351) (Tr.node (17179869184, 30157315292) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30590660077) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035770741) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35290090666)`. -/
def tailBranch25775 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35290090666) (Tr.node (17179869184, 32696068409) (Tr.node (17179869184,
    30905816890) (Tr.node (17179869184, 30118310452) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30336252346) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31122835720) (Tr.node (17179869184, 30157120734) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30590297733) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035760114) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285246096)`. -/
def tailBranch25788 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285246096) (Tr.node (17179869184, 32691187588) (Tr.node (17179869184,
    30905481696) (Tr.node (17179869184, 30118085729) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30336044312) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31121455452) (Tr.node (17179869184, 30156826937) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30589935674) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035758970) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285167704)`. -/
def tailBranch25801 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285167704) (Tr.node (17179869184, 32686316385) (Tr.node (17179869184,
    30905363231) (Tr.node (17179869184, 30117861116) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30335936321) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31120795780) (Tr.node (17179869184, 30156413668) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30589573898) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035757827) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285089622)`. -/
def tailBranch25814 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285089622) (Tr.node (17179869184, 32681454761) (Tr.node (17179869184,
    30905244883) (Tr.node (17179869184, 30117636612) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30335828400) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31120136971) (Tr.node (17179869184, 30156000630) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30589212406) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035756685) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35280368197)`. -/
def tailBranch25827 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35280368197) (Tr.node (17179869184, 32673236257) (Tr.node (17179869184,
    30905232772) (Tr.node (17179869184, 30117327263) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30335787871) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31119479023) (Tr.node (17179869184, 30155448115) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30589024178) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035755437) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35263953968)`. -/
def tailBranch25840 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35263953968) (Tr.node (17179869184, 32668387953) (Tr.node (17179869184,
    30905217529) (Tr.node (17179869184, 30116919601) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30335782352) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    31119275751) (Tr.node (17179869184, 30154736060) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30588836097) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035754298) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch25853 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35259237548) (Tr.node (17179869184, 31119267377) (Tr.node
    (17179869184, 30154024402) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30588764942) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035753159) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32666017655) (Tr.node (17179869184, 30335741910) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30905090426) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30116400198) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch25866 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35254539516) (Tr.node (17179869184, 31119259013) (Tr.node
    (17179869184, 30153313142) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30588693842) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035752020) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32663651982) (Tr.node (17179869184, 30335701493) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30904963446) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30115881048) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch25879 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35254441362) (Tr.node (17179869184, 31119057372) (Tr.node
    (17179869184, 30152761609) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30588683808) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035741479) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32661290916) (Tr.node (17179869184, 30335594194) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30904836590) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30115236893) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch25892 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35252110978) (Tr.node (17179869184, 31119048945) (Tr.node
    (17179869184, 30152349376) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30588612888) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035712054) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32660515291) (Tr.node (17179869184, 30335388143) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30904709858) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30114593052) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch25905 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35252017954) (Tr.node (17179869184, 31118978974) (Tr.node
    (17179869184, 30152056080) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30588602844) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035654288) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32660463599) (Tr.node (17179869184, 30335182226) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30904694465) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30113811014) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch25918 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35251925288) (Tr.node (17179869184, 31118909093) (Tr.node
    (17179869184, 30151762947) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30588592807) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035596548) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32660412007) (Tr.node (17179869184, 30334976442) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30904679087) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30113029358) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch25931 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35251832976) (Tr.node (17179869184, 31118900866) (Tr.node
    (17179869184, 30151568355) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30588522190) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035567140) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32660234107) (Tr.node (17179869184, 30334640521) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30904663725) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30112386329) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch25944 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35247420600) (Tr.node (17179869184, 31118892650) (Tr.node
    (17179869184, 30151275608) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30588336395) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035556585) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32660183280) (Tr.node (17179869184, 30334434930) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30904537963) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30111868293) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch25957 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35247324813) (Tr.node (17179869184, 31118884445) (Tr.node
    (17179869184, 30151081183) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30588150745) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035555426) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32660007112) (Tr.node (17179869184, 30334327727) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30904195896) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30111461651) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch25970 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35247229388) (Tr.node (17179869184, 31118876251) (Tr.node
    (17179869184, 30150886866) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30587965238) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035554267) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32659831283) (Tr.node (17179869184, 30334220593) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30903854160) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30111055207) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch25983 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35242922819) (Tr.node (17179869184, 31118680348) (Tr.node
    (17179869184, 30150594727) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30587894636) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035553109) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32659781853) (Tr.node (17179869184, 30334179952) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30903191503) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30110648960) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch25996 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35242823985) (Tr.node (17179869184, 31118672092) (Tr.node
    (17179869184, 30150185034) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30587709527) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035551918) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32659732517) (Tr.node (17179869184, 30334073010) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30902103550) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30110242911) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26009 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35238576729) (Tr.node (17179869184, 31118604500) (Tr.node
    (17179869184, 30149893160) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30587638966) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035550763) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32658993817) (Tr.node (17179869184, 30334032388) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30901016647) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30109726360) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26022 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35234345292) (Tr.node (17179869184, 31118536994) (Tr.node
    (17179869184, 30149601447) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30587568460) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035549608) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32658256525) (Tr.node (17179869184, 30333991793) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30899930794) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30109210060) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26035 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35234239300) (Tr.node (17179869184, 31118165998) (Tr.node
    (17179869184, 30149309896) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30587383999) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035539128) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32657520636) (Tr.node (17179869184, 30333985973) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30899269614) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30108694011) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26048 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35234133699) (Tr.node (17179869184, 31118098433) (Tr.node
    (17179869184, 30149115932) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30587032118) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035537972) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32657470058) (Tr.node (17179869184, 30333980156) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30898186309) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30108054550) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26061 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35232217635) (Tr.node (17179869184, 31118030954) (Tr.node
    (17179869184, 30148999664) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30586847832) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035527506) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32657305508) (Tr.node (17179869184, 30333977790) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30896578306) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30107538944) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26074 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35230308601) (Tr.node (17179869184, 31117963561) (Tr.node
    (17179869184, 30148883460) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30586663690) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035517045) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32657141270) (Tr.node (17179869184, 30333975426) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30894971849) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30107023588) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26087 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35220889824) (Tr.node (17179869184, 31117596070) (Tr.node
    (17179869184, 30148767320) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30586593120) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035487982) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32656977342) (Tr.node (17179869184, 30333945411) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30893890756) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30106618563) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26100 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35218977712) (Tr.node (17179869184, 31117528619) (Tr.node
    (17179869184, 30148573930) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30586582628) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035458931) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32656928727) (Tr.node (17179869184, 30333943042) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30893230619) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30106103762) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26113 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35217072541) (Tr.node (17179869184, 31117521239) (Tr.node
    (17179869184, 30148283817) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30586512233) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035402028) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32656880203) (Tr.node (17179869184, 30333937305) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30892887627) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30105699079) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26126 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35215174261) (Tr.node (17179869184, 31117513869) (Tr.node
    (17179869184, 30147993864) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30586441893) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035345151) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32656831770) (Tr.node (17179869184, 30333931571) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30892544963) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30105294592) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26139 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35206001234) (Tr.node (17179869184, 31117447127) (Tr.node
    (17179869184, 30147704071) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30586431373) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035288297) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32656671888) (Tr.node (17179869184, 30333925841) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30891887422) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30104986810) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26152 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35204100250) (Tr.node (17179869184, 31117439850) (Tr.node
    (17179869184, 30147510963) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30586361207) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035194422) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32656624145) (Tr.node (17179869184, 30333923502) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30891545161) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30104679176) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26165 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35202206068) (Tr.node (17179869184, 31117373501) (Tr.node
    (17179869184, 30147317962) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30586350678) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30035054333) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32656465780) (Tr.node (17179869184, 30333893822) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30891415846) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30104275374) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26178 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35200318638) (Tr.node (17179869184, 31117307235) (Tr.node
    (17179869184, 30147125066) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30586340158) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30034914304) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32656307711) (Tr.node (17179869184, 30333864161) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30891286653) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30103871767) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26191 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35191380678) (Tr.node (17179869184, 31116948674) (Tr.node
    (17179869184, 30147009067) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30586329645) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30034718944) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32655287570) (Tr.node (17179869184, 30333861811) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30890945871) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30103359151) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26204 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35170275862) (Tr.node (17179869184, 31116066353) (Tr.node
    (17179869184, 30146893132) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30586259890) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30034579014) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32652662568) (Tr.node (17179869184, 30333832216) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30890605414) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30102955884) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26217 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35131996631) (Tr.node (17179869184, 31115708181) (Tr.node
    (17179869184, 30146834534) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30586249368) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30034439143) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32650042432) (Tr.node (17179869184, 30333829860) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30889954046) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30102552811) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26230 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35093851950) (Tr.node (17179869184, 31115350458) (Tr.node
    (17179869184, 30146775969) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30586238854) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30034299333) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32647427143) (Tr.node (17179869184, 30333827507) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30889303298) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30102149931) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26243 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 35033795181) (Tr.node (17179869184, 31115283506) (Tr.node
    (17179869184, 30146755299) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30586235425) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30034205615) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32646407725) (Tr.node (17179869184, 30333821925) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30888653167) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30101638470) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26256 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34947079704) (Tr.node (17179869184, 31114927186) (Tr.node
    (17179869184, 30146753215) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30586187279) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30034148773) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32643805683) (Tr.node (17179869184, 30333816347) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30887594671) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30101005609) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26269 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34887356024) (Tr.node (17179869184, 31114054355) (Tr.node
    (17179869184, 30146732584) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30586042853) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30034055152) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32638902624) (Tr.node (17179869184, 30333814013) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30886945432) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30100373053) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26282 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34827839359) (Tr.node (17179869184, 31113182615) (Tr.node
    (17179869184, 30146711963) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30585898538) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033961572) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32634008570) (Tr.node (17179869184, 30333811680) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30886296807) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30099740801) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26295 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34768528279) (Tr.node (17179869184, 31112311962) (Tr.node
    (17179869184, 30146691354) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30585850394) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033904775) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32626114751) (Tr.node (17179869184, 30333806136) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30885956881) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30099230157) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26308 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34683304980) (Tr.node (17179869184, 31110703336) (Tr.node
    (17179869184, 30146633137) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30585802288) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033875606) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32614522438) (Tr.node (17179869184, 30333803814) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30885617277) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30098828046) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26321 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34624319530) (Tr.node (17179869184, 31108134659) (Tr.node
    (17179869184, 30146574951) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30585798773) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033864932) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32606651331) (Tr.node (17179869184, 30333774683) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30885486848) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30098521432) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26334 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34565535739) (Tr.node (17179869184, 31105569175) (Tr.node
    (17179869184, 30146516797) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30585795261) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033854263) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32598794574) (Tr.node (17179869184, 30333745571) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30885356543) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30098214965) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26347 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34481375321) (Tr.node (17179869184, 31103964435) (Tr.node
    (17179869184, 30146496187) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30585785189) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033852972) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32590952115) (Tr.node (17179869184, 30333716477) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30885018383) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097990919) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26360 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34397500677) (Tr.node (17179869184, 31103094534) (Tr.node
    (17179869184, 30146494063) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30585717726) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033842318) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32583123902) (Tr.node (17179869184, 30333714139) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30884680542) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097836351) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch26373 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 34339156900) (Tr.node (17179869184, 31101494812) (Tr.node
    (17179869184, 30146473491) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30585707646) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30033841027) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 32571665895) (Tr.node (17179869184, 30333711802) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30884038858) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 30097738353) .nil .nil) .nil)))

end TernaryGoldbach.MinorArcs.G2TailNum
