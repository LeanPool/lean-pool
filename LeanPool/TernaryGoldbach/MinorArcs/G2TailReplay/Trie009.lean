/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie007
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie008
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54710 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53813 tailBranch54709

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54711 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54262 tailBranch54710

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86922939503)`. -/
def tailBranch54712 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86922939503) tailBranch54487 tailBranch54711

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 98112967458)`. -/
def tailBranch54713 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 98112967458) tailBranch54712 tailBranch54600

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33467927060)`. -/
def tailBranch54721 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33467927060) (Tr.node (17179869184, 31055334086) (Tr.node (17179869184,
    30141757743) (Tr.node (17179869184, 29594059331) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29795292103) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30418051379) (Tr.node (17179869184, 29630410595) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30009456070) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552737599) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41425154676)`. -/
def tailBranch54722 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41425154676) tailBranch54721 tailBranch51137

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54723 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54722 tailBranch52930

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54724 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53827 tailBranch54723

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54725 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54276 tailBranch54724

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 74016607389)`. -/
def tailBranch54726 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 74016607389) tailBranch54501 tailBranch54725

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 95165047638)`. -/
def tailBranch54727 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 95165047638) tailBranch54726 tailBranch54614

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33452338459)`. -/
def tailBranch54735 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33452338459) (Tr.node (17179869184, 31055031708) (Tr.node (17179869184,
    30141755418) (Tr.node (17179869184, 29593974896) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29794729044) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30413972253) (Tr.node (17179869184, 29630153461) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30009153353) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552732833) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41424914378)`. -/
def tailBranch54736 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41424914378) tailBranch54735 tailBranch51151

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54737 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54736 tailBranch52944

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54738 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53841 tailBranch54737

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54739 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54290 tailBranch54738

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 73946059550)`. -/
def tailBranch54740 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 73946059550) tailBranch54515 tailBranch54739

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110572313052)`. -/
def tailBranch54741 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110572313052) tailBranch54740 tailBranch54628

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33443418484)`. -/
def tailBranch54749 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33443418484) (Tr.node (17179869184, 31054957617) (Tr.node (17179869184,
    30141753093) (Tr.node (17179869184, 29593907196) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29794235046) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30410449608) (Tr.node (17179869184, 29629932838) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30008777451) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552723932) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41409190848)`. -/
def tailBranch54750 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41409190848) tailBranch54749 tailBranch51165

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54751 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54750 tailBranch52958

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54752 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53855 tailBranch54751

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 67016459577)`. -/
def tailBranch54753 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 67016459577) tailBranch54304 tailBranch54752

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54754 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54753 tailBranch54529

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54755 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54642 tailBranch54754

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33434520781)`. -/
def tailBranch54763 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33434520781) (Tr.node (17179869184, 31054883608) (Tr.node (17179869184,
    30141750769) (Tr.node (17179869184, 29593839513) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29793741214) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30406929435) (Tr.node (17179869184, 29629712279) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30008401704) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552715034) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41393576131)`. -/
def tailBranch54764 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41393576131) tailBranch54763 tailBranch51179

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54765 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54764 tailBranch52972

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54766 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53869 tailBranch54765

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60507100976)`. -/
def tailBranch54767 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60507100976) tailBranch54318 tailBranch54766

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54768 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54767 tailBranch54543

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54769 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54656 tailBranch54768

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54770 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54713 tailBranch54769

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33430401233)`. -/
def tailBranch54777 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33430401233) (Tr.node (17179869184, 31054582889) (Tr.node (17179869184,
    30141749064) (Tr.node (17179869184, 29593786704) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29793247549) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30403411732) (Tr.node (17179869184, 29629455388) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30008099300) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552710269) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41324686109)`. -/
def tailBranch54778 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41324686109) tailBranch54777 tailBranch51193

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54779 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54778 tailBranch52986

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54780 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53883 tailBranch54779

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60500995781)`. -/
def tailBranch54781 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60500995781) tailBranch54332 tailBranch54780

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54782 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54781 tailBranch54557

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54783 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54670 tailBranch54782

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(274877906944, 444918075802)`. -/
def tailBranch54784 : Tr (ℕ × ℕ) :=
  Tr.node (274877906944, 444918075802) tailBranch54727 tailBranch54783

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33429232313)`. -/
def tailBranch54791 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33429232313) (Tr.node (17179869184, 31053903738) (Tr.node (17179869184,
    30141731983) (Tr.node (17179869184, 29593746921) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29792818300) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30400407609) (Tr.node (17179869184, 29629198572) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30007797020) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552701375) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41166203321)`. -/
def tailBranch54792 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41166203321) tailBranch54791 tailBranch51207

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54793 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54792 tailBranch53000

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54794 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53897 tailBranch54793

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60495220763)`. -/
def tailBranch54795 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60495220763) tailBranch54346 tailBranch54794

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54796 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54795 tailBranch54571

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54797 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54684 tailBranch54796

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(137438953472, 152299416690)`. -/
def tailBranch54798 : Tr (ℕ × ℕ) :=
  Tr.node (137438953472, 152299416690) tailBranch54741 tailBranch54797

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(549755813888, 1483286220167)`. -/
def tailBranch54799 : Tr (ℕ × ℕ) :=
  Tr.node (549755813888, 1483286220167) tailBranch54798 tailBranch54770

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33425142671)`. -/
def tailBranch54805 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33425142671) (Tr.node (17179869184, 31053603345) (Tr.node (17179869184,
    30141683581) (Tr.node (17179869184, 29593707148) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29792324990) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30397875926) (Tr.node (17179869184, 29628941829) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30007421796) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552696612) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41008795001)`. -/
def tailBranch54806 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41008795001) tailBranch54805 tailBranch51221

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54807 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54806 tailBranch53014

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54808 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53911 tailBranch54807

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 56655513447)`. -/
def tailBranch54809 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 56655513447) tailBranch54360 tailBranch54808

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54810 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54809 tailBranch54585

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 188312024189)`. -/
def tailBranch54811 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 188312024189) tailBranch54698 tailBranch54810

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54812 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54811 tailBranch54755

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54813 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54784 tailBranch54812

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54814 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54799 tailBranch54813

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33421063140)`. -/
def tailBranch54819 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33421063140) (Tr.node (17179869184, 31053303281) (Tr.node (17179869184,
    30141635204) (Tr.node (17179869184, 29593667385) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29791831847) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30395346015) (Tr.node (17179869184, 29628685161) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30007046724) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552691850) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33416993669)`. -/
def tailBranch54833 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33416993669) (Tr.node (17179869184, 31052627338) (Tr.node (17179869184,
    30141539662) (Tr.node (17179869184, 29593614640) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29791402990) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30393246985) (Tr.node (17179869184, 29628464878) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30006744757) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552689937) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33415821275)`. -/
def tailBranch54847 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33415821275) (Tr.node (17179869184, 31051952131) (Tr.node (17179869184,
    30141381134) (Tr.node (17179869184, 29593547091) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29791033894) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30390720925) (Tr.node (17179869184, 29628278184) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30006370022) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552689596) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33411780977)`. -/
def tailBranch54861 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33411780977) (Tr.node (17179869184, 31051652392) (Tr.node (17179869184,
    30141143846) (Tr.node (17179869184, 29593494369) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29790605347) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30388196630) (Tr.node (17179869184, 29628091543) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30006068273) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552687684) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33407750569)`. -/
def tailBranch54875 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33407750569) (Tr.node (17179869184, 31051352979) (Tr.node (17179869184,
    30140906680) (Tr.node (17179869184, 29593441660) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29790176944) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30385674096) (Tr.node (17179869184, 29627904955) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30005766647) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552685773) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33406576970)`. -/
def tailBranch54889 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33406576970) (Tr.node (17179869184, 31050680944) (Tr.node (17179869184,
    30140575131) (Tr.node (17179869184, 29593388964) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29789684743) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30383580070) (Tr.node (17179869184, 29627718421) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30005465144) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552681020) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33406550215)`. -/
def tailBranch54903 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33406550215) (Tr.node (17179869184, 31049488970) (Tr.node (17179869184,
    30140338164) (Tr.node (17179869184, 29593349243) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29789192708) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30381874177) (Tr.node (17179869184, 29627498495) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30005228577) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552672155) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33405387139)`. -/
def tailBranch54917 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33405387139) (Tr.node (17179869184, 31047630696) (Tr.node (17179869184,
    30140179861) (Tr.node (17179869184, 29593296577) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29788632541) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30380516212) (Tr.node (17179869184, 29627278632) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30004927347) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552657908) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33404226882)`. -/
def tailBranch54931 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33404226882) (Tr.node (17179869184, 31045774432) (Tr.node (17179869184,
    30140021639) (Tr.node (17179869184, 29593243925) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29788072563) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30379159191) (Tr.node (17179869184, 29627058832) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30004626239) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552643664) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33400289430)`. -/
def tailBranch54945 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33400289430) (Tr.node (17179869184, 31043920174) (Tr.node (17179869184,
    30139926151) (Tr.node (17179869184, 29593204227) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29787580979) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30377457368) (Tr.node (17179869184, 29626872485) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30004389911) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552629424) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33396361476)`. -/
def tailBranch54959 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33396361476) (Tr.node (17179869184, 31041257871) (Tr.node (17179869184,
    30139830712) (Tr.node (17179869184, 29593175653) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29787153296) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30375372311) (Tr.node (17179869184, 29626652821) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30004210483) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552620563) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33388058916)`. -/
def tailBranch54973 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33388058916) (Tr.node (17179869184, 31038598438) (Tr.node (17179869184,
    30139782166) (Tr.node (17179869184, 29593135978) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29786725756) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30373672598) (Tr.node (17179869184, 29626397124) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30004080093) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552615811) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33379776290)`. -/
def tailBranch54987 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33379776290) (Tr.node (17179869184, 31035941870) (Tr.node (17179869184,
    30139733645) (Tr.node (17179869184, 29593096313) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29786298360) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30371974066) (Tr.node (17179869184, 29626141500) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30003949757) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552611059) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33365563958)`. -/
def tailBranch55001 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33365563958) (Tr.node (17179869184, 31034093219) (Tr.node (17179869184,
    30139685149) (Tr.node (17179869184, 29593043743) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29785930301) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30369893907) (Tr.node (17179869184, 29625847152) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30003770590) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552602206) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33357308624)`. -/
def tailBranch55015 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33357308624) (Tr.node (17179869184, 31031443303) (Tr.node (17179869184,
    30139589989) (Tr.node (17179869184, 29593004095) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29785617109) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30368197478) (Tr.node (17179869184, 29625591664) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30003591495) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552587990) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33353385190)`. -/
def tailBranch55029 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33353385190) (Tr.node (17179869184, 31028796232) (Tr.node (17179869184,
    30139541523) (Tr.node (17179869184, 29592951555) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29785304023) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30366845237) (Tr.node (17179869184, 29625372265) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30003355914) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552579140) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33349471087)`. -/
def tailBranch55043 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33349471087) (Tr.node (17179869184, 31026152000) (Tr.node (17179869184,
    30139493081) (Tr.node (17179869184, 29592899029) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29784991042) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30365493933) (Tr.node (17179869184, 29625152929) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30003120427) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552570292) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33348275632)`. -/
def tailBranch55057 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33348275632) (Tr.node (17179869184, 31022569011) (Tr.node (17179869184,
    30139398123) (Tr.node (17179869184, 29592846515) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29784728405) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30364143563) (Tr.node (17179869184, 29624897681) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30002941508) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552556087) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33344388300)`. -/
def tailBranch55071 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33344388300) (Tr.node (17179869184, 31017907401) (Tr.node (17179869184,
    30139349711) (Tr.node (17179869184, 29592806898) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29784511670) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30363097187) (Tr.node (17179869184, 29624603824) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30002811361) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552541886) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33340510147)`. -/
def tailBranch55085 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33340510147) (Tr.node (17179869184, 31014330992) (Tr.node (17179869184,
    30139254877) (Tr.node (17179869184, 29592754414) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29784336407) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30362315753) (Tr.node (17179869184, 29624348712) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30002722211) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552521072) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33336641130)`. -/
def tailBranch55099 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33336641130) (Tr.node (17179869184, 31010758401) (Tr.node (17179869184,
    30139160091) (Tr.node (17179869184, 29592701943) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29784161202) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30361534858) (Tr.node (17179869184, 29624093673) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30002633097) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552500263) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33332781206)`. -/
def tailBranch55113 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33332781206) (Tr.node (17179869184, 31008123646) (Tr.node (17179869184,
    30139003561) (Tr.node (17179869184, 29592662349) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783944715) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30360754502) (Tr.node (17179869184, 29623800090) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30002503144) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552471589) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33331581828)`. -/
def tailBranch55127 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33331581828) (Tr.node (17179869184, 31006282673) (Tr.node (17179869184,
    30138847110) (Tr.node (17179869184, 29592609908) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783769614) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30359974684) (Tr.node (17179869184, 29623465278) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30002414087) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552450788) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33327747910)`. -/
def tailBranch55141 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33327747910) (Tr.node (17179869184, 31003654443) (Tr.node (17179869184,
    30138613678) (Tr.node (17179869184, 29592542825) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783631490) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30359420019) (Tr.node (17179869184, 29623171852) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30002325067) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552422128) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33323922939)`. -/
def tailBranch55155 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33323922939) (Tr.node (17179869184, 31001029008) (Tr.node (17179869184,
    30138380364) (Tr.node (17179869184, 29592475759) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783493413) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30358865737) (Tr.node (17179869184, 29622878510) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30002236082) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552393475) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33322723151)`. -/
def tailBranch55169 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33322723151) (Tr.node (17179869184, 30999192376) (Tr.node (17179869184,
    30138224082) (Tr.node (17179869184, 29592392268) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783355382) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30358497872) (Tr.node (17179869184, 29622585251) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30002106393) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552364829) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33322666058)`. -/
def tailBranch55183 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33322666058) (Tr.node (17179869184, 30998002771) (Tr.node (17179869184,
    30137991048) (Tr.node (17179869184, 29592308797) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783249885) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30357944493) (Tr.node (17179869184, 29622330585) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30002017465) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552327080) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33322289677)`. -/
def tailBranch55197 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33322289677) (Tr.node (17179869184, 30996170789) (Tr.node (17179869184,
    30137666084) (Tr.node (17179869184, 29592207123) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783172539) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30357577019) (Tr.node (17179869184, 29622037505) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001961608) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552289340) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33321914165)`. -/
def tailBranch55211 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33321914165) (Tr.node (17179869184, 30994340747) (Tr.node (17179869184,
    30137341284) (Tr.node (17179869184, 29592105474) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783095219) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30357209797) (Tr.node (17179869184, 29621744509) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001905773) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552251608) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33319787380)`. -/
def tailBranch55225 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33319787380) (Tr.node (17179869184, 30992512641) (Tr.node (17179869184,
    30136909534) (Tr.node (17179869184, 29591983848) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29783041659) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30356657837) (Tr.node (17179869184, 29621410451) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001875317) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552222981) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33314497303)`. -/
def tailBranch55239 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33314497303) (Tr.node (17179869184, 30991326247) (Tr.node (17179869184,
    30136585013) (Tr.node (17179869184, 29591862252) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782964399) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30356106255) (Tr.node (17179869184, 29621032663) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001819539) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552202200) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33304651422)`. -/
def tailBranch55253 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33304651422) (Tr.node (17179869184, 30990642460) (Tr.node (17179869184,
    30136260658) (Tr.node (17179869184, 29591718910) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782910869) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30355739560) (Tr.node (17179869184, 29620698782) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001789100) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552188009) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33294828098)`. -/
def tailBranch55267 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33294828098) (Tr.node (17179869184, 30989959394) (Tr.node (17179869184,
    30135936467) (Tr.node (17179869184, 29591575604) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782857356) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30355373117) (Tr.node (17179869184, 29620364997) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001758672) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552173821) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33289556689)`. -/
def tailBranch55281 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33289556689) (Tr.node (17179869184, 30988777947) (Tr.node (17179869184,
    30135703961) (Tr.node (17179869184, 29591408789) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782803861) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30354822945) (Tr.node (17179869184, 29620031307) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001702985) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552164966) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33279790070)`. -/
def tailBranch55295 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33279790070) (Tr.node (17179869184, 30987597742) (Tr.node (17179869184,
    30135380149) (Tr.node (17179869184, 29591265548) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782769718) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30354456890) (Tr.node (17179869184, 29619697712) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001614491) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552160191) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33264182941)`. -/
def tailBranch55309 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33264182941) (Tr.node (17179869184, 30985786349) (Tr.node (17179869184,
    30135056500) (Tr.node (17179869184, 29591122343) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782716266) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30354237396) (Tr.node (17179869184, 29619405221) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001558837) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552158245) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33248611244)`. -/
def tailBranch55323 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33248611244) (Tr.node (17179869184, 30983976858) (Tr.node (17179869184,
    30134733015) (Tr.node (17179869184, 29590979174) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782662831) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30354018052) (Tr.node (17179869184, 29619112813) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001503205) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552156299) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33233074816)`. -/
def tailBranch55337 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33233074816) (Tr.node (17179869184, 30982799184) (Tr.node (17179869184,
    30134303473) (Tr.node (17179869184, 29590836041) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782585812) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30353652971) (Tr.node (17179869184, 29618779527) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001472796) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552155933) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33210438793)`. -/
def tailBranch55351 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33210438793) (Tr.node (17179869184, 30981622743) (Tr.node (17179869184,
    30133980265) (Tr.node (17179869184, 29590714645) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782480927) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30353105501) (Tr.node (17179869184, 29618487274) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001460038) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552155899) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33179412200)`. -/
def tailBranch55365 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33179412200) (Tr.node (17179869184, 30979820390) (Tr.node (17179869184,
    30133748211) (Tr.node (17179869184, 29590571588) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782403950) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30352558404) (Tr.node (17179869184, 29618233339) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001457379) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552155533) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33148455408)`. -/
def tailBranch55379 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33148455408) (Tr.node (17179869184, 30978019920) (Tr.node (17179869184,
    30133516274) (Tr.node (17179869184, 29590428567) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782326999) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30352011679) (Tr.node (17179869184, 29617979476) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001454721) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552155167) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33125937026)`. -/
def tailBranch55393 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33125937026) (Tr.node (17179869184, 30976845997) (Tr.node (17179869184,
    30133193654) (Tr.node (17179869184, 29590262130) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782273618) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30351246686) (Tr.node (17179869184, 29617761200) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001452064) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552155133) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33110488313)`. -/
def tailBranch55407 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33110488313) (Tr.node (17179869184, 30975050005) (Tr.node (17179869184,
    30132765539) (Tr.node (17179869184, 29590119174) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782220255) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30350482212) (Tr.node (17179869184, 29617507492) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001439343) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552154768) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33100758570)`. -/
def tailBranch55421 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33100758570) (Tr.node (17179869184, 30972501897) (Tr.node (17179869184,
    30132217157) (Tr.node (17179869184, 29589997904) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782186140) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30349936330) (Tr.node (17179869184, 29617253857) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001436685) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552152829) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33091050522)`. -/
def tailBranch55435 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33091050522) (Tr.node (17179869184, 30969956441) (Tr.node (17179869184,
    30131669052) (Tr.node (17179869184, 29589876663) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782152037) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30349390819) (Tr.node (17179869184, 29617000293) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001434029) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552150890) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33075732997)`. -/
def tailBranch55449 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33075732997) (Tr.node (17179869184, 30967413633) (Tr.node (17179869184,
    30130986095) (Tr.node (17179869184, 29589775305) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782098741) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30348628223) (Tr.node (17179869184, 29616708699) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001433937) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552148952) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33060449472)`. -/
def tailBranch55463 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33060449472) (Tr.node (17179869184, 30965622966) (Tr.node (17179869184,
    30130438478) (Tr.node (17179869184, 29589692043) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782064654) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30348083317) (Tr.node (17179869184, 29616455269) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001428937) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552148586) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33050783892)`. -/
def tailBranch55477 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33050783892) (Tr.node (17179869184, 30963834157) (Tr.node (17179869184,
    30130011155) (Tr.node (17179869184, 29589590741) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29782011401) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30347538780) (Tr.node (17179869184, 29616163853) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001423939) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552146650) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33041139671)`. -/
def tailBranch55491 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33041139671) (Tr.node (17179869184, 30962047202) (Tr.node (17179869184,
    30129584048) (Tr.node (17179869184, 29589489463) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781958165) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30346994612) (Tr.node (17179869184, 29615872519) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001418944) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552144714) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33035797925)`. -/
def tailBranch55505 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33035797925) (Tr.node (17179869184, 30959517453) (Tr.node (17179869184,
    30129157155) (Tr.node (17179869184, 29589406255) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781924101) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30346234557) (Tr.node (17179869184, 29615581267) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001401610) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552139971) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33033486242)`. -/
def tailBranch55519 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33033486242) (Tr.node (17179869184, 30956118072) (Tr.node (17179869184,
    30128835356) (Tr.node (17179869184, 29589305032) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781870908) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30345222996) (Tr.node (17179869184, 29615328093) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001384283) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552135230) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33028175929)`. -/
def tailBranch55533 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33028175929) (Tr.node (17179869184, 30953592718) (Tr.node (17179869184,
    30128408948) (Tr.node (17179869184, 29589221860) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781817732) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30344463811) (Tr.node (17179869184, 29615110311) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001379286) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552126451) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33022877248)`. -/
def tailBranch55547 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33022877248) (Tr.node (17179869184, 30951069972) (Tr.node (17179869184,
    30127982754) (Tr.node (17179869184, 29589138709) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781764574) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30343705138) (Tr.node (17179869184, 29614892590) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001374291) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552117674) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33013391592)`. -/
def tailBranch55561 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33013391592) (Tr.node (17179869184, 30949288737) (Tr.node (17179869184,
    30127661341) (Tr.node (17179869184, 29589055579) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781730539) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30343162139) (Tr.node (17179869184, 29614707561) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001374195) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552112935) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33008108202)`. -/
def tailBranch55575 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33008108202) (Tr.node (17179869184, 30948119170) (Tr.node (17179869184,
    30127235631) (Tr.node (17179869184, 29588954470) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781677423) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30342404646) (Tr.node (17179869184, 29614552550) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001371594) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552108196) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33002836309)`. -/
def tailBranch55589 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33002836309) (Tr.node (17179869184, 30947432225) (Tr.node (17179869184,
    30126691119) (Tr.node (17179869184, 29588871377) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781601014) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30341862246) (Tr.node (17179869184, 29614424888) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001371498) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552106259) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32997575865)`. -/
def tailBranch55603 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32997575865) (Tr.node (17179869184, 30946745985) (Tr.node (17179869184,
    30126146880) (Tr.node (17179869184, 29588788303) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781524632) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30341320212) (Tr.node (17179869184, 29614297261) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001371403) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552104322) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32988203348)`. -/
def tailBranch55617 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32988203348) (Tr.node (17179869184, 30945581141) (Tr.node (17179869184,
    30125721697) (Tr.node (17179869184, 29588721463) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781420772) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30340778542) (Tr.node (17179869184, 29614194303) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001366435) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552102386) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32982958025)`. -/
def tailBranch55631 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32982958025) (Tr.node (17179869184, 30943813175) (Tr.node (17179869184,
    30125296727) (Tr.node (17179869184, 29588654640) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781344431) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30340023557) (Tr.node (17179869184, 29614066756) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001366339) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552097654) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32973636069)`. -/
def tailBranch55645 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32973636069) (Tr.node (17179869184, 30942047022) (Tr.node (17179869184,
    30124975939) (Tr.node (17179869184, 29588571637) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781240650) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30339482484) (Tr.node (17179869184, 29613963850) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001366243) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552095718) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32964334182)`. -/
def tailBranch55659 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32964334182) (Tr.node (17179869184, 30940282677) (Tr.node (17179869184,
    30124655312) (Tr.node (17179869184, 29588488654) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781136903) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30338941774) (Tr.node (17179869184, 29613860974) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001366147) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552093783) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32949840297)`. -/
def tailBranch55673 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32949840297) (Tr.node (17179869184, 30939120941) (Tr.node (17179869184,
    30124424072) (Tr.node (17179869184, 29588387758) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29781033190) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30338578984) (Tr.node (17179869184, 29613758126) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001361198) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552089055) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32940568365)`. -/
def tailBranch55687 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32940568365) (Tr.node (17179869184, 30938435519) (Tr.node (17179869184,
    30124103813) (Tr.node (17179869184, 29588286886) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780897898) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30338358564) (Tr.node (17179869184, 29613677241) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001361101) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552087120) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32926148803)`. -/
def tailBranch55701 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32926148803) (Tr.node (17179869184, 30937276704) (Tr.node (17179869184,
    30123872763) (Tr.node (17179869184, 29588166372) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780794244) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30338245105) (Tr.node (17179869184, 29613615675) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001356159) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552085186) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32911760019)`. -/
def tailBranch55715 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32911760019) (Tr.node (17179869184, 30936119070) (Tr.node (17179869184,
    30123641829) (Tr.node (17179869184, 29588045887) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780690624) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30338131722) (Tr.node (17179869184, 29613554125) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001351219) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552083251) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32902527804)`. -/
def tailBranch55729 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32902527804) (Tr.node (17179869184, 30934962616) (Tr.node (17179869184,
    30123322145) (Tr.node (17179869184, 29587904035) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780614401) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30338089950) (Tr.node (17179869184, 29613509245) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001334141) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552078530) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32888212262)`. -/
def tailBranch55743 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32888212262) (Tr.node (17179869184, 30933213076) (Tr.node (17179869184,
    30123091400) (Tr.node (17179869184, 29587783605) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780561363) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30338048207) (Tr.node (17179869184, 29613447735) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001297647) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552069802) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32879009580)`. -/
def tailBranch55757 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32879009580) (Tr.node (17179869184, 30932058432) (Tr.node (17179869184,
    30122860770) (Tr.node (17179869184, 29587682835) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780527306) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30338042982) (Tr.node (17179869184, 29613366994) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001234477) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552055845) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32869826376)`. -/
def tailBranch55771 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32869826376) (Tr.node (17179869184, 30930904961) (Tr.node (17179869184,
    30122630255) (Tr.node (17179869184, 29587582090) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780493261) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30338037761) (Tr.node (17179869184, 29613286275) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001171332) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552041892) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32864600940)`. -/
def tailBranch55785 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32864600940) (Tr.node (17179869184, 30929162073) (Tr.node (17179869184,
    30122399855) (Tr.node (17179869184, 29587461759) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780459226) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337996173) (Tr.node (17179869184, 29613183738) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001134863) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552033167) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32855465888)`. -/
def tailBranch55799 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32855465888) (Tr.node (17179869184, 30928010403) (Tr.node (17179869184,
    30122081156) (Tr.node (17179869184, 29587361058) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780406279) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337990946) (Tr.node (17179869184, 29613081230) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001117781) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552019221) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32846350048)`. -/
def tailBranch55813 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32846350048) (Tr.node (17179869184, 30927327082) (Tr.node (17179869184,
    30121850944) (Tr.node (17179869184, 29587260383) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780372261) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337987445) (Tr.node (17179869184, 29613000568) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001100706) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552010498) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32837253338)`. -/
def tailBranch55827 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32837253338) (Tr.node (17179869184, 30926644452) (Tr.node (17179869184,
    30121620847) (Tr.node (17179869184, 29587159732) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780338255) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337983948) (Tr.node (17179869184, 29612919929) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001083638) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552001778) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32828175679)`. -/
def tailBranch55841 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32828175679) (Tr.node (17179869184, 30925497339) (Tr.node (17179869184,
    30121464742) (Tr.node (17179869184, 29587076940) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780285374) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337978756) (Tr.node (17179869184, 29612839312) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001066576) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551997058) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32822976804)`. -/
def tailBranch55855 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32822976804) (Tr.node (17179869184, 30924351384) (Tr.node (17179869184,
    30121368268) (Tr.node (17179869184, 29586976343) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780232510) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337937520) (Tr.node (17179869184, 29612758718) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001061605) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551995119) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32813946156)`. -/
def tailBranch55869 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32813946156) (Tr.node (17179869184, 30923670003) (Tr.node (17179869184,
    30121317107) (Tr.node (17179869184, 29586893587) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780198526) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337896311) (Tr.node (17179869184, 29612656380) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001056636) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551993180) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32804934303)`. -/
def tailBranch55883 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32804934303) (Tr.node (17179869184, 30922989309) (Tr.node (17179869184,
    30121265972) (Tr.node (17179869184, 29586810852) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780164553) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337855129) (Tr.node (17179869184, 29612554071) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001051669) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551991242) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32799754090)`. -/
def tailBranch55897 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32799754090) (Tr.node (17179869184, 30921847866) (Tr.node (17179869184,
    30121245847) (Tr.node (17179869184, 29586710338) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780111755) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337849914) (Tr.node (17179869184, 29612473534) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001046704) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551990866) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32797342132)`. -/
def tailBranch55911 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32797342132) (Tr.node (17179869184, 30921168136) (Tr.node (17179869184,
    30121194781) (Tr.node (17179869184, 29586590329) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780058975) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337846512) (Tr.node (17179869184, 29612371289) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001029700) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551990839) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32792190115)`. -/
def tailBranch55925 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32792190115) (Tr.node (17179869184, 30920029508) (Tr.node (17179869184,
    30121098675) (Tr.node (17179869184, 29586470349) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29780025025) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337841316) (Tr.node (17179869184, 29612269073) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001024736) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551989947) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32787048732)`. -/
def tailBranch55939 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32787048732) (Tr.node (17179869184, 30918892023) (Tr.node (17179869184,
    30121002617) (Tr.node (17179869184, 29586350399) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779991086) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337836124) (Tr.node (17179869184, 29612166885) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001019773) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551989055) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32784642515)`. -/
def tailBranch55953 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32784642515) (Tr.node (17179869184, 30918213536) (Tr.node (17179869184,
    30120847523) (Tr.node (17179869184, 29586249970) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779971822) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337795254) (Tr.node (17179869184, 29612086421) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30001002803) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551988163) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32782241245)`. -/
def tailBranch55967 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32782241245) (Tr.node (17179869184, 30917078845) (Tr.node (17179869184,
    30120751535) (Tr.node (17179869184, 29586167324) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779963100) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337790056) (Tr.node (17179869184, 29612025078) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000997841) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551988135) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32777144720)`. -/
def tailBranch55981 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32777144720) (Tr.node (17179869184, 30915945290) (Tr.node (17179869184,
    30120655593) (Tr.node (17179869184, 29586066949) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779960794) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337786715) (Tr.node (17179869184, 29611980257) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000992881) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551987762) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32772058629)`. -/
def tailBranch55995 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32772058629) (Tr.node (17179869184, 30914812869) (Tr.node (17179869184,
    30120559699) (Tr.node (17179869184, 29585966600) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779958489) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337783376) (Tr.node (17179869184, 29611935448) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000987923) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551987388) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32769663118)`. -/
def tailBranch56009 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32769663118) (Tr.node (17179869184, 30914135901) (Tr.node (17179869184,
    30120463852) (Tr.node (17179869184, 29585846822) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779949781) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337778214) (Tr.node (17179869184, 29611874166) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000970997) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551985461) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32767272492)`. -/
def tailBranch56023 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32767272492) (Tr.node (17179869184, 30913797305) (Tr.node (17179869184,
    30120309272) (Tr.node (17179869184, 29585746517) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779941076) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337737686) (Tr.node (17179869184, 29611829379) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000954078) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551985088) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32762230327)`. -/
def tailBranch56037 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32762230327) (Tr.node (17179869184, 30913122080) (Tr.node (17179869184,
    30120213494) (Tr.node (17179869184, 29585646237) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779932374) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337732518) (Tr.node (17179869184, 29611768136) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000949119) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551983162) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32757198399)`. -/
def tailBranch56051 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32757198399) (Tr.node (17179869184, 30912447528) (Tr.node (17179869184,
    30120117763) (Tr.node (17179869184, 29585545981) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779923675) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337727353) (Tr.node (17179869184, 29611706911) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000944162) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551981237) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32754813550)`. -/
def tailBranch56065 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32754813550) (Tr.node (17179869184, 30912109387) (Tr.node (17179869184,
    30120066750) (Tr.node (17179869184, 29585445750) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779921368) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337686974) (Tr.node (17179869184, 29611662153) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000939207) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551980864) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32749808279)`. -/
def tailBranch56079 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32749808279) (Tr.node (17179869184, 30911436565) (Tr.node (17179869184,
    30119971140) (Tr.node (17179869184, 29585363232) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779912677) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337578168) (Tr.node (17179869184, 29611600967) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000939090) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551980490) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32744813111)`. -/
def tailBranch56093 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32744813111) (Tr.node (17179869184, 30910316054) (Tr.node (17179869184,
    30119817101) (Tr.node (17179869184, 29585263055) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779893526) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337469435) (Tr.node (17179869184, 29611556229) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000936724) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551978567) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32739828003)`. -/
def tailBranch56107 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32739828003) (Tr.node (17179869184, 30909196653) (Tr.node (17179869184,
    30119663138) (Tr.node (17179869184, 29585162902) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779874381) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337360772) (Tr.node (17179869184, 29611511504) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000934360) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551976645) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32737449453)`. -/
def tailBranch56121 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32737449453) (Tr.node (17179869184, 30908525056) (Tr.node (17179869184,
    30119437033) (Tr.node (17179869184, 29585043398) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779865693) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337252182) (Tr.node (17179869184, 29611450379) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000934243) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551976271) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32732490496)`. -/
def tailBranch56135 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32732490496) (Tr.node (17179869184, 30908186943) (Tr.node (17179869184,
    30119211040) (Tr.node (17179869184, 29584902846) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779846565) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30337042517) (Tr.node (17179869184, 29611405675) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000931883) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551976244) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32724029700)`. -/
def tailBranch56149 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32724029700) (Tr.node (17179869184, 30907517058) (Tr.node (17179869184,
    30119057240) (Tr.node (17179869184, 29584783396) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779812939) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30336934013) (Tr.node (17179869184, 29611374821) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000929524) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551975364) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32715585808)`. -/
def tailBranch56163 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32715585808) (Tr.node (17179869184, 30906847835) (Tr.node (17179869184,
    30118903515) (Tr.node (17179869184, 29584663975) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779779324) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30336825581) (Tr.node (17179869184, 29611343975) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000927165) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551974485) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32710644406)`. -/
def tailBranch56177 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32710644406) (Tr.node (17179869184, 30906510179) (Tr.node (17179869184,
    30118808031) (Tr.node (17179869184, 29584523537) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779727176) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30336717219) (Tr.node (17179869184, 29611313137) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000915537) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551974458) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32708264387)`. -/
def tailBranch56191 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32708264387) (Tr.node (17179869184, 30906172856) (Tr.node (17179869184,
    30118654489) (Tr.node (17179869184, 29584383133) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779693577) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30336676774) (Tr.node (17179869184, 29611268496) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000903914) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551974431) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32703348586)`. -/
def tailBranch56205 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32703348586) (Tr.node (17179869184, 30906054084) (Tr.node (17179869184,
    30118559074) (Tr.node (17179869184, 29584263790) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779674460) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30336568609) (Tr.node (17179869184, 29611223867) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000876026) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551974404) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32698442530)`. -/
def tailBranch56219 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32698442530) (Tr.node (17179869184, 30905935429) (Tr.node (17179869184,
    30118463705) (Tr.node (17179869184, 29584144476) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779655349) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30336460515) (Tr.node (17179869184, 29611179250) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000848148) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551974378) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32696068409)`. -/
def tailBranch56233 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32696068409) (Tr.node (17179869184, 30905816890) (Tr.node (17179869184,
    30118310452) (Tr.node (17179869184, 29584004186) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779646651) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30336252346) (Tr.node (17179869184, 29611134646) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000797040) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551973500) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32691187588)`. -/
def tailBranch56247 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32691187588) (Tr.node (17179869184, 30905481696) (Tr.node (17179869184,
    30118085729) (Tr.node (17179869184, 29583841234) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779644317) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30336044312) (Tr.node (17179869184, 29611073729) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000769177) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551970578) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32686316385)`. -/
def tailBranch56261 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32686316385) (Tr.node (17179869184, 30905363231) (Tr.node (17179869184,
    30117861116) (Tr.node (17179869184, 29583653936) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779635627) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30335936321) (Tr.node (17179869184, 29610993975) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000718119) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551969701) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32681454761)`. -/
def tailBranch56275 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32681454761) (Tr.node (17179869184, 30905244883) (Tr.node (17179869184,
    30117636612) (Tr.node (17179869184, 29583466683) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779626940) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30335828400) (Tr.node (17179869184, 29610914243) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000667081) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551968824) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32673236257)`. -/
def tailBranch56289 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32673236257) (Tr.node (17179869184, 30905232772) (Tr.node (17179869184,
    30117327263) (Tr.node (17179869184, 29583253417) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779618256) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30335787871) (Tr.node (17179869184, 29610853367) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000585930) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551968797) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32668387953)`. -/
def tailBranch56303 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32668387953) (Tr.node (17179869184, 30905217529) (Tr.node (17179869184,
    30116919601) (Tr.node (17179869184, 29583012459) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29779599207) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30335782352) (Tr.node (17179869184, 29610792509) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30000534921) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551968770) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56317 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32666017655) (Tr.node (17179869184, 30335741910) (Tr.node
    (17179869184, 29610747950) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000507074) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551967894) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30905090426) (Tr.node (17179869184, 29779590526) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30116400198) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29582771559) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56331 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32663651982) (Tr.node (17179869184, 30335701493) (Tr.node
    (17179869184, 29610703404) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000479238) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551967018) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30904963446) (Tr.node (17179869184, 29779581848) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30115881048) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29582530719) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56345 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32661290916) (Tr.node (17179869184, 30335594194) (Tr.node
    (17179869184, 29610672607) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000467585) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551964105) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30904836590) (Tr.node (17179869184, 29779579509) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30115236893) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29582317641) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56359 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660515291) (Tr.node (17179869184, 30335388143) (Tr.node
    (17179869184, 29610653024) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000465174) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551963229) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30904709858) (Tr.node (17179869184, 29779570839) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30114593052) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29582076925) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56373 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660463599) (Tr.node (17179869184, 30335182226) (Tr.node
    (17179869184, 29610622247) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000465080) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551963202) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30904694465) (Tr.node (17179869184, 29779562172) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30113811014) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29581806901) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56387 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660412007) (Tr.node (17179869184, 30334976442) (Tr.node
    (17179869184, 29610591480) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000464986) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551963175) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30904679087) (Tr.node (17179869184, 29779553508) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30113029358) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29581536943) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56401 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660234107) (Tr.node (17179869184, 30334640521) (Tr.node
    (17179869184, 29610547016) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000464892) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551962300) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30904663725) (Tr.node (17179869184, 29779551168) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30112386329) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29581296389) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56415 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660183280) (Tr.node (17179869184, 30334434930) (Tr.node
    (17179869184, 29610516262) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000460215) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551962273) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30904537963) (Tr.node (17179869184, 29779548829) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30111868293) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29581026570) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56429 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32660007112) (Tr.node (17179869184, 30334327727) (Tr.node
    (17179869184, 29610485517) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000444079) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551961908) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30904195896) (Tr.node (17179869184, 29779540179) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30111461651) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29580786126) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56443 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32659831283) (Tr.node (17179869184, 30334220593) (Tr.node
    (17179869184, 29610454780) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000427949) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551961543) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30903854160) (Tr.node (17179869184, 29779531532) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30111055207) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29580545741) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56457 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32659781853) (Tr.node (17179869184, 30334179952) (Tr.node
    (17179869184, 29610435216) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000393514) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551961178) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30903191503) (Tr.node (17179869184, 29779512602) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30110648960) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29580333013) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56471 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32659732517) (Tr.node (17179869184, 30334073010) (Tr.node
    (17179869184, 29610424307) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000377391) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551961151) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30902103550) (Tr.node (17179869184, 29779479423) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30110242911) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29580146240) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56485 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32658993817) (Tr.node (17179869184, 30334032388) (Tr.node
    (17179869184, 29610404756) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000342992) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551960280) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30901016647) (Tr.node (17179869184, 29779428037) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30109726360) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29579959512) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56499 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32658256525) (Tr.node (17179869184, 30333991793) (Tr.node
    (17179869184, 29610385211) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000308606) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551959410) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30899930794) (Tr.node (17179869184, 29779376668) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30109210060) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29579772830) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56513 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32657520636) (Tr.node (17179869184, 30333985973) (Tr.node
    (17179869184, 29610374307) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000249144) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551959382) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30899269614) (Tr.node (17179869184, 29779343511) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30108694011) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29579610380) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56527 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32657470058) (Tr.node (17179869184, 30333980156) (Tr.node
    (17179869184, 29610369538) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000189704) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551958512) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30898186309) (Tr.node (17179869184, 29779324588) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30108054550) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29579470468) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56541 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32657305508) (Tr.node (17179869184, 30333977790) (Tr.node
    (17179869184, 29610358642) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000130288) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551958485) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30896578306) (Tr.node (17179869184, 29779305671) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30107538944) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29579308103) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56555 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32657141270) (Tr.node (17179869184, 30333975426) (Tr.node
    (17179869184, 29610347749) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    30000070895) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551958458) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30894971849) (Tr.node (17179869184, 29779286761) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30107023588) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29579145777) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56569 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656977342) (Tr.node (17179869184, 30333945411) (Tr.node
    (17179869184, 29610328244) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29999979706) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551958431) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30893890756) (Tr.node (17179869184, 29779253662) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30106618563) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29578983491) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56583 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656928727) (Tr.node (17179869184, 30333943042) (Tr.node
    (17179869184, 29610297644) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29999849965) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551958403) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30893230619) (Tr.node (17179869184, 29779234760) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30106103762) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29578821244) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56597 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656880203) (Tr.node (17179869184, 30333937305) (Tr.node
    (17179869184, 29610253469) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29999758833) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551957535) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30892887627) (Tr.node (17179869184, 29779226098) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30105699079) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29578681481) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56611 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656831770) (Tr.node (17179869184, 30333931571) (Tr.node
    (17179869184, 29610209306) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29999667737) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551956668) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30892544963) (Tr.node (17179869184, 29779217438) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30105294592) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29578541752) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56625 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656671888) (Tr.node (17179869184, 30333925841) (Tr.node
    (17179869184, 29610178725) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29999538179) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551953787) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30891887422) (Tr.node (17179869184, 29779215067) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30104986810) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29578422811) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56639 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656624145) (Tr.node (17179869184, 30333923502) (Tr.node
    (17179869184, 29610159231) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29999363441) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551952919) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30891545161) (Tr.node (17179869184, 29779215048) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30104679176) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29578283155) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56653 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656465780) (Tr.node (17179869184, 30333893822) (Tr.node
    (17179869184, 29610148335) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29999188770) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551950040) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30891415846) (Tr.node (17179869184, 29779213452) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30104275374) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29578164266) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56667 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32656307711) (Tr.node (17179869184, 30333864161) (Tr.node
    (17179869184, 29610137442) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29999014166) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551947161) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30891286653) (Tr.node (17179869184, 29779211857) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30103871767) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29578045407) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56681 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32655287570) (Tr.node (17179869184, 30333861811) (Tr.node
    (17179869184, 29610126552) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29998884760) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551941102) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30890945871) (Tr.node (17179869184, 29779204767) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30103359151) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29577945626) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56695 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32652662568) (Tr.node (17179869184, 30333832216) (Tr.node
    (17179869184, 29610115665) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29998793767) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551938224) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30890605414) (Tr.node (17179869184, 29779188274) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30102955884) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29577845870) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56709 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32650042432) (Tr.node (17179869184, 30333829860) (Tr.node
    (17179869184, 29610096209) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29998664477) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551935347) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30889954046) (Tr.node (17179869184, 29779158473) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30102552811) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29577727107) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56723 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32647427143) (Tr.node (17179869184, 30333827507) (Tr.node
    (17179869184, 29610076758) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29998535237) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551932470) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30889303298) (Tr.node (17179869184, 29779128683) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30102149931) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29577608372) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56737 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32646407725) (Tr.node (17179869184, 30333821925) (Tr.node
    (17179869184, 29610065876) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29998361064) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551931602) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30888653167) (Tr.node (17179869184, 29779081702) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30101638470) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29577489666) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56751 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32643805683) (Tr.node (17179869184, 30333816347) (Tr.node
    (17179869184, 29610061089) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29998135310) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551931574) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30887594671) (Tr.node (17179869184, 29779013649) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30101005609) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29577389994) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56765 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32638902624) (Tr.node (17179869184, 30333814013) (Tr.node
    (17179869184, 29610059927) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29997961254) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551931219) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30886945432) (Tr.node (17179869184, 29778920646) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30100373053) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29577271350) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56779 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32634008570) (Tr.node (17179869184, 30333811680) (Tr.node
    (17179869184, 29610058766) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29997787264) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551930864) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30886296807) (Tr.node (17179869184, 29778827673) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30099740801) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29577152735) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56793 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32626114751) (Tr.node (17179869184, 30333806136) (Tr.node
    (17179869184, 29610058765) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29997658193) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551930836) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30885956881) (Tr.node (17179869184, 29778734730) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30099230157) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29577013519) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56807 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32614522438) (Tr.node (17179869184, 30333803814) (Tr.node
    (17179869184, 29610058764) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29997484356) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551930482) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30885617277) (Tr.node (17179869184, 29778613007) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30098828046) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29576894957) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56821 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32606651331) (Tr.node (17179869184, 30333774683) (Tr.node
    (17179869184, 29610057466) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29997355368) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551928639) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30885486848) (Tr.node (17179869184, 29778458652) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30098521432) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29576776424) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56835 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32598794574) (Tr.node (17179869184, 30333745571) (Tr.node
    (17179869184, 29610056167) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29997226430) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551926796) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30885356543) (Tr.node (17179869184, 29778304346) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30098214965) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29576657919) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56849 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32590952115) (Tr.node (17179869184, 30333716477) (Tr.node
    (17179869184, 29610051120) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29997097542) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551926442) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30885018383) (Tr.node (17179869184, 29778182721) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097990919) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29576518853) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56863 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32583123902) (Tr.node (17179869184, 30333714139) (Tr.node
    (17179869184, 29610049822) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29997006741) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551924600) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30884680542) (Tr.node (17179869184, 29778089876) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097836351) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29576400401) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56877 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32571665895) (Tr.node (17179869184, 30333711802) (Tr.node
    (17179869184, 29610044779) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29996877967) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551924246) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30884038858) (Tr.node (17179869184, 29778021916) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097738353) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29576300901) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56891 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32560228626) (Tr.node (17179869184, 30333709466) (Tr.node
    (17179869184, 29610039738) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29996749244) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551923891) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30883397777) (Tr.node (17179869184, 29777953977) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097640403) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29576201425) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56905 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32544505313) (Tr.node (17179869184, 30333704065) (Tr.node
    (17179869184, 29610034698) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29996620569) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551922052) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30882357859) (Tr.node (17179869184, 29777861239) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097586114) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29576083069) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56919 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32523834505) (Tr.node (17179869184, 30333701740) (Tr.node
    (17179869184, 29610029660) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29996447414) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551920213) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30880824122) (Tr.node (17179869184, 29777768530) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097488281) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29575983637) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56933 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32508159466) (Tr.node (17179869184, 30333672914) (Tr.node
    (17179869184, 29610024622) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29996223229) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551915733) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30879785734) (Tr.node (17179869184, 29777700642) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097434027) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29575865342) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56947 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32492512595) (Tr.node (17179869184, 30333644106) (Tr.node
    (17179869184, 29610019587) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29995999129) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551911254) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30878748318) (Tr.node (17179869184, 29777632776) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097379798) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29575747076) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56961 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32481142545) (Tr.node (17179869184, 30333559414) (Tr.node
    (17179869184, 29610018287) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29995717511) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551906776) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30877219895) (Tr.node (17179869184, 29777540174) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097356344) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29575647707) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56975 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32469792853) (Tr.node (17179869184, 30333389540) (Tr.node
    (17179869184, 29610016987) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29995371862) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551898506) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30875106814) (Tr.node (17179869184, 29777419018) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097350942) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29575529503) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch56989 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32454246221) (Tr.node (17179869184, 30333105298) (Tr.node
    (17179869184, 29610011958) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29995090436) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551890238) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30872995704) (Tr.node (17179869184, 29777326466) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097327522) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29575430178) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57003 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32438727327) (Tr.node (17179869184, 30332821236) (Tr.node
    (17179869184, 29610006931) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29994809118) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551881971) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30870886563) (Tr.node (17179869184, 29777233944) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097304114) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29575330876) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57017 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32427424472) (Tr.node (17179869184, 30332651557) (Tr.node
    (17179869184, 29609995751) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29994585344) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551868766) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30869362333) (Tr.node (17179869184, 29777166150) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097280716) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29575248797) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57031 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32411968779) (Tr.node (17179869184, 30332367934) (Tr.node
    (17179869184, 29609975999) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29994361656) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551849472) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30867257704) (Tr.node (17179869184, 29777119236) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097226749) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29575149548) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57045 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32400699222) (Tr.node (17179869184, 30332084490) (Tr.node
    (17179869184, 29609964823) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29994080708) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551836271) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30865155031) (Tr.node (17179869184, 29777072336) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097203362) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29575031510) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57059 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32389449628) (Tr.node (17179869184, 30331801223) (Tr.node
    (17179869184, 29609953651) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29993799867) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551823073) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30863054312) (Tr.node (17179869184, 29777025451) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097179986) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29574913500) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57073 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32374091743) (Tr.node (17179869184, 30331631785) (Tr.node
    (17179869184, 29609933920) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29993576394) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551814811) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30861534255) (Tr.node (17179869184, 29776978582) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097126131) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29574795519) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57087 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32354005313) (Tr.node (17179869184, 30331546997) (Tr.node
    (17179869184, 29609903220) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29993295792) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551806551) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30860015607) (Tr.node (17179869184, 29776948718) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30097029304) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29574677566) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57101 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32333954277) (Tr.node (17179869184, 30331517794) (Tr.node
    (17179869184, 29609883498) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29992951614) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551793363) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30858982221) (Tr.node (17179869184, 29776901885) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30096877051) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29574578419) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57115 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32313938511) (Tr.node (17179869184, 30331488609) (Tr.node
    (17179869184, 29609863781) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29992607568) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551780179) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30857949792) (Tr.node (17179869184, 29776855066) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30096724870) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29574479297) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57129 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32298665227) (Tr.node (17179869184, 30331459443) (Tr.node
    (17179869184, 29609852613) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29992327241) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551760926) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30857308183) (Tr.node (17179869184, 29776825222) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30096504910) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29574361438) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57143 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32278728426) (Tr.node (17179869184, 30331456856) (Tr.node
    (17179869184, 29609832910) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29991983484) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551747746) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30856964410) (Tr.node (17179869184, 29776808539) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30096285055) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29574223234) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57157 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32263500940) (Tr.node (17179869184, 30331427752) (Tr.node
    (17179869184, 29609802269) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29991639857) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551739489) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30856620954) (Tr.node (17179869184, 29776778718) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30096065304) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29574063076) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57171 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32248300052) (Tr.node (17179869184, 30331398666) (Tr.node
    (17179869184, 29609771636) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29991296362) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551731235) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30856277815) (Tr.node (17179869184, 29776748907) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095845657) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29573902956) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57185 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32228484883) (Tr.node (17179869184, 30331314555) (Tr.node
    (17179869184, 29609741012) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29991016394) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551718066) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30855639516) (Tr.node (17179869184, 29776702194) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095693720) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29573719288) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57199 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32213329380) (Tr.node (17179869184, 30331146993) (Tr.node
    (17179869184, 29609721322) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29990673186) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551698842) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30854615982) (Tr.node (17179869184, 29776634811) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095597004) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29573535663) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57213 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32198200211) (Tr.node (17179869184, 30330867663) (Tr.node
    (17179869184, 29609710157) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29990260361) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551679622) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30853117635) (Tr.node (17179869184, 29776543002) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095543057) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29573326901) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57227 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32183097286) (Tr.node (17179869184, 30330588507) (Tr.node
    (17179869184, 29609698995) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29989847692) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551660407) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30851620665) (Tr.node (17179869184, 29776451222) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095489135) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29573118188) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57241 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32171990666) (Tr.node (17179869184, 30330169553) (Tr.node
    (17179869184, 29609693951) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29989435181) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551634004) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30850125069) (Tr.node (17179869184, 29776383890) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095465537) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29572882751) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57255 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32160903245) (Tr.node (17179869184, 30329750861) (Tr.node
    (17179869184, 29609688908) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29989092420) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551614795) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30848067728) (Tr.node (17179869184, 29776337214) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095459898) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29572674132) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57269 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32145893210) (Tr.node (17179869184, 30329472071) (Tr.node
    (17179869184, 29609687581) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29988680251) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551595591) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30845360541) (Tr.node (17179869184, 29776269932) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095454261) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29572490699) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57283 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32130909033) (Tr.node (17179869184, 30329193454) (Tr.node
    (17179869184, 29609686255) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29988268238) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551576390) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30842655831) (Tr.node (17179869184, 29776202671) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095448627) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29572307310) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57297 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32111441859) (Tr.node (17179869184, 30328775736) (Tr.node
    (17179869184, 29609686251) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29987780541) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551563234) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30839215049) (Tr.node (17179869184, 29776135432) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095425107) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29572123965) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57311 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32096501904) (Tr.node (17179869184, 30328191071) (Tr.node
    (17179869184, 29609686248) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29987368815) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551554981) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30836514648) (Tr.node (17179869184, 29776043877) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095419473) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29571964153) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57325 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32077109655) (Tr.node (17179869184, 30327411721) (Tr.node
    (17179869184, 29609684924) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29986881518) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551541832) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30833080861) (Tr.node (17179869184, 29775924281) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095395987) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29571804380) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57339 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32057750584) (Tr.node (17179869184, 30326632854) (Tr.node
    (17179869184, 29609683600) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29986394407) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551528686) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30829650206) (Tr.node (17179869184, 29775804723) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095372513) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29571644644) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57353 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32038424577) (Tr.node (17179869184, 30325631950) (Tr.node
    (17179869184, 29609678578) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29985983094) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551520437) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30825401281) (Tr.node (17179869184, 29775713239) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095366875) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29571506796) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57367 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 32014119823) (Tr.node (17179869184, 30324853922) (Tr.node
    (17179869184, 29609667480) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29985641123) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551515947) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30821156224) (Tr.node (17179869184, 29775621784) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095343434) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29571389212) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57381 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31994851574) (Tr.node (17179869184, 30324076376) (Tr.node
    (17179869184, 29609647937) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29985362051) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551507703) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30817733517) (Tr.node (17179869184, 29775502358) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095290047) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29571290275) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57395 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31975616067) (Tr.node (17179869184, 30323299312) (Tr.node
    (17179869184, 29609628399) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29985083085) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551499460) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30814313920) (Tr.node (17179869184, 29775382971) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095236686) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29571191362) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57409 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31951452875) (Tr.node (17179869184, 30322301328) (Tr.node
    (17179869184, 29609617306) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29984804225) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551494972) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30811625680) (Tr.node (17179869184, 29775231929) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095183350) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29571073872) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57423 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31932274605) (Tr.node (17179869184, 30321055145) (Tr.node
    (17179869184, 29609612282) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29984462847) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551493106) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30808212986) (Tr.node (17179869184, 29775080935) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30095088046) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29570975002) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57437 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31908201944) (Tr.node (17179869184, 30319533588) (Tr.node
    (17179869184, 29609607260) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29984184176) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551492729) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30803991057) (Tr.node (17179869184, 29774894614) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094938737) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29570876155) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57451 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31884169911) (Tr.node (17179869184, 30318012972) (Tr.node
    (17179869184, 29609602239) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29983905610) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551492351) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30799772950) (Tr.node (17179869184, 29774708353) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094789498) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29570777332) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57465 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31865072966) (Tr.node (17179869184, 30316493296) (Tr.node
    (17179869184, 29609600909) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29983564670) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551491974) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30794662946) (Tr.node (17179869184, 29774483107) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094694284) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29570659969) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57479 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31846008144) (Tr.node (17179869184, 30315249707) (Tr.node
    (17179869184, 29609600905) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29983155113) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551491956) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30788577417) (Tr.node (17179869184, 29774296952) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094545213) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29570561189) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57493 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31831283967) (Tr.node (17179869184, 30313732086) (Tr.node
    (17179869184, 29609599864) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29982670712) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551491579) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30782497383) (Tr.node (17179869184, 29774071862) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094450065) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29570443886) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57507 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31816584474) (Tr.node (17179869184, 30312215402) (Tr.node
    (17179869184, 29609598823) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29982186494) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551491202) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30776422834) (Tr.node (17179869184, 29773846843) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094354962) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29570326612) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57521 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31797630679) (Tr.node (17179869184, 30310398190) (Tr.node
    (17179869184, 29609594390) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29981702458) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551490826) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30769293482) (Tr.node (17179869184, 29773660841) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094259904) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29570227894) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57535 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31782973620) (Tr.node (17179869184, 30308883198) (Tr.node
    (17179869184, 29609593350) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29981218606) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551490807) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30763228957) (Tr.node (17179869184, 29773435978) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094206608) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29570146129) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57549 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31772050188) (Tr.node (17179869184, 30307642637) (Tr.node
    (17179869184, 29609593345) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29980809714) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551490431) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30758141499) (Tr.node (17179869184, 29773211185) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094183053) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29570079712) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57563 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31761144947) (Tr.node (17179869184, 30306402839) (Tr.node
    (17179869184, 29609593341) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29980400977) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551490055) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30753058615) (Tr.node (17179869184, 29772986464) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094159509) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29570013312) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57577 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31753405657) (Tr.node (17179869184, 30305163805) (Tr.node
    (17179869184, 29609592022) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29979917731) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551488198) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30747012248) (Tr.node (17179869184, 29772719280) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094153705) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29569946927) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57591 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31748282981) (Tr.node (17179869184, 30303653067) (Tr.node
    (17179869184, 29609587043) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29979434668) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551486342) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30741937654) (Tr.node (17179869184, 29772405991) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094130194) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29569894279) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57605 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31743168793) (Tr.node (17179869184, 30301844097) (Tr.node
    (17179869184, 29609582064) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29978870988) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551485966) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30737748243) (Tr.node (17179869184, 29772138961) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094124390) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29569853770) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57619 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31738063066) (Tr.node (17179869184, 30300036239) (Tr.node
    (17179869184, 29609577087) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29978307520) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551485590) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30733562585) (Tr.node (17179869184, 29771872016) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094118589) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29569813272) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57633 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31732965770) (Tr.node (17179869184, 30298229489) (Tr.node
    (17179869184, 29609566114) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29977657351) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551485571) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30728503263) (Tr.node (17179869184, 29771647586) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094118588) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29569783315) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57647 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31729921989) (Tr.node (17179869184, 30296098890) (Tr.node
    (17179869184, 29609546809) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29976914352) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551484791) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30722489317) (Tr.node (17179869184, 29771380824) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094118587) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29569742838) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57661 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31728401067) (Tr.node (17179869184, 30294294165) (Tr.node
    (17179869184, 29609535840) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29976171634) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551484773) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30717438214) (Tr.node (17179869184, 29771156522) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094112542) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29569690268) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57675 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31726882645) (Tr.node (17179869184, 30292490545) (Tr.node
    (17179869184, 29609524873) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29975429194) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551484754) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30712391619) (Tr.node (17179869184, 29770932291) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094106500) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29569637710) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57689 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31726358774) (Tr.node (17179869184, 30290985061) (Tr.node
    (17179869184, 29609513910) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29974779903) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551483975) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30708220907) (Tr.node (17179869184, 29770746796) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094106499) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29569597257) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57703 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31726311684) (Tr.node (17179869184, 30289183838) (Tr.node
    (17179869184, 29609494634) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29974217455) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551483957) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30704841319) (Tr.node (17179869184, 29770596344) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094100468) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29569556813) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57717 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31725790721) (Tr.node (17179869184, 30287060783) (Tr.node
    (17179869184, 29609483675) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29973735560) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551483938) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30700678768) (Tr.node (17179869184, 29770477252) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094100467) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29569526883) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57731 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31725270609) (Tr.node (17179869184, 30284939026) (Tr.node
    (17179869184, 29609472718) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29973253847) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551483920) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30696519919) (Tr.node (17179869184, 29770358198) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094100466) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29569496960) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57745 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31725223034) (Tr.node (17179869184, 30282469874) (Tr.node
    (17179869184, 29609453463) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29972692096) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551483142) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30692364764) (Tr.node (17179869184, 29770207909) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094094749) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29569475963) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57759 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31724705792) (Tr.node (17179869184, 30280002230) (Tr.node
    (17179869184, 29609423592) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29972130556) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551480491) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30688995197) (Tr.node (17179869184, 29770057668) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094089034) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29569462311) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57773 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31724658016) (Tr.node (17179869184, 30277883946) (Tr.node
    (17179869184, 29609404344) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29971649327) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551474854) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30685628619) (Tr.node (17179869184, 29769907474) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094083322) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29569441326) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57787 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31724610319) (Tr.node (17179869184, 30275766953) (Tr.node
    (17179869184, 29609385102) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29971168279) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551469218) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30682265024) (Tr.node (17179869184, 29769757328) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094077612) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29569420345) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57801 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31724532263) (Tr.node (17179869184, 30273971907) (Tr.node
    (17179869184, 29609355261) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29970761240) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551459488) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30678126765) (Tr.node (17179869184, 29769607228) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094077612) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29569390470) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57815 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31723930770) (Tr.node (17179869184, 30272471924) (Tr.node
    (17179869184, 29609325429) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29970421984) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551444555) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30673135217) (Tr.node (17179869184, 29769488353) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094071663) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29569350135) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57829 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31722317537) (Tr.node (17179869184, 30271240218) (Tr.node
    (17179869184, 29609282696) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29970144297) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551434828) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30667212179) (Tr.node (17179869184, 29769369514) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094071663) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29569309811) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57843 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31720706904) (Tr.node (17179869184, 30270009261) (Tr.node
    (17179869184, 29609239975) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29969866714) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551425103) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30661294371) (Tr.node (17179869184, 29769250713) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094071662) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29569269495) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57857 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31719098863) (Tr.node (17179869184, 30268512353) (Tr.node
    (17179869184, 29609210160) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29969527887) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551410182) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30656314456) (Tr.node (17179869184, 29769159449) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094065992) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29569229190) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57871 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718497546) (Tr.node (17179869184, 30267282737) (Tr.node
    (17179869184, 29609190931) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29969121769) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551400460) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30651338930) (Tr.node (17179869184, 29769092083) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094065992) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29569176883) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57885 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718416670) (Tr.node (17179869184, 30266053867) (Tr.node
    (17179869184, 29609179972) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29968783172) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551390741) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30647217520) (Tr.node (17179869184, 29769000884) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094060333) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29569136594) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57899 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718335924) (Tr.node (17179869184, 30264825743) (Tr.node
    (17179869184, 29609169017) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29968444701) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551381023) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30643099737) (Tr.node (17179869184, 29768909714) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094054676) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29569096315) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57913 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718255307) (Tr.node (17179869184, 30263837800) (Tr.node
    (17179869184, 29609149809) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29968106357) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551375391) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30639753085) (Tr.node (17179869184, 29768818573) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094054676) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29569044052) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57927 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718214012) (Tr.node (17179869184, 30262850455) (Tr.node
    (17179869184, 29609130606) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29967829266) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551372736) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30637096546) (Tr.node (17179869184, 29768727460) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094048803) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29568978253) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57941 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718134091) (Tr.node (17179869184, 30262076688) (Tr.node
    (17179869184, 29609111409) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29967552279) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551371951) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30635049519) (Tr.node (17179869184, 29768660172) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094025564) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29568897369) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57955 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718054298) (Tr.node (17179869184, 30261303390) (Tr.node
    (17179869184, 29609092216) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29967275395) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551371166) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30633004288) (Tr.node (17179869184, 29768592904) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30094002335) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29568816505) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57969 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31718013822) (Tr.node (17179869184, 30260318109) (Tr.node
    (17179869184, 29609062494) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29967053534) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551370381) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30631487499) (Tr.node (17179869184, 29768501893) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093996460) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29568750747) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57983 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717973411) (Tr.node (17179869184, 30259545625) (Tr.node
    (17179869184, 29609019957) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29966880573) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551370360) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30630419601) (Tr.node (17179869184, 29768383575) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093990588) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29568685004) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch57997 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717894856) (Tr.node (17179869184, 30258959871) (Tr.node
    (17179869184, 29608977430) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29966750402) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551369576) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30629352638) (Tr.node (17179869184, 29768292613) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093990587) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29568604204) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58011 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717816426) (Tr.node (17179869184, 30258374470) (Tr.node
    (17179869184, 29608934916) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29966620279) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551368792) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30628286606) (Tr.node (17179869184, 29768201679) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093990586) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29568523424) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58025 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717776812) (Tr.node (17179869184, 30257603624) (Tr.node
    (17179869184, 29608905216) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29966447545) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551368772) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30627589108) (Tr.node (17179869184, 29768083490) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093990585) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29568426053) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58039 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31717319015) (Tr.node (17179869184, 30257018825) (Tr.node
    (17179869184, 29608862728) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29966274876) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367988) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30626525290) (Tr.node (17179869184, 29767934497) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093985039) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29568345308) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58053 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31715990344) (Tr.node (17179869184, 30256249027) (Tr.node
    (17179869184, 29608833042) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29966144869) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367968) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30625828721) (Tr.node (17179869184, 29767785551) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093962577) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29568247987) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58067 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31714663761) (Tr.node (17179869184, 30255479693) (Tr.node
    (17179869184, 29608803363) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29966014911) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367947) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30625132759) (Tr.node (17179869184, 29767636652) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093940125) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29568150690) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58081 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31713339258) (Tr.node (17179869184, 30254895742) (Tr.node
    (17179869184, 29608760917) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965921520) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367590) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30624725672) (Tr.node (17179869184, 29767453453) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093889449) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29568053415) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58095 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31712881308) (Tr.node (17179869184, 30254127453) (Tr.node
    (17179869184, 29608731251) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965858650) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367234) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30624318938) (Tr.node (17179869184, 29767232428) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093799257) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29567972735) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58109 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31712424074) (Tr.node (17179869184, 30253149844) (Tr.node
    (17179869184, 29608712078) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965820264) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367213) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30623625355) (Tr.node (17179869184, 29766970055) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093709107) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29567907091) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58123 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31711967553) (Tr.node (17179869184, 30252172824) (Tr.node
    (17179869184, 29608692910) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965781892) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367193) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30622932374) (Tr.node (17179869184, 29766707765) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093618997) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29567841463) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58137 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31711925444) (Tr.node (17179869184, 30251196389) (Tr.node
    (17179869184, 29608681945) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965761972) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551366413) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30621877805) (Tr.node (17179869184, 29766486922) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093478211) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29567775851) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58151 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31711855860) (Tr.node (17179869184, 30250220541) (Tr.node
    (17179869184, 29608662790) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965754501) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551366392) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30621185744) (Tr.node (17179869184, 29766224809) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093337490) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29567723708) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58165 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31711321027) (Tr.node (17179869184, 30249011350) (Tr.node
    (17179869184, 29608651829) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965747033) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551365613) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30620779695) (Tr.node (17179869184, 29766004091) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093247463) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29567683482) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58179 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31710787025) (Tr.node (17179869184, 30247802883) (Tr.node
    (17179869184, 29608640872) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965739567) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551364833) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30620373998) (Tr.node (17179869184, 29765783442) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093157478) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29567643267) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58193 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31709357193) (Tr.node (17179869184, 30246336724) (Tr.node
    (17179869184, 29608629917) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965738556) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551362203) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30620177882) (Tr.node (17179869184, 29765521601) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30093017002) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29567591166) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58207 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31706603859) (Tr.node (17179869184, 30244588341) (Tr.node
    (17179869184, 29608618965) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965738038) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551356632) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30619773097) (Tr.node (17179869184, 29765301078) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30092814897) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29567539078) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58221 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31702103325) (Tr.node (17179869184, 30243123774) (Tr.node
    (17179869184, 29608599846) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965737520) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551351062) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30619577172) (Tr.node (17179869184, 29765039413) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30092540059) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29567473582) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58235 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31697609731) (Tr.node (17179869184, 30241660084) (Tr.node
    (17179869184, 29608580731) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965737002) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551345494) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30619381415) (Tr.node (17179869184, 29764777831) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30092265347) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29567408102) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41659944670)`. -/
def tailBranch58236 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41659944670) tailBranch54651 tailBranch58235

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58249 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31694864391) (Tr.node (17179869184, 30240454494) (Tr.node
    (17179869184, 29608561622) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965731040) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551342865) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30619185827) (Tr.node (17179869184, 29764557489) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30092063458) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29567327695) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41659854772)`. -/
def tailBranch58250 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41659854772) tailBranch54665 tailBranch58249

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58263 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31692123272) (Tr.node (17179869184, 30239249625) (Tr.node
    (17179869184, 29608550677) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965713711) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551337299) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30618783069) (Tr.node (17179869184, 29764296082) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30091789033) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29567230837) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41634890113)`. -/
def tailBranch58264 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41634890113) tailBranch54679 tailBranch58263

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58277 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31687656353) (Tr.node (17179869184, 30238045474) (Tr.node
    (17179869184, 29608531580) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965679107) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551327710) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30618099667) (Tr.node (17179869184, 29764034757) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30091514733) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29567134002) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41542236021)`. -/
def tailBranch58278 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41542236021) tailBranch54693 tailBranch58277

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58291 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31683196280) (Tr.node (17179869184, 30236842042) (Tr.node
    (17179869184, 29608512489) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965644516) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551318124) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30617416852) (Tr.node (17179869184, 29763773513) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30091240558) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29567037191) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41450241394)`. -/
def tailBranch58292 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41450241394) tailBranch54707 tailBranch58291

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58305 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31676605189) (Tr.node (17179869184, 30235383356) (Tr.node
    (17179869184, 29608493402) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965627196) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551303431) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30617014712) (Tr.node (17179869184, 29763512351) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30090882975) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29566956848) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41425154676)`. -/
def tailBranch58306 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41425154676) tailBranch54721 tailBranch58305

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58319 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31667476680) (Tr.node (17179869184, 30234181213) (Tr.node
    (17179869184, 29608474321) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965592639) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551288742) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30616333340) (Tr.node (17179869184, 29763206730) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30090431013) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29566860086) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41424914378)`. -/
def tailBranch58320 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41424914378) tailBranch54735 tailBranch58319

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58333 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31660902133) (Tr.node (17179869184, 30233210559) (Tr.node
    (17179869184, 29608444859) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965534968) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551279160) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30615931680) (Tr.node (17179869184, 29762853189) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30089873735) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29566763347) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41409190848)`. -/
def tailBranch58334 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41409190848) tailBranch54749 tailBranch58333

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58347 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31654337600) (Tr.node (17179869184, 30232240483) (Tr.node
    (17179869184, 29608415405) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965477318) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551269579) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30615530365) (Tr.node (17179869184, 29762499759) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30089316710) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29566666630) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41393576131)`. -/
def tailBranch58348 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41393576131) tailBranch54763 tailBranch58347

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58361 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31647783051) (Tr.node (17179869184, 30231270984) (Tr.node
    (17179869184, 29608373338) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965442784) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551260001) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30615334664) (Tr.node (17179869184, 29762194394) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30088865276) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29566551995) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41324686109)`. -/
def tailBranch58362 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41324686109) tailBranch54777 tailBranch58361

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58375 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31638722455) (Tr.node (17179869184, 30230302062) (Tr.node
    (17179869184, 29608316426) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965425464) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551245328) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30615139130) (Tr.node (17179869184, 29761841199) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30088308810) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29566455320) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41166203321)`. -/
def tailBranch58376 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41166203321) tailBranch54791 tailBranch58375

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58389 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31626760449) (Tr.node (17179869184, 30229333715) (Tr.node
    (17179869184, 29608242439) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965390963) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551235752) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30614739254) (Tr.node (17179869184, 29761536010) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30087636448) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29566340743) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41008795001)`. -/
def tailBranch58390 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41008795001) tailBranch54805 tailBranch58389

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58403 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31614816553) (Tr.node (17179869184, 30228365942) (Tr.node
    (17179869184, 29608168472) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965356474) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551226179) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30614339719) (Tr.node (17179869184, 29761230915) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30086964391) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29566226193) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40852446677)`. -/
def tailBranch58404 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40852446677) tailBranch54819 tailBranch58403

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58417 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31599589773) (Tr.node (17179869184, 30227603508) (Tr.node
    (17179869184, 29608075214) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965321999) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551211517) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30613664552) (Tr.node (17179869184, 29760970269) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30086292641) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29566092241) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40783983280)`. -/
def tailBranch58418 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40783983280) tailBranch54833 tailBranch58417

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58431 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31587677259) (Tr.node (17179869184, 30226637012) (Tr.node
    (17179869184, 29608001282) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965264534) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551190690) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30613265493) (Tr.node (17179869184, 29760709703) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30085737036) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29565937378) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40715974792)`. -/
def tailBranch58432 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40715974792) tailBranch54847 tailBranch58431

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58445 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31572501634) (Tr.node (17179869184, 30225875367) (Tr.node
    (17179869184, 29607927369) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965178264) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551176033) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30612866774) (Tr.node (17179869184, 29760404921) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30085065952) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29565803483) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40699045548)`. -/
def tailBranch58446 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40699045548) tailBranch54861 tailBranch58445

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58459 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31557348848) (Tr.node (17179869184, 30225114173) (Tr.node
    (17179869184, 29607853476) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29965092025) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551161379) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30612468394) (Tr.node (17179869184, 29760100234) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30084395172) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29565669620) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40682227316)`. -/
def tailBranch58460 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40682227316) tailBranch54875 tailBranch58459

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58473 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31538561302) (Tr.node (17179869184, 30224533056) (Tr.node
    (17179869184, 29607796641) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29964971203) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551146729) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30612273025) (Tr.node (17179869184, 29759795641) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30083598254) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29565555183) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40665518650)`. -/
def tailBranch58474 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40665518650) tailBranch54889 tailBranch58473

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58487 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31519801944) (Tr.node (17179869184, 30223952283) (Tr.node
    (17179869184, 29607754621) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29964810011) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551125923) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30611875523) (Tr.node (17179869184, 29759443460) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30082928029) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29565440773) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40665510789)`. -/
def tailBranch58488 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40665510789) tailBranch54903 tailBranch58487

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58501 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31504706915) (Tr.node (17179869184, 30223526973) (Tr.node
    (17179869184, 29607697820) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29964602678) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551097888) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30611478358) (Tr.node (17179869184, 29759040269) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30082373435) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29565307014) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40649224561)`. -/
def tailBranch58502 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40649224561) tailBranch54917 tailBranch58501

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58515 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31489634466) (Tr.node (17179869184, 30223101914) (Tr.node
    (17179869184, 29607641035) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29964395422) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551069859) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30611081529) (Tr.node (17179869184, 29758637204) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30081819093) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29565173286) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40633042400)`. -/
def tailBranch58516 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40633042400) tailBranch54931 tailBranch58515

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58529 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31477809958) (Tr.node (17179869184, 30222522367) (Tr.node
    (17179869184, 29607567265) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29964136303) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551033533) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30610413030) (Tr.node (17179869184, 29758285319) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30081265003) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29565018719) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40633023417)`. -/
def tailBranch58530 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40633023417) tailBranch54945 tailBranch58529

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58543 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31462787564) (Tr.node (17179869184, 30221943162) (Tr.node
    (17179869184, 29607510505) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29963877280) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550987839) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30609403053) (Tr.node (17179869184, 29757882519) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30080596156) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29564841814) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40617240155)`. -/
def tailBranch58544 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40617240155) tailBranch54959 tailBranch58543

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58557 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31450993776) (Tr.node (17179869184, 30221186012) (Tr.node
    (17179869184, 29607468523) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29963560698) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550951526) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30608393929) (Tr.node (17179869184, 29757479844) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30080042518) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29564641077) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40557026794)`. -/
def tailBranch58558 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40557026794) tailBranch54973 tailBranch58557

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58571 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31439217526) (Tr.node (17179869184, 30220429309) (Tr.node
    (17179869184, 29607426552) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29963244232) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550915221) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30607385658) (Tr.node (17179869184, 29757077294) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30079489130) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29564440387) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40497188596)`. -/
def tailBranch58572 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40497188596) tailBranch54987 tailBranch58571

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58585 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31424272116) (Tr.node (17179869184, 30219471356) (Tr.node
    (17179869184, 29607369846) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29962985454) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550869560) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30605967904) (Tr.node (17179869184, 29756620493) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30078935993) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29564239744) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40366305594)`. -/
def tailBranch58586 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40366305594) tailBranch55001 tailBranch58585

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58599 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31412526345) (Tr.node (17179869184, 30218288731) (Tr.node
    (17179869184, 29607327894) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29962778528) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550823908) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30604961016) (Tr.node (17179869184, 29756163833) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30078268520) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29564062989) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40236228031)`. -/
def tailBranch58600 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40236228031) tailBranch55015 tailBranch58599

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58613 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31400797962) (Tr.node (17179869184, 30216858093) (Tr.node
    (17179869184, 29607298470) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29962617631) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550767839) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30603546024) (Tr.node (17179869184, 29755649568) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30077715834) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29563862446) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40176788700)`. -/
def tailBranch58614 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40176788700) tailBranch55029 tailBranch58613

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58627 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31389086916) (Tr.node (17179869184, 30215428296) (Tr.node
    (17179869184, 29607269053) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29962456794) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550711782) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30602132222) (Tr.node (17179869184, 29755135461) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30077163397) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29563661950) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40117710704)`. -/
def tailBranch58628 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40117710704) tailBranch55043 tailBranch58627

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58641 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31374244597) (Tr.node (17179869184, 30213999339) (Tr.node
    (17179869184, 29607249939) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29962296015) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550666155) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30601127245) (Tr.node (17179869184, 29754679190) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30076714744) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29563436189) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40101156232)`. -/
def tailBranch58642 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40101156232) tailBranch55057 tailBranch58641

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58655 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31355911345) (Tr.node (17179869184, 30212299763) (Tr.node
    (17179869184, 29607230830) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29962089447) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550610123) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30600460980) (Tr.node (17179869184, 29754165420) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30076266294) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29563235781) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40043117265)`. -/
def tailBranch58656 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40043117265) tailBranch55071 tailBranch58655

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58669 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31341107820) (Tr.node (17179869184, 30210872332) (Tr.node
    (17179869184, 29607211726) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29961882954) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550554103) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30600063667) (Tr.node (17179869184, 29753590777) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30075714704) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29563035421) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40026588004)`. -/
def tailBranch58670 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40026588004) tailBranch55085 tailBranch58669

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58683 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31326326049) (Tr.node (17179869184, 30209445738) (Tr.node
    (17179869184, 29607192627) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29961676537) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550498095) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30599666687) (Tr.node (17179869184, 29753016311) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30075163362) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29562835107) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40010156840)`. -/
def tailBranch58684 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40010156840) tailBranch55099 tailBranch58683

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58697 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31314679295) (Tr.node (17179869184, 30207749483) (Tr.node
    (17179869184, 29607173533) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29961418717) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550430628) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30599002604) (Tr.node (17179869184, 29752377647) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30074498428) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29562658605) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993822616)`. -/
def tailBranch58698 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993822616) tailBranch55113 tailBranch58697

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58711 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31299945668) (Tr.node (17179869184, 30206324410) (Tr.node
    (17179869184, 29607162509) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29961103830) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550350644) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30598003698) (Tr.node (17179869184, 29751671427) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30073709385) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29562482144) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993471332)`. -/
def tailBranch58712 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993471332) tailBranch55127 tailBranch58711

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58725 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31281773356) (Tr.node (17179869184, 30205146637) (Tr.node
    (17179869184, 29607157350) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29960726222) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550270677) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30597340474) (Tr.node (17179869184, 29751033137) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30072785746) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29562327967) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993122096)`. -/
def tailBranch58726 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993122096) tailBranch55141 tailBranch58725

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58739 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31263627592) (Tr.node (17179869184, 30203969553) (Tr.node
    (17179869184, 29607152193) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29960348752) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550190726) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30596677804) (Tr.node (17179869184, 29750395043) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30071862524) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29562173827) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39992774885)`. -/
def tailBranch58740 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39992774885) tailBranch55155 tailBranch58739

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58753 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31248948902) (Tr.node (17179869184, 30202547282) (Tr.node
    (17179869184, 29607147037) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29960034166) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550097211) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30596015688) (Tr.node (17179869184, 29749821366) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30071074430) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29562040448) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39985154378)`. -/
def tailBranch58754 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39985154378) tailBranch55169 tailBranch58753

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58767 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31234291593) (Tr.node (17179869184, 30201125843) (Tr.node
    (17179869184, 29607145540) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29959776699) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29550017291) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30595619531) (Tr.node (17179869184, 29749308642) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30070410670) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29561926322) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39948286605)`. -/
def tailBranch58768 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39948286605) tailBranch55183 tailBranch58767

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58781 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31222716910) (Tr.node (17179869184, 30199950549) (Tr.node
    (17179869184, 29607140388) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29959570597) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549949894) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30595421131) (Tr.node (17179869184, 29748735338) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30069747209) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29561793011) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39911628905)`. -/
def tailBranch58782 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39911628905) tailBranch55197 tailBranch58781

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58795 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31211159038) (Tr.node (17179869184, 30198775942) (Tr.node
    (17179869184, 29607135237) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29959364571) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549882512) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30595222896) (Tr.node (17179869184, 29748162210) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30069084046) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29561659731) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39875178899)`. -/
def tailBranch58796 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39875178899) tailBranch55211 tailBranch58795

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58809 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31202305316) (Tr.node (17179869184, 30197823596) (Tr.node
    (17179869184, 29607124247) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29959107425) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549802647) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594828113) (Tr.node (17179869184, 29747589258) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30068421181) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29561505796) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39867422529)`. -/
def tailBranch58810 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39867422529) tailBranch55225 tailBranch58809

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58823 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31195789645) (Tr.node (17179869184, 30197070004) (Tr.node
    (17179869184, 29607113260) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29958850373) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549709247) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594630072) (Tr.node (17179869184, 29747016483) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30067635089) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29561372574) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39867236843)`. -/
def tailBranch58824 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39867236843) tailBranch55239 tailBranch58823

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58837 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31186965145) (Tr.node (17179869184, 30196316851) (Tr.node
    (17179869184, 29607108110) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29958536629) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549629413) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594561417) (Tr.node (17179869184, 29746504475) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30066715394) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29561239383) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39859665570)`. -/
def tailBranch58838 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39859665570) tailBranch55253 tailBranch58837

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58851 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31178153388) (Tr.node (17179869184, 30195564136) (Tr.node
    (17179869184, 29607102963) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29958222999) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549549596) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594492818) (Tr.node (17179869184, 29745992625) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30065796113) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29561106223) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39852136244)`. -/
def tailBranch58852 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39852136244) tailBranch55267 tailBranch58851

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58865 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31169354337) (Tr.node (17179869184, 30194986355) (Tr.node
    (17179869184, 29607091988) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29957847127) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549482272) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594486506) (Tr.node (17179869184, 29745538067) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30064733015) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29560952447) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39817736109)`. -/
def tailBranch58866 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39817736109) tailBranch55281 tailBranch58865

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58879 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31162866971) (Tr.node (17179869184, 30194560242) (Tr.node
    (17179869184, 29607073010) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29957403432) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549426372) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594480199) (Tr.node (17179869184, 29745026549) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30063814495) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29560819344) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39737595750)`. -/
def tailBranch58880 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39737595750) tailBranch55295 tailBranch58879

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch58893 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31158334557) (Tr.node (17179869184, 30194134377) (Tr.node
    (17179869184, 29607043860) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29957027810) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29549359078) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30594469689) (Tr.node (17179869184, 29744454749) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 30062752417) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29560705415) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39703372985)`. -/
def tailBranch58894 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39703372985) tailBranch55309 tailBranch58893

end TernaryGoldbach.MinorArcs.G2TailNum
