/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie030
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie031
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31082323828)`. -/
def tailBranch118868 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31082323828) (Tr.node (17179869184, 30146042525) (Tr.node (17179869184,
    29602632662) (Tr.node (17179869184, 29449808938) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503254366) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29845574060) (Tr.node (17179869184, 29469781858) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29530874608) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407979685) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34120193979)`. -/
def tailBranch118869 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34120193979) tailBranch118868 tailBranch111188

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31081961413)`. -/
def tailBranch118883 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31081961413) (Tr.node (17179869184, 30146040423) (Tr.node (17179869184,
    29602563972) (Tr.node (17179869184, 29449808063) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503254359) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29844916883) (Tr.node (17179869184, 29469708042) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29530703711) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407978088) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34111213540)`. -/
def tailBranch118884 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34111213540) tailBranch118883 tailBranch111203

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31081882810)`. -/
def tailBranch118898 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31081882810) (Tr.node (17179869184, 30146038322) (Tr.node (17179869184,
    29602510746) (Tr.node (17179869184, 29449806443) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253986) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29844177219) (Tr.node (17179869184, 29469641189) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29530550625) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407976491) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34108583058)`. -/
def tailBranch118899 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34108583058) tailBranch118898 tailBranch111218

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31081881169)`. -/
def tailBranch118913 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31081881169) (Tr.node (17179869184, 30146035825) (Tr.node (17179869184,
    29602471009) (Tr.node (17179869184, 29449805568) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253979) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29843437813) (Tr.node (17179869184, 29469567396) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29530397570) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407974103) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34105960913)`. -/
def tailBranch118914 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34105960913) tailBranch118913 tailBranch111233

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31081879530)`. -/
def tailBranch118928 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31081879530) (Tr.node (17179869184, 30146033330) (Tr.node (17179869184,
    29602431282) (Tr.node (17179869184, 29449804694) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253972) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29842698664) (Tr.node (17179869184, 29469493613) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29530244545) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407971716) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34103347053)`. -/
def tailBranch118929 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34103347053) tailBranch118928 tailBranch111248

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31081749929)`. -/
def tailBranch118943 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31081749929) (Tr.node (17179869184, 30146012138) (Tr.node (17179869184,
    29602403065) (Tr.node (17179869184, 29449804336) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253965) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29841872338) (Tr.node (17179869184, 29469426787) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29530091552) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407970119) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34094556443)`. -/
def tailBranch118944 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34094556443) tailBranch118943 tailBranch111263

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31081289229)`. -/
def tailBranch118958 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31081289229) (Tr.node (17179869184, 30145990957) (Tr.node (17179869184,
    29602384389) (Tr.node (17179869184, 29449804268) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253957) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29841133673) (Tr.node (17179869184, 29469353026) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29529955364) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407969155) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34076027069)`. -/
def tailBranch118959 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34076027069) tailBranch118958 tailBranch111278

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31081159664)`. -/
def tailBranch118973 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31081159664) (Tr.node (17179869184, 30145988455) (Tr.node (17179869184,
    29602373289) (Tr.node (17179869184, 29449804262) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253763) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29840307953) (Tr.node (17179869184, 29469279276) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29529802437) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407967559) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34067266596)`. -/
def tailBranch118974 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34067266596) tailBranch118973 tailBranch111293

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31081030254)`. -/
def tailBranch118988 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31081030254) (Tr.node (17179869184, 30145985955) (Tr.node (17179869184,
    29602362192) (Tr.node (17179869184, 29449804256) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253569) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29839482519) (Tr.node (17179869184, 29469205537) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29529649540) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407965964) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34058533458)`. -/
def tailBranch118989 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34058533458) tailBranch118988 tailBranch111308

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31080901000)`. -/
def tailBranch119003 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31080901000) (Tr.node (17179869184, 30145964838) (Tr.node (17179869184,
    29602343535) (Tr.node (17179869184, 29449804251) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253562) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29838744564) (Tr.node (17179869184, 29469124527) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29529513428) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407964368) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34055892693)`. -/
def tailBranch119004 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34055892693) tailBranch119003 tailBranch111323

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31080444055)`. -/
def tailBranch119018 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31080444055) (Tr.node (17179869184, 30145906985) (Tr.node (17179869184,
    29602324883) (Tr.node (17179869184, 29449804079) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253190) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29837919735) (Tr.node (17179869184, 29469035908) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29529360597) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407961983) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34047237914)`. -/
def tailBranch119019 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34047237914) tailBranch119018 tailBranch111338

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31080314837)`. -/
def tailBranch119033 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31080314837) (Tr.node (17179869184, 30145849164) (Tr.node (17179869184,
    29602296728) (Tr.node (17179869184, 29449803516) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503251903) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29837095191) (Tr.node (17179869184, 29468954921) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29529224537) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407959598) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34044600244)`. -/
def tailBranch119034 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34044600244) tailBranch119033 tailBranch111353

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31080185775)`. -/
def tailBranch119048 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31080185775) (Tr.node (17179869184, 30145791373) (Tr.node (17179869184,
    29602268580) (Tr.node (17179869184, 29449802952) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503250616) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29836270933) (Tr.node (17179869184, 29468873946) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29529088504) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407957213) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34041970703)`. -/
def tailBranch119049 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34041970703) tailBranch119048 tailBranch111368

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31080056866)`. -/
def tailBranch119063 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31080056866) (Tr.node (17179869184, 30145770257) (Tr.node (17179869184,
    29602249937) (Tr.node (17179869184, 29449801770) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503247864) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29835533913) (Tr.node (17179869184, 29468785367) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29528968255) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407955618) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34039349240)`. -/
def tailBranch119064 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34039349240) tailBranch119063 tailBranch111383

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31080054893)`. -/
def tailBranch119078 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31080054893) (Tr.node (17179869184, 30145749153) (Tr.node (17179869184,
    29602238846) (Tr.node (17179869184, 29449799742) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503245112) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29834879197) (Tr.node (17179869184, 29468704413) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29528832280) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407954654) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34039245923)`. -/
def tailBranch119079 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34039245923) tailBranch119078 tailBranch111398

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31079926560)`. -/
def tailBranch119093 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31079926560) (Tr.node (17179869184, 30145728059) (Tr.node (17179869184,
    29602220215) (Tr.node (17179869184, 29449798559) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503243825) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29834142717) (Tr.node (17179869184, 29468615861) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29528679622) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407953059) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34038308297)`. -/
def tailBranch119094 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34038308297) tailBranch119093 tailBranch111413

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31079798379)`. -/
def tailBranch119108 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31079798379) (Tr.node (17179869184, 30145706977) (Tr.node (17179869184,
    29602201589) (Tr.node (17179869184, 29449797377) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503242539) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29833406491) (Tr.node (17179869184, 29468527322) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29528526994) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407951465) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34037373526)`. -/
def tailBranch119109 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34037373526) tailBranch119108 tailBranch111428

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31079670351)`. -/
def tailBranch119123 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31079670351) (Tr.node (17179869184, 30145649439) (Tr.node (17179869184,
    29602173490) (Tr.node (17179869184, 29449796814) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503242167) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29832670521) (Tr.node (17179869184, 29468430848) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29528391096) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407949082) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34032342995)`. -/
def tailBranch119124 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34032342995) tailBranch119123 tailBranch111443

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31079668288)`. -/
def tailBranch119138 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31079668288) (Tr.node (17179869184, 30145628365) (Tr.node (17179869184,
    29602133985) (Tr.node (17179869184, 29449796251) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503240881) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29831934805) (Tr.node (17179869184, 29468326101) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29528270950) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407945752) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34020014428)`. -/
def tailBranch119139 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34020014428) tailBranch119138 tailBranch111458

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31079597417)`. -/
def tailBranch119153 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31079597417) (Tr.node (17179869184, 30145625808) (Tr.node (17179869184,
    29602094489) (Tr.node (17179869184, 29449796079) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503240509) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29831199343) (Tr.node (17179869184, 29468212743) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29528135110) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407943370) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34014997076)`. -/
def tailBranch119154 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34014997076) tailBranch119153 tailBranch111473

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31079526630)`. -/
def tailBranch119168 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31079526630) (Tr.node (17179869184, 30145623252) (Tr.node (17179869184,
    29602055004) (Tr.node (17179869184, 29449795908) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503240137) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29830464136) (Tr.node (17179869184, 29468099402) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29527999297) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407940988) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34009994814)`. -/
def tailBranch119169 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34009994814) tailBranch119168 tailBranch111488

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31079455926)`. -/
def tailBranch119183 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31079455926) (Tr.node (17179869184, 30145621328) (Tr.node (17179869184,
    29602002194) (Tr.node (17179869184, 29449795345) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503240129) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29829810840) (Tr.node (17179869184, 29467994698) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29527863512) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407937660) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34005007551)`. -/
def tailBranch119184 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34005007551) tailBranch119183 tailBranch111503

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31079385306)`. -/
def tailBranch119198 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31079385306) (Tr.node (17179869184, 30145618780) (Tr.node (17179869184,
    29601934134) (Tr.node (17179869184, 29449794164) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503239758) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29829234566) (Tr.node (17179869184, 29467898286) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29527743454) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407933229) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33992905298)`. -/
def tailBranch119199 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33992905298) tailBranch119198 tailBranch111518

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31079314770)`. -/
def tailBranch119213 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31079314770) (Tr.node (17179869184, 30145616862) (Tr.node (17179869184,
    29601848903) (Tr.node (17179869184, 29449793601) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503239386) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29828581748) (Tr.node (17179869184, 29467793612) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29527638150) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407929902) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33970655140)`. -/
def tailBranch119214 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33970655140) tailBranch119213 tailBranch111533

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31079244316)`. -/
def tailBranch119228 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31079244316) (Tr.node (17179869184, 30145614945) (Tr.node (17179869184,
    29601763693) (Tr.node (17179869184, 29449793038) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503239015) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29827929155) (Tr.node (17179869184, 29467688954) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29527532867) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407926575) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33948471104)`. -/
def tailBranch119229 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33948471104) tailBranch119228 tailBranch111548

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31078915306)`. -/
def tailBranch119243 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31078915306) (Tr.node (17179869184, 30145595935) (Tr.node (17179869184,
    29601695678) (Tr.node (17179869184, 29449792867) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503239007) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29827195361) (Tr.node (17179869184, 29467584311) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29527441360) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407924194) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33936425413)`. -/
def tailBranch119244 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33936425413) tailBranch119243 tailBranch111563

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31078586684)`. -/
def tailBranch119258 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31078586684) (Tr.node (17179869184, 30145594015) (Tr.node (17179869184,
    29601610516) (Tr.node (17179869184, 29449792861) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503238816) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29826461821) (Tr.node (17179869184, 29467471074) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29527336122) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407920868) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33924415307)`. -/
def tailBranch119259 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33924415307) tailBranch119258 tailBranch111578

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31077812014)`. -/
def tailBranch119273 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31077812014) (Tr.node (17179869184, 30145592097) (Tr.node (17179869184,
    29601506293) (Tr.node (17179869184, 29449792855) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503237896) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29825809849) (Tr.node (17179869184, 29467366460) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29527244649) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407918487) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33902495230)`. -/
def tailBranch119274 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33902495230) tailBranch119273 tailBranch111593

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31077038254)`. -/
def tailBranch119288 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31077038254) (Tr.node (17179869184, 30145590180) (Tr.node (17179869184,
    29601402097) (Tr.node (17179869184, 29449792849) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503236976) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29825158102) (Tr.node (17179869184, 29467261860) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29527153195) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407916106) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33880639530)`. -/
def tailBranch119289 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33880639530) tailBranch119288 tailBranch111608

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31076709962)`. -/
def tailBranch119303 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31076709962) (Tr.node (17179869184, 30145571251) (Tr.node (17179869184,
    29601297927) (Tr.node (17179869184, 29449792677) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503236785) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29824583013) (Tr.node (17179869184, 29467148674) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29527061759) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407913726) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33846078427)`. -/
def tailBranch119304 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33846078427) tailBranch119303 tailBranch111623

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31076638665)`. -/
def tailBranch119318 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31076638665) (Tr.node (17179869184, 30145517762) (Tr.node (17179869184,
    29601172806) (Tr.node (17179869184, 29449792115) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503236777) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29824079742) (Tr.node (17179869184, 29467044103) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526970341) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407910402) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33811618233)`. -/
def tailBranch119319 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33811618233) tailBranch119318 tailBranch111638

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31076567450)`. -/
def tailBranch119333 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31076567450) (Tr.node (17179869184, 30145412220) (Tr.node (17179869184,
    29601068684) (Tr.node (17179869184, 29449790938) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503236770) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29823505075) (Tr.node (17179869184, 29466947804) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526891704) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407905977) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33777258359)`. -/
def tailBranch119334 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33777258359) tailBranch119333 tailBranch111653

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31076496319)`. -/
def tailBranch119348 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31076496319) (Tr.node (17179869184, 30145306734) (Tr.node (17179869184,
    29600964589) (Tr.node (17179869184, 29449789760) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503236763) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29822930606) (Tr.node (17179869184, 29466851518) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526813082) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407901553) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33742998224)`. -/
def tailBranch119349 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33742998224) tailBranch119348 tailBranch111668

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31076494916)`. -/
def tailBranch119363 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31076494916) (Tr.node (17179869184, 30145201303) (Tr.node (17179869184,
    29600839575) (Tr.node (17179869184, 29449788582) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503236572) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29822280116) (Tr.node (17179869184, 29466746994) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526746270) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407898230) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33721329082)`. -/
def tailBranch119364 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33721329082) tailBranch119363 tailBranch111683

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31076424139)`. -/
def tailBranch119378 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31076424139) (Tr.node (17179869184, 30145147859) (Tr.node (17179869184,
    29600735527) (Tr.node (17179869184, 29449786564) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503236382) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29821706017) (Tr.node (17179869184, 29466642485) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526667683) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407894907) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33687306763)`. -/
def tailBranch119379 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33687306763) tailBranch119378 tailBranch111698

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31076422765)`. -/
def tailBranch119393 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31076422765) (Tr.node (17179869184, 30145128881) (Tr.node (17179869184,
    29600610582) (Tr.node (17179869184, 29449783481) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503235464) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29821132116) (Tr.node (17179869184, 29466546238) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526576371) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407892527) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33665730679)`. -/
def tailBranch119394 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33665730679) tailBranch119393 tailBranch111713

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31076421392)`. -/
def tailBranch119408 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31076421392) (Tr.node (17179869184, 30145109913) (Tr.node (17179869184,
    29600485668) (Tr.node (17179869184, 29449780398) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503234547) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29820558412) (Tr.node (17179869184, 29466450005) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526485077) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407890148) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33644216506)`. -/
def tailBranch119409 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33644216506) tailBranch119408 tailBranch111728

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31076306525)`. -/
def tailBranch119423 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31076306525) (Tr.node (17179869184, 30145056600) (Tr.node (17179869184,
    29600360786) (Tr.node (17179869184, 29449778380) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503234356) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29819908897) (Tr.node (17179869184, 29466345543) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526406532) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407886827) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33632228599)`. -/
def tailBranch119424 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33632228599) tailBranch119423 tailBranch111743

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31076305129)`. -/
def tailBranch119438 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31076305129) (Tr.node (17179869184, 30144951642) (Tr.node (17179869184,
    29600213131) (Tr.node (17179869184, 29449775298) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503234349) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29819335562) (Tr.node (17179869184, 29466232518) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526339774) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407883505) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33620274894)`. -/
def tailBranch119439 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33620274894) tailBranch119438 tailBranch111758

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31076190764)`. -/
def tailBranch119453 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31076190764) (Tr.node (17179869184, 30144777795) (Tr.node (17179869184,
    29600088307) (Tr.node (17179869184, 29449770927) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503234159) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29818833608) (Tr.node (17179869184, 29466119509) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526273029) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407879086) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33608355197)`. -/
def tailBranch119454 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33608355197) tailBranch119453 tailBranch111773

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31076076530)`. -/
def tailBranch119468 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31076076530) (Tr.node (17179869184, 30144604040) (Tr.node (17179869184,
    29599963515) (Tr.node (17179869184, 29449766556) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503233969) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29818331828) (Tr.node (17179869184, 29466006516) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526206297) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407874667) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33596469314)`. -/
def tailBranch119469 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33596469314) tailBranch119468 tailBranch111788

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31076075088)`. -/
def tailBranch119483 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31076075088) (Tr.node (17179869184, 30144344304) (Tr.node (17179869184,
    29599859617) (Tr.node (17179869184, 29449760673) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503233779) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29817896596) (Tr.node (17179869184, 29465902111) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526139578) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407868993) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33591210641)`. -/
def tailBranch119484 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33591210641) tailBranch119483 tailBranch111803

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31076006797)`. -/
def tailBranch119498 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31076006797) (Tr.node (17179869184, 30144084705) (Tr.node (17179869184,
    29599734894) (Tr.node (17179869184, 29449753053) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503233771) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29817395183) (Tr.node (17179869184, 29465789151) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526083671) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407864575) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33589898982)`. -/
def tailBranch119499 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33589898982) tailBranch119498 tailBranch111818

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31075938584)`. -/
def tailBranch119513 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31075938584) (Tr.node (17179869184, 30143911144) (Tr.node (17179869184,
    29599587456) (Tr.node (17179869184, 29449743472) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503233405) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29816822957) (Tr.node (17179869184, 29465676208) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526016982) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407861255) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33584684609)`. -/
def tailBranch119514 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33584684609) tailBranch119513 tailBranch111833

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31075870450)`. -/
def tailBranch119528 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31075870450) (Tr.node (17179869184, 30143737674) (Tr.node (17179869184,
    29599440056) (Tr.node (17179869184, 29449733893) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503233038) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29816250927) (Tr.node (17179869184, 29465563281) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525950307) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407857935) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33579484863)`. -/
def tailBranch119529 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33579484863) tailBranch119528 tailBranch111848

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31075558401)`. -/
def tailBranch119543 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31075558401) (Tr.node (17179869184, 30143632850) (Tr.node (17179869184,
    29599315417) (Tr.node (17179869184, 29449724315) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503233031) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29815603515) (Tr.node (17179869184, 29465441471) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525894429) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407855557) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33578169645)`. -/
def tailBranch119544 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33578169645) tailBranch119543 tailBranch111863

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31074826490)`. -/
def tailBranch119558 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31074826490) (Tr.node (17179869184, 30143579427) (Tr.node (17179869184,
    29599190809) (Tr.node (17179869184, 29449712554) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503232664) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29815031852) (Tr.node (17179869184, 29465328575) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525848393) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407853963) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33573013236)`. -/
def tailBranch119559 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33573013236) tailBranch119558 tailBranch111878

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31073499982)`. -/
def tailBranch119573 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31073499982) (Tr.node (17179869184, 30143560218) (Tr.node (17179869184,
    29599043533) (Tr.node (17179869184, 29449702978) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503232657) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29814384910) (Tr.node (17179869184, 29465206801) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525811243) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407852370) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33571698165)`. -/
def tailBranch119574 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33571698165) tailBranch119573 tailBranch111893

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31072174994)`. -/
def tailBranch119588 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31072174994) (Tr.node (17179869184, 30143541018) (Tr.node (17179869184,
    29598896294) (Tr.node (17179869184, 29449693404) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503232650) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29813738189) (Tr.node (17179869184, 29465085045) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525774100) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407850777) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33570386742)`. -/
def tailBranch119589 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33570386742) tailBranch119588 tailBranch111908

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31070851523)`. -/
def tailBranch119603 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31070851523) (Tr.node (17179869184, 30143538884) (Tr.node (17179869184,
    29598724519) (Tr.node (17179869184, 29449685789) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503232460) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29813167063) (Tr.node (17179869184, 29464972194) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525744884) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407849184) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33569078946)`. -/
def tailBranch119604 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33569078946) tailBranch119603 tailBranch111923

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31070121223)`. -/
def tailBranch119618 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31070121223) (Tr.node (17179869184, 30143519718) (Tr.node (17179869184,
    29598577349) (Tr.node (17179869184, 29449676217) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503232271) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29812520811) (Tr.node (17179869184, 29464859360) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525707758) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407848218) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33564021128)`. -/
def tailBranch119619 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33564021128) tailBranch119618 tailBranch111938

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31069391757)`. -/
def tailBranch119633 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31069391757) (Tr.node (17179869184, 30143500563) (Tr.node (17179869184,
    29598405668) (Tr.node (17179869184, 29449668604) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503232264) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29811950051) (Tr.node (17179869184, 29464737658) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525661777) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407847724) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33558977224)`. -/
def tailBranch119634 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33558977224) tailBranch119633 tailBranch111953

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31068663123)`. -/
def tailBranch119648 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31068663123) (Tr.node (17179869184, 30143481417) (Tr.node (17179869184,
    29598234030) (Tr.node (17179869184, 29449660991) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503232257) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29811379486) (Tr.node (17179869184, 29464615974) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525615806) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407847229) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33553947157)`. -/
def tailBranch119649 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33553947157) tailBranch119648 tailBranch111968

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31068350151)`. -/
def tailBranch119663 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31068350151) (Tr.node (17179869184, 30143428348) (Tr.node (17179869184,
    29598086960) (Tr.node (17179869184, 29449651423) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503232068) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29810809116) (Tr.node (17179869184, 29464485092) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525578699) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407846264) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33542837956)`. -/
def tailBranch119664 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33542837956) tailBranch119663 tailBranch111983

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31067623746)`. -/
def tailBranch119678 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31067623746) (Tr.node (17179869184, 30143324489) (Tr.node (17179869184,
    29597939926) (Tr.node (17179869184, 29449641856) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503231158) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29810309409) (Tr.node (17179869184, 29464363441) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525549504) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407845770) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33537821986)`. -/
def tailBranch119679 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33537821986) tailBranch119678 tailBranch111998

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31066313905)`. -/
def tailBranch119693 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31066313905) (Tr.node (17179869184, 30143271454) (Tr.node (17179869184,
    29597792931) (Tr.node (17179869184, 29449630112) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503228988) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29809739453) (Tr.node (17179869184, 29464250680) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525520314) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407844805) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33536494485)`. -/
def tailBranch119694 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33536494485) tailBranch119693 tailBranch112013

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31065005551)`. -/
def tailBranch119708 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31065005551) (Tr.node (17179869184, 30143218446) (Tr.node (17179869184,
    29597645972) (Tr.node (17179869184, 29449618369) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503226819) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29809169693) (Tr.node (17179869184, 29464137936) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525491131) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407843840) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33535170587)`. -/
def tailBranch119709 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33535170587) tailBranch119708 tailBranch112028

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31064280489)`. -/
def tailBranch119723 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31064280489) (Tr.node (17179869184, 30143114813) (Tr.node (17179869184,
    29597521639) (Tr.node (17179869184, 29449604226) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503222852) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29808670450) (Tr.node (17179869184, 29464025208) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525461953) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407842249) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33533850271)`. -/
def tailBranch119724 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33533850271) tailBranch119723 tailBranch112043

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31063556248)`. -/
def tailBranch119738 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31063556248) (Tr.node (17179869184, 30143061838) (Tr.node (17179869184,
    29597374761) (Tr.node (17179869184, 29449590085) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503216549) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29808101103) (Tr.node (17179869184, 29463903630) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525439729) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407841285) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33533844459)`. -/
def tailBranch119739 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33533844459) tailBranch119738 tailBranch112058

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31063242811)`. -/
def tailBranch119753 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31063242811) (Tr.node (17179869184, 30142958345) (Tr.node (17179869184,
    29597203472) (Tr.node (17179869184, 29449573322) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503210248) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29807602178) (Tr.node (17179869184, 29463772871) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525410565) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407840320) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33532537852)`. -/
def tailBranch119754 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33532537852) tailBranch119753 tailBranch112073

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31062929728)`. -/
def tailBranch119768 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31062929728) (Tr.node (17179869184, 30142854906) (Tr.node (17179869184,
    29597032226) (Tr.node (17179869184, 29449556562) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503203948) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29807103424) (Tr.node (17179869184, 29463642130) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525381407) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407839356) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33531234753)`. -/
def tailBranch119769 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33531234753) tailBranch119768 tailBranch112088

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31062857087)`. -/
def tailBranch119783 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31062857087) (Tr.node (17179869184, 30142801971) (Tr.node (17179869184,
    29596885447) (Tr.node (17179869184, 29449542425) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503194778) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29806670357) (Tr.node (17179869184, 29463511407) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525344372) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407837766) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33531228088)`. -/
def tailBranch119784 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33531228088) tailBranch119783 tailBranch112103

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31062545076)`. -/
def tailBranch119798 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31062545076) (Tr.node (17179869184, 30142698671) (Tr.node (17179869184,
    29596761239) (Tr.node (17179869184, 29449525669) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503188479) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29806237437) (Tr.node (17179869184, 29463389894) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525315224) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407835395) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33530282143)`. -/
def tailBranch119799 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33530282143) tailBranch119798 tailBranch112118

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31062472424)`. -/
def tailBranch119813 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31062472424) (Tr.node (17179869184, 30142595424) (Tr.node (17179869184,
    29596657708) (Tr.node (17179869184, 29449508915) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503184514) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29805865488) (Tr.node (17179869184, 29463277253) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525293016) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407832088) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33529338717)`. -/
def tailBranch119814 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33529338717) tailBranch119813 tailBranch112133

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31062399853)`. -/
def tailBranch119828 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31062399853) (Tr.node (17179869184, 30142492232) (Tr.node (17179869184,
    29596554204) (Tr.node (17179869184, 29449492164) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503180550) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29805493666) (Tr.node (17179869184, 29463164627) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525270813) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407828781) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33528397797)`. -/
def tailBranch119829 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33528397797) tailBranch119828 tailBranch112148

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31062089617)`. -/
def tailBranch119843 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31062089617) (Tr.node (17179869184, 30142322222) (Tr.node (17179869184,
    29596469478) (Tr.node (17179869184, 29449472572) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503174255) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29805061231) (Tr.node (17179869184, 29463060531) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525241685) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407825474) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33528392490)`. -/
def tailBranch119844 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33528392490) tailBranch119843 tailBranch112163

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31062017036)`. -/
def tailBranch119858 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31062017036) (Tr.node (17179869184, 30142219107) (Tr.node (17179869184,
    29596366030) (Tr.node (17179869184, 29449449919) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503170292) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29804563656) (Tr.node (17179869184, 29462964627) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525212563) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407823104) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33528387197)`. -/
def tailBranch119859 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33528387197) tailBranch119858 tailBranch112178

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31061944535)`. -/
def tailBranch119873 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31061944535) (Tr.node (17179869184, 30142166206) (Tr.node (17179869184,
    29596281342) (Tr.node (17179869184, 29449430332) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503168122) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29803996421) (Tr.node (17179869184, 29462876577) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525190370) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407819798) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33527464277)`. -/
def tailBranch119874 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33527464277) tailBranch119873 tailBranch112193

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31061872116)`. -/
def tailBranch119888 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31061872116) (Tr.node (17179869184, 30142113333) (Tr.node (17179869184,
    29596196675) (Tr.node (17179869184, 29449410748) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503165952) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29803429379) (Tr.node (17179869184, 29462788539) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525168182) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407816493) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33526543783)`. -/
def tailBranch119889 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33526543783) tailBranch119888 tailBranch112208

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31061564339)`. -/
def tailBranch119903 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31061564339) (Tr.node (17179869184, 30142060487) (Tr.node (17179869184,
    29596093316) (Tr.node (17179869184, 29449388104) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503161991) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29802932266) (Tr.node (17179869184, 29462708016) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525139080) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407814123) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33526539287)`. -/
def tailBranch119904 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33526539287) tailBranch119903 tailBranch112223

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31061491910)`. -/
def tailBranch119918 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31061491910) (Tr.node (17179869184, 30141957679) (Tr.node (17179869184,
    29595969413) (Tr.node (17179869184, 29449368524) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503159822) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29802500438) (Tr.node (17179869184, 29462627504) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525116900) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407810819) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33525355174)`. -/
def tailBranch119919 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33525355174) tailBranch119918 tailBranch112238

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31061185174)`. -/
def tailBranch119933 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31061185174) (Tr.node (17179869184, 30141904866) (Tr.node (17179869184,
    29595823116) (Tr.node (17179869184, 29449345887) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503158909) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29802068757) (Tr.node (17179869184, 29462539506) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525100700) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407808450) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33525350338)`. -/
def tailBranch119934 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33525350338) tailBranch119933 tailBranch112253

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31060878780)`. -/
def tailBranch119948 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31060878780) (Tr.node (17179869184, 30141852081) (Tr.node (17179869184,
    29595676856) (Tr.node (17179869184, 29449323252) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503157997) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29801637222) (Tr.node (17179869184, 29462451521) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525084503) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407806081) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33525345514)`. -/
def tailBranch119949 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33525345514) tailBranch119948 tailBranch112268

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31060806251)`. -/
def tailBranch119963 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31060806251) (Tr.node (17179869184, 30141832736) (Tr.node (17179869184,
    29595530633) (Tr.node (17179869184, 29449297340) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503155829) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29801140852) (Tr.node (17179869184, 29462371041) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525073345) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407802777) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524462047)`. -/
def tailBranch119964 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524462047) tailBranch119963 tailBranch112283

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31060500888)`. -/
def tailBranch119978 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31060500888) (Tr.node (17179869184, 30141813401) (Tr.node (17179869184,
    29595360195) (Tr.node (17179869184, 29449274710) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503151874) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29800575160) (Tr.node (17179869184, 29462283082) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525066288) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407799474) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524457603)`. -/
def tailBranch119979 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524457603) tailBranch119978 tailBranch112298

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31059803242)`. -/
def tailBranch119993 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31059803242) (Tr.node (17179869184, 30141811044) (Tr.node (17179869184,
    29595189799) (Tr.node (17179869184, 29449248805) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503145597) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29800079104) (Tr.node (17179869184, 29462187313) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525059233) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407797106) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524453171)`. -/
def tailBranch119994 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524453171) tailBranch119993 tailBranch112313

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31059106370)`. -/
def tailBranch120008 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31059106370) (Tr.node (17179869184, 30141808687) (Tr.node (17179869184,
    29595019447) (Tr.node (17179869184, 29449222903) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503139321) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29799583217) (Tr.node (17179869184, 29462091558) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525052179) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407794738) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524448750)`. -/
def tailBranch120009 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524448750) tailBranch120008 tailBranch112328

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31057860139)`. -/
def tailBranch120023 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31057860139) (Tr.node (17179869184, 30141806333) (Tr.node (17179869184,
    29594873354) (Tr.node (17179869184, 29449200281) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503133047) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29799152308) (Tr.node (17179869184, 29462003634) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525041033) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407793149) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33523588741)`. -/
def tailBranch120024 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33523588741) tailBranch120023 tailBranch112343

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31057164290)`. -/
def tailBranch120038 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31057164290) (Tr.node (17179869184, 30141803979) (Tr.node (17179869184,
    29594749646) (Tr.node (17179869184, 29449174386) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503123921) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29798721544) (Tr.node (17179869184, 29461907907) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525029889) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407790782) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33523584673)`. -/
def tailBranch120039 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33523584673) tailBranch120038 tailBranch112358

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31056858892)`. -/
def tailBranch120053 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31056858892) (Tr.node (17179869184, 30141802242) (Tr.node (17179869184,
    29594625969) (Tr.node (17179869184, 29449144997) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503111411) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29798351119) (Tr.node (17179869184, 29461812193) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525022838) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407789193) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33522482480)`. -/
def tailBranch120054 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33522482480) tailBranch120053 tailBranch112373

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31056553832)`. -/
def tailBranch120068 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31056553832) (Tr.node (17179869184, 30141800506) (Tr.node (17179869184,
    29594502323) (Tr.node (17179869184, 29449115612) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503098904) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29797980818) (Tr.node (17179869184, 29461716493) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525015788) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407787604) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33521383094)`. -/
def tailBranch120069 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33521383094) tailBranch120068 tailBranch112388

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31055861322)`. -/
def tailBranch120083 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31055861322) (Tr.node (17179869184, 30141783162) (Tr.node (17179869184,
    29594399172) (Tr.node (17179869184, 29449086231) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503086399) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29797550535) (Tr.node (17179869184, 29461612666) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525004653) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407785238) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33517279116)`. -/
def tailBranch120084 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33517279116) tailBranch120083 tailBranch112403

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31055556593)`. -/
def tailBranch120098 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31055556593) (Tr.node (17179869184, 30141781424) (Tr.node (17179869184,
    29594296048) (Tr.node (17179869184, 29449060347) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503077278) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29797055813) (Tr.node (17179869184, 29461508853) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524997605) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407781939) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33508290021)`. -/
def tailBranch120099 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33508290021) tailBranch120098 tailBranch112418

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31055482342)`. -/
def tailBranch120113 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31055482342) (Tr.node (17179869184, 30141779099) (Tr.node (17179869184,
    29594211544) (Tr.node (17179869184, 29449034466) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503068157) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29796492207) (Tr.node (17179869184, 29461413191) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524993714) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407778641) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33492563925)`. -/
def tailBranch120114 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33492563925) tailBranch120113 tailBranch112433

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31055408174)`. -/
def tailBranch120128 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31055408174) (Tr.node (17179869184, 30141776775) (Tr.node (17179869184,
    29594127061) (Tr.node (17179869184, 29449008589) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503059039) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29795928791) (Tr.node (17179869184, 29461317543) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524989823) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407775342) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33476877491)`. -/
def tailBranch120129 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33476877491) tailBranch120128 tailBranch112448

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31055334086)`. -/
def tailBranch120143 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31055334086) (Tr.node (17179869184, 30141757743) (Tr.node (17179869184,
    29594059331) (Tr.node (17179869184, 29448979224) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503052768) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29795292103) (Tr.node (17179869184, 29461229709) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524982781) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407770958) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33467927060)`. -/
def tailBranch120144 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33467927060) tailBranch120143 tailBranch112463

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31055031708)`. -/
def tailBranch120158 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31055031708) (Tr.node (17179869184, 30141755418) (Tr.node (17179869184,
    29593974896) (Tr.node (17179869184, 29448953352) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503046499) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29794729044) (Tr.node (17179869184, 29461149354) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524971662) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407765334) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33452338459)`. -/
def tailBranch120159 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33452338459) tailBranch120158 tailBranch112478

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31054957617)`. -/
def tailBranch120173 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31054957617) (Tr.node (17179869184, 30141753093) (Tr.node (17179869184,
    29593907196) (Tr.node (17179869184, 29448923994) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503037386) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29794235046) (Tr.node (17179869184, 29461061546) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524955541) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407760951) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33443418484)`. -/
def tailBranch120174 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33443418484) tailBranch120173 tailBranch112493

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31054883608)`. -/
def tailBranch120188 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31054883608) (Tr.node (17179869184, 30141750769) (Tr.node (17179869184,
    29593839513) (Tr.node (17179869184, 29448894640) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503028274) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29793741214) (Tr.node (17179869184, 29460973750) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524939423) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407756568) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33434520781)`. -/
def tailBranch120189 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33434520781) tailBranch120188 tailBranch112508

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31054582889)`. -/
def tailBranch120203 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31054582889) (Tr.node (17179869184, 30141749064) (Tr.node (17179869184,
    29593786704) (Tr.node (17179869184, 29448868778) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503015791) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29793247549) (Tr.node (17179869184, 29460878176) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524928309) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407753271) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33430401233)`. -/
def tailBranch120204 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33430401233) tailBranch120203 tailBranch112523

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31053903738)`. -/
def tailBranch120218 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31053903738) (Tr.node (17179869184, 30141731983) (Tr.node (17179869184,
    29593746921) (Tr.node (17179869184, 29448842918) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503006682) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29792818300) (Tr.node (17179869184, 29460790404) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524912199) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407750906) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33429232313)`. -/
def tailBranch120219 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33429232313) tailBranch120218 tailBranch112538

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31053603345)`. -/
def tailBranch120233 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31053603345) (Tr.node (17179869184, 30141683581) (Tr.node (17179869184,
    29593707148) (Tr.node (17179869184, 29448813576) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503000415) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29792324990) (Tr.node (17179869184, 29460694858) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524901088) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407747610) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33425142671)`. -/
def tailBranch120234 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33425142671) tailBranch120233 tailBranch112553

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31053303281)`. -/
def tailBranch120248 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31053303281) (Tr.node (17179869184, 30141635204) (Tr.node (17179869184,
    29593667385) (Tr.node (17179869184, 29448784237) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502994150) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29791831847) (Tr.node (17179869184, 29460599325) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524889980) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407744314) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33421063140)`. -/
def tailBranch120249 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33421063140) tailBranch120248 tailBranch112568

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31052627338)`. -/
def tailBranch120263 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31052627338) (Tr.node (17179869184, 30141539662) (Tr.node (17179869184,
    29593614640) (Tr.node (17179869184, 29448754902) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502990196) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29791402990) (Tr.node (17179869184, 29460511588) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524878874) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407741949) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33416993669)`. -/
def tailBranch120264 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33416993669) tailBranch120263 tailBranch112583

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31051952131)`. -/
def tailBranch120278 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31051952131) (Tr.node (17179869184, 30141381134) (Tr.node (17179869184,
    29593547091) (Tr.node (17179869184, 29448729054) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502983933) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29791033894) (Tr.node (17179869184, 29460431314) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524871837) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407740361) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33415821275)`. -/
def tailBranch120279 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33415821275) tailBranch120278 tailBranch112598

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31051652392)`. -/
def tailBranch120293 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31051652392) (Tr.node (17179869184, 30141143846) (Tr.node (17179869184,
    29593494369) (Tr.node (17179869184, 29448706472) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502977671) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29790605347) (Tr.node (17179869184, 29460358168) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524867943) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407737997) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33411780977)`. -/
def tailBranch120294 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33411780977) tailBranch120293 tailBranch112613

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31051352979)`. -/
def tailBranch120308 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31051352979) (Tr.node (17179869184, 30140906680) (Tr.node (17179869184,
    29593441660) (Tr.node (17179869184, 29448683894) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502971410) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29790176944) (Tr.node (17179869184, 29460285033) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524864050) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407735633) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33407750569)`. -/
def tailBranch120309 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33407750569) tailBranch120308 tailBranch112628

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31050680944)`. -/
def tailBranch120323 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31050680944) (Tr.node (17179869184, 30140575131) (Tr.node (17179869184,
    29593388964) (Tr.node (17179869184, 29448664359) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502962315) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29789684743) (Tr.node (17179869184, 29460211907) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524857019) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407732339) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33406576970)`. -/
def tailBranch120324 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33406576970) tailBranch120323 tailBranch112643

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31049488970)`. -/
def tailBranch120338 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31049488970) (Tr.node (17179869184, 30140338164) (Tr.node (17179869184,
    29593349243) (Tr.node (17179869184, 29448647647) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502949860) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29789192708) (Tr.node (17179869184, 29460145574) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524853127) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407729046) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33406550215)`. -/
def tailBranch120339 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33406550215) tailBranch120338 tailBranch112658

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31047630696)`. -/
def tailBranch120353 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31047630696) (Tr.node (17179869184, 30140179861) (Tr.node (17179869184,
    29593296577) (Tr.node (17179869184, 29448630938) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502940767) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29788632541) (Tr.node (17179869184, 29460085699) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524851453) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407724671) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33405387139)`. -/
def tailBranch120354 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33405387139) tailBranch120353 tailBranch112673

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31045774432)`. -/
def tailBranch120368 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31045774432) (Tr.node (17179869184, 30140021639) (Tr.node (17179869184,
    29593243925) (Tr.node (17179869184, 29448614230) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502931676) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29788072563) (Tr.node (17179869184, 29460025833) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524849779) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407720296) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33404226882)`. -/
def tailBranch120369 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33404226882) tailBranch120368 tailBranch112688

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31043920174)`. -/
def tailBranch120383 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31043920174) (Tr.node (17179869184, 30139926151) (Tr.node (17179869184,
    29593204227) (Tr.node (17179869184, 29448600124) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502919228) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29787580979) (Tr.node (17179869184, 29459959529) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524849399) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407715921) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33400289430)`. -/
def tailBranch120384 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33400289430) tailBranch120383 tailBranch112703

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31041257871)`. -/
def tailBranch120398 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31041257871) (Tr.node (17179869184, 30139830712) (Tr.node (17179869184,
    29593175653) (Tr.node (17179869184, 29448583421) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502902898) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29787153296) (Tr.node (17179869184, 29459899679) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524849020) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407712629) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33396361476)`. -/
def tailBranch120399 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33396361476) tailBranch120398 tailBranch112718

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31038598438)`. -/
def tailBranch120413 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31038598438) (Tr.node (17179869184, 30139782166) (Tr.node (17179869184,
    29593135978) (Tr.node (17179869184, 29448563903) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502890454) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29786725756) (Tr.node (17179869184, 29459845950) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524849017) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407708256) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33388058916)`. -/
def tailBranch120414 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33388058916) tailBranch120413 tailBranch112733

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31035941870)`. -/
def tailBranch120428 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31035941870) (Tr.node (17179869184, 30139733645) (Tr.node (17179869184,
    29593096313) (Tr.node (17179869184, 29448544387) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502878011) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29786298360) (Tr.node (17179869184, 29459792229) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524849013) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407703883) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33379776290)`. -/
def tailBranch120429 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33379776290) tailBranch120428 tailBranch112748

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31034093219)`. -/
def tailBranch120443 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31034093219) (Tr.node (17179869184, 30139685149) (Tr.node (17179869184,
    29593043743) (Tr.node (17179869184, 29448521839) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502861690) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29785930301) (Tr.node (17179869184, 29459744296) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524849009) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407698275) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33365563958)`. -/
def tailBranch120444 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33365563958) tailBranch120443 tailBranch112763

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31031443303)`. -/
def tailBranch120458 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31031443303) (Tr.node (17179869184, 30139589989) (Tr.node (17179869184,
    29593004095) (Tr.node (17179869184, 29448496039) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502845372) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29785617109) (Tr.node (17179869184, 29459696369) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524848463) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407691280) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33357308624)`. -/
def tailBranch120459 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33357308624) tailBranch120458 tailBranch112778

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31028796232)`. -/
def tailBranch120473 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31028796232) (Tr.node (17179869184, 30139541523) (Tr.node (17179869184,
    29592951555) (Tr.node (17179869184, 29448473496) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502824654) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29785304023) (Tr.node (17179869184, 29459648449) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524848459) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407682745) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33353385190)`. -/
def tailBranch120474 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33353385190) tailBranch120473 tailBranch112793

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31026152000)`. -/
def tailBranch120488 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31026152000) (Tr.node (17179869184, 30139493081) (Tr.node (17179869184,
    29592899029) (Tr.node (17179869184, 29448450956) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502803939) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29784991042) (Tr.node (17179869184, 29459600536) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524848455) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407674211) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33349471087)`. -/
def tailBranch120489 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33349471087) tailBranch120488 tailBranch112808

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31022569011)`. -/
def tailBranch120503 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31022569011) (Tr.node (17179869184, 30139398123) (Tr.node (17179869184,
    29592846515) (Tr.node (17179869184, 29448431451) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502787627) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29784728405) (Tr.node (17179869184, 29459546856) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524848078) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407665677) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33348275632)`. -/
def tailBranch120504 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33348275632) tailBranch120503 tailBranch112823

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31017907401)`. -/
def tailBranch120518 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31017907401) (Tr.node (17179869184, 30139349711) (Tr.node (17179869184,
    29592806898) (Tr.node (17179869184, 29448408916) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502775193) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29784511670) (Tr.node (17179869184, 29459498956) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524848074) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407657145) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33344388300)`. -/
def tailBranch120519 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33344388300) tailBranch120518 tailBranch112838

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31014330992)`. -/
def tailBranch120533 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31014330992) (Tr.node (17179869184, 30139254877) (Tr.node (17179869184,
    29592754414) (Tr.node (17179869184, 29448389415) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502766109) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29784336407) (Tr.node (17179869184, 29459445292) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524848070) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407650153) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33340510147)`. -/
def tailBranch120534 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33340510147) tailBranch120533 tailBranch112853

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31010758401)`. -/
def tailBranch120548 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31010758401) (Tr.node (17179869184, 30139160091) (Tr.node (17179869184,
    29592701943) (Tr.node (17179869184, 29448369917) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502757027) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29784161202) (Tr.node (17179869184, 29459391636) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524848066) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407643162) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33336641130)`. -/
def tailBranch120549 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33336641130) tailBranch120548 tailBranch112868

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31008123646)`. -/
def tailBranch120563 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31008123646) (Tr.node (17179869184, 30139003561) (Tr.node (17179869184,
    29592662349) (Tr.node (17179869184, 29448347391) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502747947) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783944715) (Tr.node (17179869184, 29459343754) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524847689) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407637558) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33332781206)`. -/
def tailBranch120564 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33332781206) tailBranch120563 tailBranch112883

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31006282673)`. -/
def tailBranch120578 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31006282673) (Tr.node (17179869184, 30138847110) (Tr.node (17179869184,
    29592609908) (Tr.node (17179869184, 29448321622) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502741689) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783769614) (Tr.node (17179869184, 29459301317) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524847686) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407630569) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33331581828)`. -/
def tailBranch120579 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33331581828) tailBranch120578 tailBranch112898

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31003654443)`. -/
def tailBranch120593 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31003654443) (Tr.node (17179869184, 30138613678) (Tr.node (17179869184,
    29592542825) (Tr.node (17179869184, 29448295856) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502732612) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783631490) (Tr.node (17179869184, 29459258886) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524847142) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407622042) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33327747910)`. -/
def tailBranch120594 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33327747910) tailBranch120593 tailBranch112913

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31001029008)`. -/
def tailBranch120608 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31001029008) (Tr.node (17179869184, 30138380364) (Tr.node (17179869184,
    29592475759) (Tr.node (17179869184, 29448270093) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502723536) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783493413) (Tr.node (17179869184, 29459216462) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524846599) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407613516) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33323922939)`. -/
def tailBranch120609 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33323922939) tailBranch120608 tailBranch112928

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30999192376)`. -/
def tailBranch120623 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30999192376) (Tr.node (17179869184, 30138224082) (Tr.node (17179869184,
    29592392268) (Tr.node (17179869184, 29448244333) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502717281) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783355382) (Tr.node (17179869184, 29459168609) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524844606) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407606528) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33322723151)`. -/
def tailBranch120624 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33322723151) tailBranch120623 tailBranch112943

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30998002771)`. -/
def tailBranch120638 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30998002771) (Tr.node (17179869184, 30137991048) (Tr.node (17179869184,
    29592308797) (Tr.node (17179869184, 29448221820) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502713322) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783249885) (Tr.node (17179869184, 29459115005) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524840253) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407598004) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33322666058)`. -/
def tailBranch120639 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33322666058) tailBranch120638 tailBranch112958

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30996170789)`. -/
def tailBranch120653 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30996170789) (Tr.node (17179869184, 30137666084) (Tr.node (17179869184,
    29592207123) (Tr.node (17179869184, 29448202334) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502711136) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783172539) (Tr.node (17179869184, 29459067166) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524832632) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407589481) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33322289677)`. -/
def tailBranch120654 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33322289677) tailBranch120653 tailBranch112973

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30994340747)`. -/
def tailBranch120668 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30994340747) (Tr.node (17179869184, 30137341284) (Tr.node (17179869184,
    29592105474) (Tr.node (17179869184, 29448182851) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502708951) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783095219) (Tr.node (17179869184, 29459019333) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524825013) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407580959) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33321914165)`. -/
def tailBranch120669 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33321914165) tailBranch120668 tailBranch112988

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30992512641)`. -/
def tailBranch120683 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30992512641) (Tr.node (17179869184, 30136909534) (Tr.node (17179869184,
    29591983848) (Tr.node (17179869184, 29448166176) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502704995) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783041659) (Tr.node (17179869184, 29458965753) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524817395) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407573974) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33319787380)`. -/
def tailBranch120684 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33319787380) tailBranch120683 tailBranch113003

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30991326247)`. -/
def tailBranch120698 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30991326247) (Tr.node (17179869184, 30136585013) (Tr.node (17179869184,
    29591862252) (Tr.node (17179869184, 29448146698) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502701039) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782964399) (Tr.node (17179869184, 29458906102) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524813044) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407568374) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33314497303)`. -/
def tailBranch120699 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33314497303) tailBranch120698 tailBranch113018

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30990642460)`. -/
def tailBranch120713 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30990642460) (Tr.node (17179869184, 30136260658) (Tr.node (17179869184,
    29591718910) (Tr.node (17179869184, 29448130027) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502698854) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782910869) (Tr.node (17179869184, 29458852536) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524808694) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407564005) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33304651422)`. -/
def tailBranch120714 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33304651422) tailBranch120713 tailBranch113033

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30989959394)`. -/
def tailBranch120728 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30989959394) (Tr.node (17179869184, 30135936467) (Tr.node (17179869184,
    29591575604) (Tr.node (17179869184, 29448113357) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502696669) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782857356) (Tr.node (17179869184, 29458798978) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524804345) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407559636) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33294828098)`. -/
def tailBranch120729 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33294828098) tailBranch120728 tailBranch113048

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30988777947)`. -/
def tailBranch120743 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30988777947) (Tr.node (17179869184, 30135703961) (Tr.node (17179869184,
    29591408789) (Tr.node (17179869184, 29448099275) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502694485) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782803861) (Tr.node (17179869184, 29458751175) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524802351) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407556345) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33289556689)`. -/
def tailBranch120744 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33289556689) tailBranch120743 tailBranch113063

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30987597742)`. -/
def tailBranch120758 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30987597742) (Tr.node (17179869184, 30135380149) (Tr.node (17179869184,
    29591265548) (Tr.node (17179869184, 29448085194) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502693548) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782769718) (Tr.node (17179869184, 29458708799) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524800357) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407553980) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33279790070)`. -/
def tailBranch120759 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33279790070) tailBranch120758 tailBranch113078

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30985786349)`. -/
def tailBranch120773 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30985786349) (Tr.node (17179869184, 30135056500) (Tr.node (17179869184,
    29591122343) (Tr.node (17179869184, 29448068532) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502691365) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782716266) (Tr.node (17179869184, 29458671521) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524798364) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407550690) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33264182941)`. -/
def tailBranch120774 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33264182941) tailBranch120773 tailBranch113093

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30983976858)`. -/
def tailBranch120788 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30983976858) (Tr.node (17179869184, 30134733015) (Tr.node (17179869184,
    29590979174) (Tr.node (17179869184, 29448051871) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502689182) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782662831) (Tr.node (17179869184, 29458634249) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524796372) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407547401) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33248611244)`. -/
def tailBranch120789 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33248611244) tailBranch120788 tailBranch113108

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30982799184)`. -/
def tailBranch120803 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30982799184) (Tr.node (17179869184, 30134303473) (Tr.node (17179869184,
    29590836041) (Tr.node (17179869184, 29448032413) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502688246) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782585812) (Tr.node (17179869184, 29458601745) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524794379) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407545037) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33233074816)`. -/
def tailBranch120804 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33233074816) tailBranch120803 tailBranch113123

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30981622743)`. -/
def tailBranch120818 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30981622743) (Tr.node (17179869184, 30133980265) (Tr.node (17179869184,
    29590714645) (Tr.node (17179869184, 29448015756) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502686064) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782480927) (Tr.node (17179869184, 29458569246) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524792388) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407543444) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33210438793)`. -/
def tailBranch120819 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33210438793) tailBranch120818 tailBranch113138

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30979820390)`. -/
def tailBranch120833 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30979820390) (Tr.node (17179869184, 30133748211) (Tr.node (17179869184,
    29590571588) (Tr.node (17179869184, 29448001683) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502683882) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782403950) (Tr.node (17179869184, 29458541188) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524788048) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407541081) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33179412200)`. -/
def tailBranch120834 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33179412200) tailBranch120833 tailBranch113153

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30978019920)`. -/
def tailBranch120848 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30978019920) (Tr.node (17179869184, 30133516274) (Tr.node (17179869184,
    29590428567) (Tr.node (17179869184, 29447987611) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502681701) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782326999) (Tr.node (17179869184, 29458513133) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524783709) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407538717) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33148455408)`. -/
def tailBranch120849 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33148455408) tailBranch120848 tailBranch113168

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30976845997)`. -/
def tailBranch120863 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30976845997) (Tr.node (17179869184, 30133193654) (Tr.node (17179869184,
    29590262130) (Tr.node (17179869184, 29447973541) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502677756) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782273618) (Tr.node (17179869184, 29458485083) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524781717) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407535430) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33125937026)`. -/
def tailBranch120864 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33125937026) tailBranch120863 tailBranch113183

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30975050005)`. -/
def tailBranch120878 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30975050005) (Tr.node (17179869184, 30132765539) (Tr.node (17179869184,
    29590119174) (Tr.node (17179869184, 29447961834) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502675576) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782220255) (Tr.node (17179869184, 29458452604) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524779726) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407532143) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33110488313)`. -/
def tailBranch120879 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33110488313) tailBranch120878 tailBranch113198

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30972501897)`. -/
def tailBranch120893 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30972501897) (Tr.node (17179869184, 30132217157) (Tr.node (17179869184,
    29589997904) (Tr.node (17179869184, 29447950129) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502674639) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782186140) (Tr.node (17179869184, 29458415374) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524775391) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407529780) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33100758570)`. -/
def tailBranch120894 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33100758570) tailBranch120893 tailBranch113213

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30969956441)`. -/
def tailBranch120908 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30969956441) (Tr.node (17179869184, 30131669052) (Tr.node (17179869184,
    29589876663) (Tr.node (17179869184, 29447938426) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502673703) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782152037) (Tr.node (17179869184, 29458378150) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524771056) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407527417) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33091050522)`. -/
def tailBranch120909 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33091050522) tailBranch120908 tailBranch113228

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30967413633)`. -/
def tailBranch120923 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30967413633) (Tr.node (17179869184, 30130986095) (Tr.node (17179869184,
    29589775305) (Tr.node (17179869184, 29447924364) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502671524) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782098741) (Tr.node (17179869184, 29458340931) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524769066) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407525055) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33075732997)`. -/
def tailBranch120924 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33075732997) tailBranch120923 tailBranch113243

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30965622966)`. -/
def tailBranch120938 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30965622966) (Tr.node (17179869184, 30130438478) (Tr.node (17179869184,
    29589692043) (Tr.node (17179869184, 29447907727) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502667585) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782064654) (Tr.node (17179869184, 29458308469) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524767075) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407523463) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33060449472)`. -/
def tailBranch120939 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33060449472) tailBranch120938 tailBranch113258

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30963834157)`. -/
def tailBranch120953 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30963834157) (Tr.node (17179869184, 30130011155) (Tr.node (17179869184,
    29589590741) (Tr.node (17179869184, 29447888299) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502665406) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782011401) (Tr.node (17179869184, 29458271261) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524762745) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407521101) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33050783892)`. -/
def tailBranch120954 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33050783892) tailBranch120953 tailBranch113273

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30962047202)`. -/
def tailBranch120968 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30962047202) (Tr.node (17179869184, 30129584048) (Tr.node (17179869184,
    29589489463) (Tr.node (17179869184, 29447868874) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502663227) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781958165) (Tr.node (17179869184, 29458234058) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524758415) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407518740) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33041139671)`. -/
def tailBranch120969 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33041139671) tailBranch120968 tailBranch113288

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30959517453)`. -/
def tailBranch120983 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30959517453) (Tr.node (17179869184, 30129157155) (Tr.node (17179869184,
    29589406255) (Tr.node (17179869184, 29447846444) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502659291) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781924101) (Tr.node (17179869184, 29458191789) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524750848) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407517149) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33035797925)`. -/
def tailBranch120984 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33035797925) tailBranch120983 tailBranch113303

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30956118072)`. -/
def tailBranch120998 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30956118072) (Tr.node (17179869184, 30128835356) (Tr.node (17179869184,
    29589305032) (Tr.node (17179869184, 29447824017) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502657113) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781870908) (Tr.node (17179869184, 29458149526) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524746519) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407516177) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33033486242)`. -/
def tailBranch120999 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33033486242) tailBranch120998 tailBranch113318

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30953592718)`. -/
def tailBranch121013 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30953592718) (Tr.node (17179869184, 30128408948) (Tr.node (17179869184,
    29589221860) (Tr.node (17179869184, 29447798370) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502653178) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781817732) (Tr.node (17179869184, 29458112337) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524744529) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407515671) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33028175929)`. -/
def tailBranch121014 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33028175929) tailBranch121013 tailBranch113333

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30951069972)`. -/
def tailBranch121028 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30951069972) (Tr.node (17179869184, 30127982754) (Tr.node (17179869184,
    29589138709) (Tr.node (17179869184, 29447772727) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502649244) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781764574) (Tr.node (17179869184, 29458075154) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524742539) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407515166) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33022877248)`. -/
def tailBranch121029 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33022877248) tailBranch121028 tailBranch113348

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30949288737)`. -/
def tailBranch121043 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30949288737) (Tr.node (17179869184, 30127661341) (Tr.node (17179869184,
    29589055579) (Tr.node (17179869184, 29447743649) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502647066) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781730539) (Tr.node (17179869184, 29458042719) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524741990) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407514977) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33013391592)`. -/
def tailBranch121044 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33013391592) tailBranch121043 tailBranch113363

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30948119170)`. -/
def tailBranch121058 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30948119170) (Tr.node (17179869184, 30127235631) (Tr.node (17179869184,
    29588954470) (Tr.node (17179869184, 29447718012) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502646130) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781677423) (Tr.node (17179869184, 29458014705) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524740002) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407514787) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33008108202)`. -/
def tailBranch121059 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33008108202) tailBranch121058 tailBranch113378

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30947432225)`. -/
def tailBranch121073 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30947432225) (Tr.node (17179869184, 30126691119) (Tr.node (17179869184,
    29588871377) (Tr.node (17179869184, 29447688942) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502645918) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781601014) (Tr.node (17179869184, 29457990790) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524738013) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407514597) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33002836309)`. -/
def tailBranch121074 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33002836309) tailBranch121073 tailBranch113393

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30946745985)`. -/
def tailBranch121088 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30946745985) (Tr.node (17179869184, 30126146880) (Tr.node (17179869184,
    29588788303) (Tr.node (17179869184, 29447659876) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502645706) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781524632) (Tr.node (17179869184, 29457966877) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524736026) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407514408) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32997575865)`. -/
def tailBranch121089 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32997575865) tailBranch121088 tailBranch113408

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30945581141)`. -/
def tailBranch121103 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30945581141) (Tr.node (17179869184, 30125721697) (Tr.node (17179869184,
    29588721463) (Tr.node (17179869184, 29447627164) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502645494) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781420772) (Tr.node (17179869184, 29457946736) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524735476) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407513903) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32988203348)`. -/
def tailBranch121104 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32988203348) tailBranch121103 tailBranch113423

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30943813175)`. -/
def tailBranch121118 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30943813175) (Tr.node (17179869184, 30125296727) (Tr.node (17179869184,
    29588654640) (Tr.node (17179869184, 29447590593) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502645492) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781344431) (Tr.node (17179869184, 29457930042) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524734927) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407512932) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32982958025)`. -/
def tailBranch121119 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32982958025) tailBranch121118 tailBranch113438

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30942047022)`. -/
def tailBranch121133 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30942047022) (Tr.node (17179869184, 30124975939) (Tr.node (17179869184,
    29588571637) (Tr.node (17179869184, 29447549947) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502645185) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781240650) (Tr.node (17179869184, 29457913350) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524734921) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407511345) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32973636069)`. -/
def tailBranch121134 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32973636069) tailBranch121133 tailBranch113453

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30940282677)`. -/
def tailBranch121148 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30940282677) (Tr.node (17179869184, 30124655312) (Tr.node (17179869184,
    29588488654) (Tr.node (17179869184, 29447509307) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502644878) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781136903) (Tr.node (17179869184, 29457896661) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524734916) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407509757) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32964334182)`. -/
def tailBranch121149 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32964334182) tailBranch121148 tailBranch113468

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30939120941)`. -/
def tailBranch121163 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30939120941) (Tr.node (17179869184, 30124424072) (Tr.node (17179869184,
    29588387758) (Tr.node (17179869184, 29447468671) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502643753) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781033190) (Tr.node (17179869184, 29457876533) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524734367) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407507402) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32949840297)`. -/
def tailBranch121164 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32949840297) tailBranch121163 tailBranch113483

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30938435519)`. -/
def tailBranch121178 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30938435519) (Tr.node (17179869184, 30124103813) (Tr.node (17179869184,
    29588286886) (Tr.node (17179869184, 29447423750) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502643447) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780897898) (Tr.node (17179869184, 29457852645) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524732385) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407504128) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32940568365)`. -/
def tailBranch121179 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32940568365) tailBranch121178 tailBranch113498

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30937276704)`. -/
def tailBranch121193 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30937276704) (Tr.node (17179869184, 30123872763) (Tr.node (17179869184,
    29588166372) (Tr.node (17179869184, 29447383123) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502642322) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780794244) (Tr.node (17179869184, 29457832522) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524730402) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407500854) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32926148803)`. -/
def tailBranch121194 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32926148803) tailBranch121193 tailBranch113513

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30936119070)`. -/
def tailBranch121208 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30936119070) (Tr.node (17179869184, 30123641829) (Tr.node (17179869184,
    29588045887) (Tr.node (17179869184, 29447342502) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502641198) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780690624) (Tr.node (17179869184, 29457812402) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524728420) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407497581) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32911760019)`. -/
def tailBranch121209 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32911760019) tailBranch121208 tailBranch113528

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30934962616)`. -/
def tailBranch121223 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30934962616) (Tr.node (17179869184, 30123322145) (Tr.node (17179869184,
    29587904035) (Tr.node (17179869184, 29447297598) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502638744) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780614401) (Tr.node (17179869184, 29457792284) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524724116) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407495227) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32902527804)`. -/
def tailBranch121224 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32902527804) tailBranch121223 tailBranch113543

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30933213076)`. -/
def tailBranch121238 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30933213076) (Tr.node (17179869184, 30123091400) (Tr.node (17179869184,
    29587783605) (Tr.node (17179869184, 29447252700) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502636291) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780561363) (Tr.node (17179869184, 29457768411) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524722134) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407491954) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32888212262)`. -/
def tailBranch121239 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32888212262) tailBranch121238 tailBranch113558

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30932058432)`. -/
def tailBranch121253 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30932058432) (Tr.node (17179869184, 30122860770) (Tr.node (17179869184,
    29587682835) (Tr.node (17179869184, 29447203306) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502635167) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780527306) (Tr.node (17179869184, 29457740463) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524721585) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407488682) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32879009580)`. -/
def tailBranch121254 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32879009580) tailBranch121253 tailBranch113573

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30930904961)`. -/
def tailBranch121268 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30930904961) (Tr.node (17179869184, 30122630255) (Tr.node (17179869184,
    29587582090) (Tr.node (17179869184, 29447153919) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502634043) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780493261) (Tr.node (17179869184, 29457712519) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524721036) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407485411) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32869826376)`. -/
def tailBranch121269 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32869826376) tailBranch121268 tailBranch113588

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30929162073)`. -/
def tailBranch121283 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30929162073) (Tr.node (17179869184, 30122399855) (Tr.node (17179869184,
    29587461759) (Tr.node (17179869184, 29447099824) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502633736) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780459226) (Tr.node (17179869184, 29457680180) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524719056) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407481071) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32864600940)`. -/
def tailBranch121284 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32864600940) tailBranch121283 tailBranch113603

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30928010403)`. -/
def tailBranch121298 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30928010403) (Tr.node (17179869184, 30122081156) (Tr.node (17179869184,
    29587361058) (Tr.node (17179869184, 29447045736) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502632613) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780406279) (Tr.node (17179869184, 29457652243) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524717077) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407477800) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32855465888)`. -/
def tailBranch121299 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32855465888) tailBranch121298 tailBranch113618

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30927327082)`. -/
def tailBranch121313 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30927327082) (Tr.node (17179869184, 30121850944) (Tr.node (17179869184,
    29587260383) (Tr.node (17179869184, 29446996366) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502632306) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780372261) (Tr.node (17179869184, 29457628384) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524712782) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407473462) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32846350048)`. -/
def tailBranch121314 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32846350048) tailBranch121313 tailBranch113633

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30926644452)`. -/
def tailBranch121328 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30926644452) (Tr.node (17179869184, 30121620847) (Tr.node (17179869184,
    29587159732) (Tr.node (17179869184, 29446947001) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631999) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780338255) (Tr.node (17179869184, 29457604529) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524708488) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407469125) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32837253338)`. -/
def tailBranch121329 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32837253338) tailBranch121328 tailBranch113648

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30925497339)`. -/
def tailBranch121343 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30925497339) (Tr.node (17179869184, 30121464742) (Tr.node (17179869184,
    29587076940) (Tr.node (17179869184, 29446892934) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631996) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780285374) (Tr.node (17179869184, 29457584428) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524704194) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407465854) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32828175679)`. -/
def tailBranch121344 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32828175679) tailBranch121343 tailBranch113663

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30924351384)`. -/
def tailBranch121358 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30924351384) (Tr.node (17179869184, 30121368268) (Tr.node (17179869184,
    29586976343) (Tr.node (17179869184, 29446833952) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631788) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780232510) (Tr.node (17179869184, 29457567759) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524702215) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407461518) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32822976804)`. -/
def tailBranch121359 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32822976804) tailBranch121358 tailBranch113678

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30923670003)`. -/
def tailBranch121373 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30923670003) (Tr.node (17179869184, 30121317107) (Tr.node (17179869184,
    29586893587) (Tr.node (17179869184, 29446769842) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631580) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780198526) (Tr.node (17179869184, 29457554201) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524697924) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407455965) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32813946156)`. -/
def tailBranch121374 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32813946156) tailBranch121373 tailBranch113693

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30922989309)`. -/
def tailBranch121388 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30922989309) (Tr.node (17179869184, 30121265972) (Tr.node (17179869184,
    29586810852) (Tr.node (17179869184, 29446705739) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631372) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780164553) (Tr.node (17179869184, 29457540645) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524693634) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407450412) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32804934303)`. -/
def tailBranch121389 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32804934303) tailBranch121388 tailBranch113708

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30921847866)`. -/
def tailBranch121403 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30921847866) (Tr.node (17179869184, 30121245847) (Tr.node (17179869184,
    29586710338) (Tr.node (17179869184, 29446646777) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631370) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780111755) (Tr.node (17179869184, 29457527091) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524691655) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407446077) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32799754090)`. -/
def tailBranch121404 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32799754090) tailBranch121403 tailBranch113723

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30921168136)`. -/
def tailBranch121418 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30921168136) (Tr.node (17179869184, 30121194781) (Tr.node (17179869184,
    29586590329) (Tr.node (17179869184, 29446582691) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631063) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780058975) (Tr.node (17179869184, 29457510433) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524687367) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407442808) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32797342132)`. -/
def tailBranch121419 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32797342132) tailBranch121418 tailBranch113738

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30920029508)`. -/
def tailBranch121433 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30920029508) (Tr.node (17179869184, 30121098675) (Tr.node (17179869184,
    29586470349) (Tr.node (17179869184, 29446518613) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631061) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780025025) (Tr.node (17179869184, 29457493778) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524685389) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407440455) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32792190115)`. -/
def tailBranch121434 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32792190115) tailBranch121433 tailBranch113753

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30918892023)`. -/
def tailBranch121448 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30918892023) (Tr.node (17179869184, 30121002617) (Tr.node (17179869184,
    29586350399) (Tr.node (17179869184, 29446454543) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502631059) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779991086) (Tr.node (17179869184, 29457477125) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524683411) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407438102) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32787048732)`. -/
def tailBranch121449 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32787048732) tailBranch121448 tailBranch113768

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30918213536)`. -/
def tailBranch121463 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30918213536) (Tr.node (17179869184, 30120847523) (Tr.node (17179869184,
    29586249970) (Tr.node (17179869184, 29446395608) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502630851) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779971822) (Tr.node (17179869184, 29457463577) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524682860) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407435749) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32784642515)`. -/
def tailBranch121464 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32784642515) tailBranch121463 tailBranch113783

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30917078845)`. -/
def tailBranch121478 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30917078845) (Tr.node (17179869184, 30120751535) (Tr.node (17179869184,
    29586167324) (Tr.node (17179869184, 29446341593) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502629930) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779963100) (Tr.node (17179869184, 29457452813) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524682309) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407434162) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32782241245)`. -/
def tailBranch121479 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32782241245) tailBranch121478 tailBranch113798

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30915945290)`. -/
def tailBranch121493 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30915945290) (Tr.node (17179869184, 30120655593) (Tr.node (17179869184,
    29586066949) (Tr.node (17179869184, 29446292282) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502627788) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779960794) (Tr.node (17179869184, 29457444513) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524682303) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407433190) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32777144720)`. -/
def tailBranch121494 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32777144720) tailBranch121493 tailBranch113813

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30914812869)`. -/
def tailBranch121508 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30914812869) (Tr.node (17179869184, 30120559699) (Tr.node (17179869184,
    29585966600) (Tr.node (17179869184, 29446242977) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502625646) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779958489) (Tr.node (17179869184, 29457436215) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524682297) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407432218) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32772058629)`. -/
def tailBranch121509 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32772058629) tailBranch121508 tailBranch113828

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30914135901)`. -/
def tailBranch121523 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30914135901) (Tr.node (17179869184, 30120463852) (Tr.node (17179869184,
    29585846822) (Tr.node (17179869184, 29446198160) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502624725) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779949781) (Tr.node (17179869184, 29457430059) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524681956) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407430631) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32769663118)`. -/
def tailBranch121524 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32769663118) tailBranch121523 tailBranch113843

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30913797305)`. -/
def tailBranch121538 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30913797305) (Tr.node (17179869184, 30120309272) (Tr.node (17179869184,
    29585746517) (Tr.node (17179869184, 29446148868) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502622585) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779941076) (Tr.node (17179869184, 29457423904) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524680401) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407428280) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32767272492)`. -/
def tailBranch121539 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32767272492) tailBranch121538 tailBranch113858

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30913122080)`. -/
def tailBranch121553 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30913122080) (Tr.node (17179869184, 30120213494) (Tr.node (17179869184,
    29585646237) (Tr.node (17179869184, 29446104062) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502621664) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779932374) (Tr.node (17179869184, 29457419572) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524680060) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407426694) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32762230327)`. -/
def tailBranch121554 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32762230327) tailBranch121553 tailBranch113873

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30912447528)`. -/
def tailBranch121568 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30912447528) (Tr.node (17179869184, 30120117763) (Tr.node (17179869184,
    29585545981) (Tr.node (17179869184, 29446059260) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502620743) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779923675) (Tr.node (17179869184, 29457415240) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524679719) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407425108) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32757198399)`. -/
def tailBranch121569 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32757198399) tailBranch121568 tailBranch113888

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30912109387)`. -/
def tailBranch121583 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30912109387) (Tr.node (17179869184, 30120066750) (Tr.node (17179869184,
    29585445750) (Tr.node (17179869184, 29446009987) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502619823) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779921368) (Tr.node (17179869184, 29457412411) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524679713) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407422758) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32754813550)`. -/
def tailBranch121584 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32754813550) tailBranch121583 tailBranch113903

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30911436565)`. -/
def tailBranch121598 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30911436565) (Tr.node (17179869184, 30119971140) (Tr.node (17179869184,
    29585363232) (Tr.node (17179869184, 29445965197) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502619615) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779912677) (Tr.node (17179869184, 29457409583) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524679372) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407420409) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32749808279)`. -/
def tailBranch121599 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32749808279) tailBranch121598 tailBranch113918

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30910316054)`. -/
def tailBranch121613 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30910316054) (Tr.node (17179869184, 30119817101) (Tr.node (17179869184,
    29585263055) (Tr.node (17179869184, 29445920411) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502618695) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779893526) (Tr.node (17179869184, 29457405253) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524679031) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407418823) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32744813111)`. -/
def tailBranch121614 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32744813111) tailBranch121613 tailBranch113933

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30909196653)`. -/
def tailBranch121628 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30909196653) (Tr.node (17179869184, 30119663138) (Tr.node (17179869184,
    29585162902) (Tr.node (17179869184, 29445875632) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502617775) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779874381) (Tr.node (17179869184, 29457400924) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524678691) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407417237) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32739828003)`. -/
def tailBranch121629 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32739828003) tailBranch121628 tailBranch113948

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30908525056)`. -/
def tailBranch121643 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30908525056) (Tr.node (17179869184, 30119437033) (Tr.node (17179869184,
    29585043398) (Tr.node (17179869184, 29445835117) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502616856) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779865693) (Tr.node (17179869184, 29457398096) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524677140) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407414889) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32737449453)`. -/
def tailBranch121644 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32737449453) tailBranch121643 tailBranch113963

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30908186943)`. -/
def tailBranch121658 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30908186943) (Tr.node (17179869184, 30119211040) (Tr.node (17179869184,
    29584902846) (Tr.node (17179869184, 29445790349) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502616647) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779846565) (Tr.node (17179869184, 29457395269) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524673507) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407413303) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32732490496)`. -/
def tailBranch121659 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32732490496) tailBranch121658 tailBranch113978

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30907517058)`. -/
def tailBranch121673 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30907517058) (Tr.node (17179869184, 30119057240) (Tr.node (17179869184,
    29584783396) (Tr.node (17179869184, 29445749844) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502616645) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779812939) (Tr.node (17179869184, 29457392442) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524671957) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407412331) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32724029700)`. -/
def tailBranch121674 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32724029700) tailBranch121673 tailBranch113993

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30906847835)`. -/
def tailBranch121688 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30906847835) (Tr.node (17179869184, 30118903515) (Tr.node (17179869184,
    29584663975) (Tr.node (17179869184, 29445709344) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502616643) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779779324) (Tr.node (17179869184, 29457389615) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524670408) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407411360) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32715585808)`. -/
def tailBranch121689 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32715585808) tailBranch121688 tailBranch114008

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30906510179)`. -/
def tailBranch121703 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30906510179) (Tr.node (17179869184, 30118808031) (Tr.node (17179869184,
    29584523537) (Tr.node (17179869184, 29445668849) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502616342) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779727176) (Tr.node (17179869184, 29457387970) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524670067) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407410852) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32710644406)`. -/
def tailBranch121704 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32710644406) tailBranch121703 tailBranch114023

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30906172856)`. -/
def tailBranch121718 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30906172856) (Tr.node (17179869184, 30118654489) (Tr.node (17179869184,
    29584383133) (Tr.node (17179869184, 29445624104) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502616340) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779693577) (Tr.node (17179869184, 29457385144) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524668518) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407409881) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32708264387)`. -/
def tailBranch121719 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32708264387) tailBranch121718 tailBranch114038

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30906054084)`. -/
def tailBranch121733 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30906054084) (Tr.node (17179869184, 30118559074) (Tr.node (17179869184,
    29584263790) (Tr.node (17179869184, 29445579365) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502616039) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779674460) (Tr.node (17179869184, 29457380821) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524664891) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407408910) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32703348586)`. -/
def tailBranch121734 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32703348586) tailBranch121733 tailBranch114053

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30905935429)`. -/
def tailBranch121748 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30905935429) (Tr.node (17179869184, 30118463705) (Tr.node (17179869184,
    29584144476) (Tr.node (17179869184, 29445534631) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502615738) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779655349) (Tr.node (17179869184, 29457376498) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524661264) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407407938) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32698442530)`. -/
def tailBranch121749 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32698442530) tailBranch121748 tailBranch114068

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30905816890)`. -/
def tailBranch121763 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30905816890) (Tr.node (17179869184, 30118310452) (Tr.node (17179869184,
    29584004186) (Tr.node (17179869184, 29445485439) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502615438) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779646651) (Tr.node (17179869184, 29457373673) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524659716) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407407431) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32696068409)`. -/
def tailBranch121764 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32696068409) tailBranch121763 tailBranch114083

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30905481696)`. -/
def tailBranch121778 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30905481696) (Tr.node (17179869184, 30118085729) (Tr.node (17179869184,
    29583841234) (Tr.node (17179869184, 29445431577) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502615137) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779644317) (Tr.node (17179869184, 29457372028) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524656091) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407406460) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32691187588)`. -/
def tailBranch121779 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32691187588) tailBranch121778 tailBranch114098

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30905363231)`. -/
def tailBranch121793 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30905363231) (Tr.node (17179869184, 30117861116) (Tr.node (17179869184,
    29583653936) (Tr.node (17179869184, 29445372836) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502615135) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779635627) (Tr.node (17179869184, 29457369204) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524649522) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407404877) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32686316385)`. -/
def tailBranch121794 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32686316385) tailBranch121793 tailBranch114113

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30905244883)`. -/
def tailBranch121808 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30905244883) (Tr.node (17179869184, 30117636612) (Tr.node (17179869184,
    29583466683) (Tr.node (17179869184, 29445314102) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502615133) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779626940) (Tr.node (17179869184, 29457366381) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524642953) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407403294) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32681454761)`. -/
def tailBranch121809 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32681454761) tailBranch121808 tailBranch114128

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30905232772)`. -/
def tailBranch121823 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30905232772) (Tr.node (17179869184, 30117327263) (Tr.node (17179869184,
    29583253417) (Tr.node (17179869184, 29445250280) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502614832) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779618256) (Tr.node (17179869184, 29457364736) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524639330) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407402323) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32673236257)`. -/
def tailBranch121824 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32673236257) tailBranch121823 tailBranch114143

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 30905217529)`. -/
def tailBranch121838 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 30905217529) (Tr.node (17179869184, 30116919601) (Tr.node (17179869184,
    29583012459) (Tr.node (17179869184, 29445186465) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502613732) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29779599207) (Tr.node (17179869184, 29457363953) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524637781) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407401816) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32668387953)`. -/
def tailBranch121839 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32668387953) tailBranch121838 tailBranch114158

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch121853 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30905090426) (Tr.node (17179869184, 29779590526) (Tr.node
    (17179869184, 29457363716) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524637438) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407401622) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30116400198) (Tr.node (17179869184, 29502611329) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29582771559) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29445127752) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch121854 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch114173 tailBranch121853

end TernaryGoldbach.MinorArcs.G2TailNum
