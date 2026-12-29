/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NominalWPPReplayChunk016Compact001Part001

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NominalWPPReplayChunk016Compact001Part002`. -/


section

namespace NFChoice.DirectNominalPrf.WPPReplay

open scoped Fol
open NFChoice.Foundation
open NFChoice.SemanticCore
open NFChoice.ReplaySupport
open NFChoice.Compiler.CompactSourceSyntax

/-- Stage 1 of the certificate `gWecutisochainndv`, deriving `p0000` through `p0014`. -/
@[expose]
noncomputable def gWecutisochainndvStage1 (x y v u : Var) (D R S : Class) (f g : Var) (E : Class)
    (hyp_wecutisochainndv_1 : Nominal.NPrf (synWbr R (synCwe) D)) {Result : Type}
    (continuation : _ → _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  have p0000 := @gWppweconnex D R
  have p0001 := Nominal.mp hyp_wecutisochainndv_1 p0000
  have p0002 :=
    @gA1i (synWbr R (synCconnex) D)
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (synWne (.cv x) (.cv y)))
      p0001
  have p0003 :=
    @gSimpl
      (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
          (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
            (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
          (synWiso (.cv g) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
      (synWne (.cv x) (.cv y))
  have p0004 :=
    @gSimpl
      (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
        (synWa (.classMem (.cv u) E) (.classMem (.cv v) E)))
      (synWa (synWiso (.cv f) (synCin R (synCxp
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
          (synCin S (synCxp
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
        (synWiso (.cv g) (synCin R (synCxp
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
          (synCin S (synCxp
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
  have p0005 :=
    @gSimpl (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
      (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))
  have p0006 :=
    @gSyl
      (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
          (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
            (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
          (synWiso (.cv g) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
      (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
        (synWa (.classMem (.cv u) E) (.classMem (.cv v) E)))
      (synWa (.classMem (.cv x) D) (.classMem (.cv y) D)) p0004 p0005
  have p0007 := @gSimpl (.classMem (.cv x) D) (.classMem (.cv y) D)
  have p0008 :=
    @gSyl
      (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
          (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
            (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
          (synWiso (.cv g) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
      (synWa (.classMem (.cv x) D) (.classMem (.cv y) D)) (.classMem (.cv x) D) p0006
      p0007
  have p0009 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (synWne (.cv x) (.cv y)))
      (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
          (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
            (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
          (synWiso (.cv g) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
      (.classMem (.cv x) D) p0003 p0008
  have p0014 := @gSimpr (.classMem (.cv x) D) (.classMem (.cv y) D)
  exact continuation p0002 p0003 p0004 p0006 p0008 p0009 p0014

/-- Stage 2 of the certificate `gWecutisochainndv`, deriving `p0015` through `p0021`. -/
@[expose]
noncomputable def gWecutisochainndvStage2 (x y v u : Var) (D R S : Class) (f g : Var) (E : Class)
    (p0002 : _) (p0003 : _) (p0004 : _) (p0006 : _) (p0009 : _) (p0014 : _) {Result : Type}
    (continuation : _ → _ → _ → _ → Result) :=
  show Result from by
  have p0015 :=
    @gSyl
      (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
          (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
            (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
          (synWiso (.cv g) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
      (synWa (.classMem (.cv x) D) (.classMem (.cv y) D)) (.classMem (.cv y) D) p0006
      p0014
  have p0016 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (synWne (.cv x) (.cv y)))
      (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
          (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
            (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
          (synWiso (.cv g) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
      (.classMem (.cv y) D) p0003 p0015
  have p0017 :=
    @gConnexd
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (synWne (.cv x) (.cv y)))
      D R (.cv x) (.cv y) p0002 p0009 p0016
  have p0018 :=
    @gSimpl
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (synWne (.cv x) (.cv y)))
      (synWbr (.cv x) R (.cv y))
  have p0021 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (synWne (.cv x) (.cv y)))
      (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
          (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
            (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
          (synWiso (.cv g) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
      (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
        (synWa (.classMem (.cv u) E) (.classMem (.cv v) E)))
      p0003 p0004
  exact continuation p0016 p0017 p0018 p0021

/-- Stage 3 of the certificate `gWecutisochainndv`, deriving `p0022` through `p0035`. -/
@[expose]
noncomputable def gWecutisochainndvStage3 (x y v u : Var) (D R S : Class) (f g : Var) (E : Class)
    (p0009 : _) (p0018 : _) (p0021 : _) {Result : Type}
    (continuation : _ → _ → _ → _ → _ → Result) :=
  show Result from by
  have p0022 :=
    @gSyl
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv x) R (.cv y)))
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (synWne (.cv x) (.cv y)))
      (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
        (synWa (.classMem (.cv u) E) (.classMem (.cv v) E)))
      p0018 p0021
  have p0031 :=
    @gSyl
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv x) R (.cv y)))
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (synWne (.cv x) (.cv y)))
      (.classMem (.cv x) D) p0018 p0009
  have p0032 :=
    @gSimpr
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (synWne (.cv x) (.cv y)))
      (synWbr (.cv x) R (.cv y))
  have p0034 :=
    @gSimpr
      (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
          (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
            (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
          (synWiso (.cv g) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
      (synWne (.cv x) (.cv y))
  have p0035 :=
    @gSyl
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv x) R (.cv y)))
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (synWne (.cv x) (.cv y)))
      (synWne (.cv x) (.cv y)) p0018 p0034
  exact continuation p0022 p0031 p0032 p0034 p0035

/-- Stage 4 of the certificate `gWecutisochainndv`, deriving `p0036` through `p0044`. -/
@[expose]
noncomputable def gWecutisochainndvStage4 (x y v u : Var) (D R S : Class) (f g : Var) (E : Class)
    (p0022 : _) (p0031 : _) (p0032 : _) (p0035 : _) {Result : Type}
    (continuation : _ → _ → Result) :=
  show Result from by
  have p0036 :=
    @gJca
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv x) R (.cv y)))
      (synWbr (.cv x) R (.cv y)) (synWne (.cv x) (.cv y)) p0032 p0035
  have p0037 :=
    @gJca
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv x) R (.cv y)))
      (.classMem (.cv x) D) (synWa (synWbr (.cv x) R (.cv y)) (synWne (.cv x) (.cv y)))
      p0031 p0036
  have p0038 := @gElstrictseg y x D R
  have p0039 :=
    @gBiimpri
      (.classMem (.cv x)
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))
      (synWa (.classMem (.cv x) D)
        (synWa (synWbr (.cv x) R (.cv y)) (synWne (.cv x) (.cv y))))
      p0038
  have p0040 :=
    @gSyl
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv x) R (.cv y)))
      (synWa (.classMem (.cv x) D)
        (synWa (synWbr (.cv x) R (.cv y)) (synWne (.cv x) (.cv y))))
      (.classMem (.cv x)
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))
      p0037 p0039
  have p0041 :=
    @gJca
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv x) R (.cv y)))
      (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
        (synWa (.classMem (.cv u) E) (.classMem (.cv v) E)))
      (.classMem (.cv x)
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))
      p0022 p0040
  have p0044 :=
    @gSimpr
      (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
        (synWa (.classMem (.cv u) E) (.classMem (.cv v) E)))
      (synWa (synWiso (.cv f) (synCin R (synCxp
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
          (synCin S (synCxp
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
        (synWiso (.cv g) (synCin R (synCxp
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
          (synCin S (synCxp
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
  exact continuation p0041 p0044

/-- Stage 5 of the certificate `gWecutisochainndv`, deriving `p0045` through `p0048`. -/
@[expose]
noncomputable def gWecutisochainndvStage5 (x y v u : Var) (D R S : Class) (f g : Var) (E : Class)
    (hyp_wecutisochainndv_1 : Nominal.NPrf (synWbr R (synCwe) D))
    (hyp_wecutisochainndv_2 : Nominal.NPrf (synWbr S (synCwe) E)) (p0003 : _) (p0018 : _)
    (p0041 : _) (p0044 : _) {Result : Type} (continuation : _ → _ → Result) :=
  show Result from by
  have p0045 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (synWne (.cv x) (.cv y)))
      (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
          (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
            (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
          (synWiso (.cv g) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
      (synWa (synWiso (.cv f) (synCin R (synCxp
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
          (synCin S (synCxp
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
        (synWiso (.cv g) (synCin R (synCxp
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
          (synCin S (synCxp
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
      p0003 p0044
  have p0046 :=
    @gSyl
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv x) R (.cv y)))
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (synWne (.cv x) (.cv y)))
      (synWa (synWiso (.cv f) (synCin R (synCxp
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
          (synCin S (synCxp
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
        (synWiso (.cv g) (synCin R (synCxp
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
          (synCin S (synCxp
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
      p0018 p0045
  have p0047 :=
    @gJca
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv x) R (.cv y)))
      (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
          (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (.classMem (.cv x)
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
      (synWa (synWiso (.cv f) (synCin R (synCxp
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
          (synCin S (synCxp
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
        (synWiso (.cv g) (synCin R (synCxp
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
          (synCin S (synCxp
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
      p0041 p0046
  have p0048 :=
    @gWecutisocompatndv x y v u D R S f g E hyp_wecutisochainndv_1 hyp_wecutisochainndv_2
  exact continuation p0047 p0048

/-- Stage 6 of the certificate `gWecutisochainndv`, deriving `p0049` through `p0056`. -/
@[expose]
noncomputable def gWecutisochainndvStage6 (x y v u : Var) (D R S : Class) (f g : Var) (E : Class)
    (p0047 : _) (p0048 : _) {Result : Type} (continuation : _ → _ → _ → Result) :=
  show Result from by
  have p0049 :=
    @gSyl
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv x) R (.cv y)))
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (.classMem (.cv x)
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synWa
          (synWiso (.cv f) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
          (synWiso (.cv g) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
      (.classEq (.cv f) (synCres (.cv g)
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
      p0047 p0048
  have p0050 :=
    @gResss (.cv g)
      (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
  have p0051 :=
    @gA1i
      (synWss (synCres (.cv g)
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))) (.cv g))
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv x) R (.cv y)))
      p0050
  have p0052 :=
    @gEqsstrd
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv x) R (.cv y)))
      (.cv f)
      (synCres (.cv g)
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))
      (.cv g) p0049 p0051
  have p0053 := @gOrc (synWss (.cv f) (.cv g)) (synWss (.cv g) (.cv f))
  have p0054 :=
    @gSyl
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv x) R (.cv y)))
      (synWss (.cv f) (.cv g))
      (synWo (synWss (.cv f) (.cv g)) (synWss (.cv g) (.cv f))) p0052 p0053
  have p0055 :=
    @gEx
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (synWne (.cv x) (.cv y)))
      (synWbr (.cv x) R (.cv y))
      (synWo (synWss (.cv f) (.cv g)) (synWss (.cv g) (.cv f))) p0054
  have p0056 :=
    @gSimpl
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (synWne (.cv x) (.cv y)))
      (synWbr (.cv y) R (.cv x))
  exact continuation p0053 p0055 p0056

/-- Stage 7 of the certificate `gWecutisochainndv`, deriving `p0064` through `p0081`. -/
@[expose]
noncomputable def gWecutisochainndvStage7 (x y v u : Var) (D R S : Class) (f g : Var) (E : Class)
    (p0004 : _) (p0009 : _) (p0016 : _) (p0056 : _) {Result : Type}
    (continuation : _ → _ → _ → _ → Result) :=
  show Result from by
  have p0064 :=
    @gSyl
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv y) R (.cv x)))
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (synWne (.cv x) (.cv y)))
      (.classMem (.cv y) D) p0056 p0016
  have p0073 :=
    @gSyl
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv y) R (.cv x)))
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (synWne (.cv x) (.cv y)))
      (.classMem (.cv x) D) p0056 p0009
  have p0074 :=
    @gJca
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv y) R (.cv x)))
      (.classMem (.cv y) D) (.classMem (.cv x) D) p0064 p0073
  have p0078 :=
    @gSimpr (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
      (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))
  have p0079 :=
    @gSyl
      (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
          (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
            (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
          (synWiso (.cv g) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
      (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
        (synWa (.classMem (.cv u) E) (.classMem (.cv v) E)))
      (synWa (.classMem (.cv u) E) (.classMem (.cv v) E)) p0004 p0078
  have p0080 := @gSimpr (.classMem (.cv u) E) (.classMem (.cv v) E)
  have p0081 :=
    @gSyl
      (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
          (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
            (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
          (synWiso (.cv g) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
      (synWa (.classMem (.cv u) E) (.classMem (.cv v) E)) (.classMem (.cv v) E) p0079
      p0080
  exact continuation p0064 p0074 p0079 p0081

/-- Stage 8 of the certificate `gWecutisochainndv`, deriving `p0082` through `p0091`. -/
@[expose]
noncomputable def gWecutisochainndvStage8 (x y v u : Var) (D R S : Class) (f g : Var) (E : Class)
    (p0003 : _) (p0056 : _) (p0079 : _) (p0081 : _) {Result : Type}
    (continuation : _ → _ → _ → Result) :=
  show Result from by
  have p0082 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (synWne (.cv x) (.cv y)))
      (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
          (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
            (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
          (synWiso (.cv g) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
      (.classMem (.cv v) E) p0003 p0081
  have p0083 :=
    @gSyl
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv y) R (.cv x)))
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (synWne (.cv x) (.cv y)))
      (.classMem (.cv v) E) p0056 p0082
  have p0089 := @gSimpl (.classMem (.cv u) E) (.classMem (.cv v) E)
  have p0090 :=
    @gSyl
      (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
          (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
            (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
          (synWiso (.cv g) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
      (synWa (.classMem (.cv u) E) (.classMem (.cv v) E)) (.classMem (.cv u) E) p0079
      p0089
  have p0091 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (synWne (.cv x) (.cv y)))
      (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
          (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
            (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
          (synWiso (.cv g) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
      (.classMem (.cv u) E) p0003 p0090
  exact continuation p0083 p0090 p0091

/-- Stage 9 of the certificate `gWecutisochainndv`, deriving `p0092` through `p0108`. -/
@[expose]
noncomputable def gWecutisochainndvStage9 (x y v u : Var) (D R S : Class) (f g : Var) (E : Class)
    (p0034 : _) (p0056 : _) (p0074 : _) (p0083 : _) (p0091 : _) {Result : Type}
    (continuation : _ → _ → _ → Result) :=
  show Result from by
  have p0092 :=
    @gSyl
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv y) R (.cv x)))
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (synWne (.cv x) (.cv y)))
      (.classMem (.cv u) E) p0056 p0091
  have p0093 :=
    @gJca
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv y) R (.cv x)))
      (.classMem (.cv v) E) (.classMem (.cv u) E) p0083 p0092
  have p0094 :=
    @gJca
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv y) R (.cv x)))
      (synWa (.classMem (.cv y) D) (.classMem (.cv x) D))
      (synWa (.classMem (.cv v) E) (.classMem (.cv u) E)) p0074 p0093
  have p0104 :=
    @gSimpr
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (synWne (.cv x) (.cv y)))
      (synWbr (.cv y) R (.cv x))
  have p0107 :=
    @gNecomd
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (synWne (.cv x) (.cv y)))
      (.cv x) (.cv y) p0034
  have p0108 :=
    @gSyl
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv y) R (.cv x)))
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (synWne (.cv x) (.cv y)))
      (synWne (.cv y) (.cv x)) p0056 p0107
  exact continuation p0094 p0104 p0108

/-- Stage 10 of the certificate `gWecutisochainndv`, deriving `p0109` through `p0119`. -/
@[expose]
noncomputable def gWecutisochainndvStage10 (x y v u : Var) (D R S : Class) (f g : Var) (E : Class)
    (p0044 : _) (p0064 : _) (p0094 : _) (p0104 : _) (p0108 : _) {Result : Type}
    (continuation : _ → _ → Result) :=
  show Result from by
  have p0109 :=
    @gJca
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv y) R (.cv x)))
      (synWbr (.cv y) R (.cv x)) (synWne (.cv y) (.cv x)) p0104 p0108
  have p0110 :=
    @gJca
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv y) R (.cv x)))
      (.classMem (.cv y) D) (synWa (synWbr (.cv y) R (.cv x)) (synWne (.cv y) (.cv x)))
      p0064 p0109
  have p0111 := @gElstrictseg x y D R
  have p0112 :=
    @gBiimpri
      (.classMem (.cv y)
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))
      (synWa (.classMem (.cv y) D)
        (synWa (synWbr (.cv y) R (.cv x)) (synWne (.cv y) (.cv x))))
      p0111
  have p0113 :=
    @gSyl
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv y) R (.cv x)))
      (synWa (.classMem (.cv y) D)
        (synWa (synWbr (.cv y) R (.cv x)) (synWne (.cv y) (.cv x))))
      (.classMem (.cv y)
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))
      p0110 p0112
  have p0114 :=
    @gJca
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv y) R (.cv x)))
      (synWa (synWa (.classMem (.cv y) D) (.classMem (.cv x) D))
        (synWa (.classMem (.cv v) E) (.classMem (.cv u) E)))
      (.classMem (.cv y)
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))
      p0094 p0113
  have p0118 :=
    @gSimpr
      (synWiso (.cv f) (synCin R (synCxp
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
        (synCin S (synCxp
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
      (synWiso (.cv g) (synCin R (synCxp
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
        (synCin S (synCxp
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))
  have p0119 :=
    @gSyl
      (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
          (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
            (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
          (synWiso (.cv g) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
      (synWa (synWiso (.cv f) (synCin R (synCxp
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
          (synCin S (synCxp
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
        (synWiso (.cv g) (synCin R (synCxp
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
          (synCin S (synCxp
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
      (synWiso (.cv g) (synCin R (synCxp
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
        (synCin S (synCxp
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))
      p0044 p0118
  exact continuation p0114 p0119

/-- Stage 11 of the certificate `gWecutisochainndv`, deriving `p0120` through `p0126`. -/
@[expose]
noncomputable def gWecutisochainndvStage11 (x y v u : Var) (D R S : Class) (f g : Var) (E : Class)
    (p0003 : _) (p0044 : _) (p0056 : _) (p0119 : _) {Result : Type}
    (continuation : _ → _ → Result) :=
  show Result from by
  have p0120 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (synWne (.cv x) (.cv y)))
      (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
          (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
            (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
          (synWiso (.cv g) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
      (synWiso (.cv g) (synCin R (synCxp
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
        (synCin S (synCxp
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))
      p0003 p0119
  have p0121 :=
    @gSyl
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv y) R (.cv x)))
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (synWne (.cv x) (.cv y)))
      (synWiso (.cv g) (synCin R (synCxp
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
        (synCin S (synCxp
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))
      p0056 p0120
  have p0125 :=
    @gSimpl
      (synWiso (.cv f) (synCin R (synCxp
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
        (synCin S (synCxp
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
      (synWiso (.cv g) (synCin R (synCxp
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
        (synCin S (synCxp
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))
  have p0126 :=
    @gSyl
      (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
          (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
            (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
          (synWiso (.cv g) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
      (synWa (synWiso (.cv f) (synCin R (synCxp
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
          (synCin S (synCxp
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
        (synWiso (.cv g) (synCin R (synCxp
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
          (synCin S (synCxp
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
      (synWiso (.cv f) (synCin R (synCxp
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
        (synCin S (synCxp
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
      p0044 p0125
  exact continuation p0121 p0126

/-- Stage 12 of the certificate `gWecutisochainndv`, deriving `p0127` through `p0129`. -/
@[expose]
noncomputable def gWecutisochainndvStage12 (x y v u : Var) (D R S : Class) (f g : Var) (E : Class)
    (p0003 : _) (p0056 : _) (p0121 : _) (p0126 : _) {Result : Type} (continuation : _ → Result) :=
  show Result from by
  have p0127 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (synWne (.cv x) (.cv y)))
      (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
          (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
            (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
          (synWiso (.cv g) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
      (synWiso (.cv f) (synCin R (synCxp
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
        (synCin S (synCxp
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
      p0003 p0126
  have p0128 :=
    @gSyl
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv y) R (.cv x)))
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (synWne (.cv x) (.cv y)))
      (synWiso (.cv f) (synCin R (synCxp
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
        (synCin S (synCxp
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
      p0056 p0127
  have p0129 :=
    @gJca
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv y) R (.cv x)))
      (synWiso (.cv g) (synCin R (synCxp
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
        (synCin S (synCxp
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))
      (synWiso (.cv f) (synCin R (synCxp
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
        (synCin S (synCxp
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
      p0121 p0128
  exact continuation p0129

/-- Stage 13 of the certificate `gWecutisochainndv`, deriving `p0130` through `p0137`. -/
@[expose]
noncomputable def gWecutisochainndvStage13 (x y v u : Var) (D R S : Class) (f g : Var) (E : Class)
    (hyp_wecutisochainndv_1 : Nominal.NPrf (synWbr R (synCwe) D))
    (hyp_wecutisochainndv_2 : Nominal.NPrf (synWbr S (synCwe) E)) (p0114 : _) (p0129 : _)
    {Result : Type} (continuation : _ → Result) :=
  show Result from by
  have p0130 :=
    @gJca
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv y) R (.cv x)))
      (synWa (synWa (synWa (.classMem (.cv y) D) (.classMem (.cv x) D))
          (synWa (.classMem (.cv v) E) (.classMem (.cv u) E))) (.classMem (.cv y)
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
      (synWa (synWiso (.cv g) (synCin R (synCxp
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
          (synCin S (synCxp
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))
        (synWiso (.cv f) (synCin R (synCxp
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
          (synCin S (synCxp
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
      p0114 p0129
  have p0131 :=
    @gWecutisocompatndv y x u v D R S g f E hyp_wecutisochainndv_1 hyp_wecutisochainndv_2
  have p0132 :=
    @gSyl
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv y) R (.cv x)))
      (synWa (synWa (synWa (synWa (.classMem (.cv y) D) (.classMem (.cv x) D))
            (synWa (.classMem (.cv v) E) (.classMem (.cv u) E))) (.classMem (.cv y)
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synWa
          (synWiso (.cv g) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))
          (synWiso (.cv f) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))))
      (.classEq (.cv g) (synCres (.cv f)
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
      p0130 p0131
  have p0133 :=
    @gResss (.cv f)
      (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
  have p0134 :=
    @gA1i
      (synWss (synCres (.cv f)
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))) (.cv f))
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv y) R (.cv x)))
      p0133
  have p0135 :=
    @gEqsstrd
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv y) R (.cv x)))
      (.cv g)
      (synCres (.cv f)
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))
      (.cv f) p0132 p0134
  have p0136 := @gOlc (synWss (.cv g) (.cv f)) (synWss (.cv f) (.cv g))
  have p0137 :=
    @gSyl
      (synWa (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
              (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
                (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
              (synWiso (.cv g) (synCin R (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
          (synWne (.cv x) (.cv y))) (synWbr (.cv y) R (.cv x)))
      (synWss (.cv g) (.cv f))
      (synWo (synWss (.cv f) (.cv g)) (synWss (.cv g) (.cv f))) p0135 p0136
  exact continuation p0137

/-- Stage 14 of the certificate `gWecutisochainndv`, deriving `p0138` through `p0148`. -/
@[expose]
noncomputable def gWecutisochainndvStage14 (x y v u : Var) (D R S : Class) (f g : Var) (E : Class)
    (p0008 : _) (p0017 : _) (p0055 : _) (p0137 : _) {Result : Type}
    (continuation : _ → _ → _ → Result) :=
  show Result from by
  have p0138 :=
    @gEx
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (synWne (.cv x) (.cv y)))
      (synWbr (.cv y) R (.cv x))
      (synWo (synWss (.cv f) (.cv g)) (synWss (.cv g) (.cv f))) p0137
  have p0139 :=
    @gJaod
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (synWne (.cv x) (.cv y)))
      (synWbr (.cv x) R (.cv y))
      (synWo (synWss (.cv f) (.cv g)) (synWss (.cv g) (.cv f)))
      (synWbr (.cv y) R (.cv x)) p0055 p0138
  have p0140 :=
    @gMpd
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (synWne (.cv x) (.cv y)))
      (synWo (synWbr (.cv x) R (.cv y)) (synWbr (.cv y) R (.cv x)))
      (synWo (synWss (.cv f) (.cv g)) (synWss (.cv g) (.cv f))) p0017 p0139
  have p0141 :=
    @gEx
      (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
          (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
            (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
          (synWiso (.cv g) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
      (synWne (.cv x) (.cv y))
      (synWo (synWss (.cv f) (.cv g)) (synWss (.cv g) (.cv f))) p0140
  have p0142 :=
    @gSimpl
      (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
          (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
            (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
          (synWiso (.cv g) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
      (.neg (synWne (.cv x) (.cv y)))
  have p0148 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (.neg (synWne (.cv x) (.cv y))))
      (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
          (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
            (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
          (synWiso (.cv g) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
      (.classMem (.cv x) D) p0142 p0008
  exact continuation p0141 p0142 p0148

/-- Stage 15 of the certificate `gWecutisochainndv`, deriving `p0155` through `p0169`. -/
@[expose]
noncomputable def gWecutisochainndvStage15 (x y v u : Var) (D R S : Class) (f g : Var) (E : Class)
    (p0081 : _) (p0090 : _) (p0126 : _) (p0142 : _) (p0148 : _) {Result : Type}
    (continuation : _ → _ → Result) :=
  show Result from by
  have p0155 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (.neg (synWne (.cv x) (.cv y))))
      (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
          (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
            (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
          (synWiso (.cv g) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
      (.classMem (.cv u) E) p0142 p0090
  have p0162 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (.neg (synWne (.cv x) (.cv y))))
      (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
          (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
            (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
          (synWiso (.cv g) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
      (.classMem (.cv v) E) p0142 p0081
  have p0163 :=
    @gJca
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (.neg (synWne (.cv x) (.cv y))))
      (.classMem (.cv u) E) (.classMem (.cv v) E) p0155 p0162
  have p0164 :=
    @gJca
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (.neg (synWne (.cv x) (.cv y))))
      (.classMem (.cv x) D) (synWa (.classMem (.cv u) E) (.classMem (.cv v) E)) p0148
      p0163
  have p0169 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (.neg (synWne (.cv x) (.cv y))))
      (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
          (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
            (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
          (synWiso (.cv g) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
      (synWiso (.cv f) (synCin R (synCxp
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
        (synCin S (synCxp
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
      p0142 p0126
  exact continuation p0164 p0169

/-- Stage 16 of the certificate `gWecutisochainndv`, deriving `p0174` through `p0181`. -/
@[expose]
noncomputable def gWecutisochainndvStage16 (x y v u : Var) (D R S : Class) (f g : Var) (E : Class)
    (p0119 : _) (p0142 : _) {Result : Type} (continuation : _ → _ → Result) :=
  show Result from by
  have p0174 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (.neg (synWne (.cv x) (.cv y))))
      (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
          (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
            (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
          (synWiso (.cv g) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
      (synWiso (.cv g) (synCin R (synCxp
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
        (synCin S (synCxp
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))
      p0142 p0119
  have p0175 :=
    @gSimpr
      (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
          (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
            (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
          (synWiso (.cv g) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
      (.neg (synWne (.cv x) (.cv y)))
  have p0176 := @gNne (.cv x) (.cv y)
  have p0177 :=
    @gSylib
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (.neg (synWne (.cv x) (.cv y))))
      (.neg (synWne (.cv x) (.cv y))) (.classEq (.cv x) (.cv y)) p0175 p0176
  have p0178 := @gSneq (.cv x) (.cv y)
  have p0179 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (.neg (synWne (.cv x) (.cv y))))
      (.classEq (.cv x) (.cv y)) (.classEq (synCsn (.cv x)) (synCsn (.cv y))) p0177
      p0178
  have p0180 :=
    @gImaeq2d
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (.neg (synWne (.cv x) (.cv y))))
      (synCsn (.cv x)) (synCsn (.cv y)) (synCcnv (synCdif R (synCid))) p0179
  have p0181 :=
    @gIneq2d
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (.neg (synWne (.cv x) (.cv y))))
      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))
      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))) D p0180
  exact continuation p0174 p0181

/-- Stage 17 of the certificate `gWecutisochainndv`, deriving `p0189` through `p0194`. -/
@[expose]
noncomputable def gWecutisochainndvStage17 (x y v u : Var) (D R S : Class) (f g : Var) (E : Class)
    (p0174 : _) (p0181 : _) {Result : Type} (continuation : _ → Result) :=
  show Result from by
  have p0189 :=
    @gXpeq12d
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (.neg (synWne (.cv x) (.cv y))))
      (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
      (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
      (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
      (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) p0181
      p0181
  have p0190 :=
    @gIneq2d
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (.neg (synWne (.cv x) (.cv y))))
      (synCxp (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))
      (synCxp (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))
      R p0189
  have p0191 :=
    @gEqcomd
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (.neg (synWne (.cv x) (.cv y))))
      (synCin R (synCxp
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
      (synCin R (synCxp
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
      p0190
  have p0192 :=
    @gIsoeq2 (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
      (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
      (synCin R (synCxp
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
      (synCin S (synCxp
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
      (synCin R (synCxp
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
      (.cv g)
  have p0193 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (.neg (synWne (.cv x) (.cv y))))
      (.classEq (synCin R (synCxp
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
        (synCin R (synCxp
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))))
      (synWb (synWiso (.cv g) (synCin R (synCxp
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
          (synCin S (synCxp
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))
        (synWiso (.cv g) (synCin R (synCxp
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
          (synCin S (synCxp
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
      p0191 p0192
  have p0194 :=
    @gMpbid
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (.neg (synWne (.cv x) (.cv y))))
      (synWiso (.cv g) (synCin R (synCxp
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
        (synCin S (synCxp
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))
      (synWiso (.cv g) (synCin R (synCxp
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
        (synCin S (synCxp
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))
      p0174 p0193
  exact continuation p0194

/-- Stage 18 of the certificate `gWecutisochainndv`, deriving `p0202` through `p0206`. -/
@[expose]
noncomputable def gWecutisochainndvStage18 (x y v u : Var) (D R S : Class) (f g : Var) (E : Class)
    (p0169 : _) (p0181 : _) (p0194 : _) {Result : Type} (continuation : _ → Result) :=
  show Result from by
  have p0202 :=
    @gEqcomd
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (.neg (synWne (.cv x) (.cv y))))
      (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
      (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) p0181
  have p0203 :=
    @gIsoeq4 (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
      (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
      (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
      (synCin R (synCxp
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
      (synCin S (synCxp
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
      (.cv g)
  have p0204 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (.neg (synWne (.cv x) (.cv y))))
      (.classEq (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))
      (synWb (synWiso (.cv g) (synCin R (synCxp
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
          (synCin S (synCxp
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))
        (synWiso (.cv g) (synCin R (synCxp
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
          (synCin S (synCxp
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
      p0202 p0203
  have p0205 :=
    @gMpbid
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (.neg (synWne (.cv x) (.cv y))))
      (synWiso (.cv g) (synCin R (synCxp
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
        (synCin S (synCxp
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))
      (synWiso (.cv g) (synCin R (synCxp
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
        (synCin S (synCxp
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))
      p0194 p0204
  have p0206 :=
    @gJca
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (.neg (synWne (.cv x) (.cv y))))
      (synWiso (.cv f) (synCin R (synCxp
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
        (synCin S (synCxp
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
      (synWiso (.cv g) (synCin R (synCxp
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
        (synCin S (synCxp
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))
      p0169 p0205
  exact continuation p0206

/-- Stage 19 of the certificate `gWecutisochainndv`, deriving `p0207` through `p0216`. -/
@[expose]
noncomputable def gWecutisochainndvStage19 (x y v u : Var) (D R S : Class) (f g : Var) (E : Class)
    (hyp_wecutisochainndv_1 : Nominal.NPrf (synWbr R (synCwe) D))
    (hyp_wecutisochainndv_2 : Nominal.NPrf (synWbr S (synCwe) E)) (p0053 : _) (p0164 : _)
    (p0206 : _) {Result : Type} (continuation : _ → Result) :=
  show Result from by
  have p0207 :=
    @gJca
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (.neg (synWne (.cv x) (.cv y))))
      (synWa (.classMem (.cv x) D) (synWa (.classMem (.cv u) E) (.classMem (.cv v) E)))
      (synWa (synWiso (.cv f) (synCin R (synCxp
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
          (synCin S (synCxp
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
        (synWiso (.cv g) (synCin R (synCxp
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
          (synCin S (synCxp
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
      p0164 p0206
  have p0208 :=
    @gWecutisosamesourcendv x v u D R S f g E hyp_wecutisochainndv_1
      hyp_wecutisochainndv_2
  have p0209 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (.neg (synWne (.cv x) (.cv y))))
      (synWa (synWa (.classMem (.cv x) D)
          (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
            (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
          (synWiso (.cv g) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
      (synWa (.classEq (.cv u) (.cv v)) (.classEq (.cv f) (.cv g))) p0207 p0208
  have p0210 := @gSimpr (.classEq (.cv u) (.cv v)) (.classEq (.cv f) (.cv g))
  have p0211 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (.neg (synWne (.cv x) (.cv y))))
      (synWa (.classEq (.cv u) (.cv v)) (.classEq (.cv f) (.cv g)))
      (.classEq (.cv f) (.cv g)) p0209 p0210
  have p0212 := @gEqimss (.cv f) (.cv g)
  have p0213 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (.neg (synWne (.cv x) (.cv y))))
      (.classEq (.cv f) (.cv g)) (synWss (.cv f) (.cv g)) p0211 p0212
  have p0215 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (.neg (synWne (.cv x) (.cv y))))
      (synWss (.cv f) (.cv g))
      (synWo (synWss (.cv f) (.cv g)) (synWss (.cv g) (.cv f))) p0213 p0053
  have p0216 :=
    @gEx
      (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
          (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
            (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
          (synWiso (.cv g) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
      (.neg (synWne (.cv x) (.cv y)))
      (synWo (synWss (.cv f) (.cv g)) (synWss (.cv g) (.cv f))) p0215
  exact continuation p0216

/-- Stage 20 of the certificate `gWecutisochainndv`, deriving `p0217`. -/
@[expose]
noncomputable def gWecutisochainndvStage20 (x y v u : Var) (D R S : Class) (f g : Var) (E : Class)
    (p0141 : _) (p0216 : _) {Result : Type} (continuation : _ → Result) :=
  show Result from by
  have p0217 :=
    @gPm261d
      (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
          (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
            (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
          (synWiso (.cv g) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
      (synWne (.cv x) (.cv y))
      (synWo (synWss (.cv f) (.cv g)) (synWss (.cv g) (.cv f))) p0141 p0216
  exact continuation p0217

/-- Checked nominal proof certificate identified upstream as `g_wecutisochainndv`. -/
@[expose]
noncomputable def gWecutisochainndv (x : Var) (y : Var) (v : Var) (u : Var) (D : Class)
    (R : Class) (S : Class) (f : Var) (g : Var) (E : Class)
    (hyp_wecutisochainndv_1 : Nominal.NPrf (synWbr R (synCwe) D))
    (hyp_wecutisochainndv_2 : Nominal.NPrf (synWbr S (synCwe) E)) :
    Nominal.NPrf
      (.imp (synWa (synWa (synWa (.classMem (.cv x) D) (.classMem (.cv y) D))
            (synWa (.classMem (.cv u) E) (.classMem (.cv v) E))) (synWa (synWiso (.cv f)
              (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
            (synWiso (.cv g) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv y))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv v)))))))
        (synWo (synWss (.cv f) (.cv g)) (synWss (.cv g) (.cv f)))) :=
  by
  refine gWecutisochainndvStage1 x y v u D R S f g E hyp_wecutisochainndv_1 fun p0002 p0003 p0004
      p0006 p0008 p0009 p0014 ↦ ?_
  refine gWecutisochainndvStage2 x y v u D R S f g E p0002 p0003 p0004 p0006 p0009 p0014 fun p0016
      p0017 p0018 p0021 ↦ ?_
  refine gWecutisochainndvStage3 x y v u D R S f g E p0009 p0018 p0021 fun p0022 p0031 p0032 p0034
      p0035 ↦ ?_
  refine gWecutisochainndvStage4 x y v u D R S f g E p0022 p0031 p0032 p0035 fun p0041 p0044 ↦ ?_
  refine gWecutisochainndvStage5 x y v u D R S f g E hyp_wecutisochainndv_1 hyp_wecutisochainndv_2
      p0003 p0018 p0041 p0044 fun p0047 p0048 ↦ ?_
  refine gWecutisochainndvStage6 x y v u D R S f g E p0047 p0048 fun p0053 p0055 p0056 ↦ ?_
  refine gWecutisochainndvStage7 x y v u D R S f g E p0004 p0009 p0016 p0056 fun p0064 p0074 p0079
      p0081 ↦ ?_
  refine gWecutisochainndvStage8 x y v u D R S f g E p0003 p0056 p0079 p0081 fun p0083 p0090
      p0091 ↦ ?_
  refine gWecutisochainndvStage9 x y v u D R S f g E p0034 p0056 p0074 p0083 p0091 fun p0094 p0104
      p0108 ↦ ?_
  refine gWecutisochainndvStage10 x y v u D R S f g E p0044 p0064 p0094 p0104 p0108 fun p0114
      p0119 ↦ ?_
  refine gWecutisochainndvStage11 x y v u D R S f g E p0003 p0044 p0056 p0119 fun p0121 p0126 ↦ ?_
  refine gWecutisochainndvStage12 x y v u D R S f g E p0003 p0056 p0121 p0126 fun p0129 ↦ ?_
  refine gWecutisochainndvStage13 x y v u D R S f g E hyp_wecutisochainndv_1 hyp_wecutisochainndv_2
      p0114 p0129 fun p0137 ↦ ?_
  refine gWecutisochainndvStage14 x y v u D R S f g E p0008 p0017 p0055 p0137 fun p0141 p0142
      p0148 ↦ ?_
  refine gWecutisochainndvStage15 x y v u D R S f g E p0081 p0090 p0126 p0142 p0148 fun p0164
      p0169 ↦ ?_
  refine gWecutisochainndvStage16 x y v u D R S f g E p0119 p0142 fun p0174 p0181 ↦ ?_
  refine gWecutisochainndvStage17 x y v u D R S f g E p0174 p0181 fun p0194 ↦ ?_
  refine gWecutisochainndvStage18 x y v u D R S f g E p0169 p0181 p0194 fun p0206 ↦ ?_
  refine gWecutisochainndvStage19 x y v u D R S f g E hyp_wecutisochainndv_1 hyp_wecutisochainndv_2
      p0053 p0164 p0206 fun p0216 ↦ ?_
  refine gWecutisochainndvStage20 x y v u D R S f g E p0141 p0216 fun p0217 ↦ ?_
  exact p0217


end NFChoice.DirectNominalPrf.WPPReplay

end

/-! Certificates from `NominalWPPReplayChunk016Compact001Part003`. -/


section

namespace NFChoice.DirectNominalPrf.WPPReplay

open scoped Fol
open NFChoice.Foundation
open NFChoice.SemanticCore
open NFChoice.ReplaySupport
open NFChoice.Compiler.CompactSourceSyntax

/-- Stage 1 of the certificate `gElwecutiso`, deriving `fresh_f_ne_x` through `fresh_f_not_E`. -/
@[expose]
noncomputable def gElwecutisoStage1 (x u : Var) (D R S : Class) (h : Var) (E : Class)
    {Result : Type} (continuation : _ → _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  let proofSupport : Finset Var :=
    ({ x } : Finset Var) ∪ ({ u } : Finset Var) ∪ D.fv ∪ R.fv ∪ S.fv ∪
        ({ h } : Finset Var) ∪
      E.fv
  let f : Var := freshVar proofSupport 0
  have fresh_f : f ∉ proofSupport :=
    by
    change freshVar proofSupport 0 ∉ proofSupport
    exact freshVar_not_mem proofSupport 0
  have fresh_f :
    f ∉ proofSupport :=
    fresh_f
  have fresh_f_ne_x : f ≠ x := by
    intro h
    exact
      fresh_f
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_left _ (Finset.mem_singleton.mpr h)))))))
  have fresh_f_ne_u : f ≠ u := by
    intro h
    exact
      fresh_f
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_right _ (Finset.mem_singleton.mpr h)))))))
  have fresh_f_not_D : f ∉ D.fv := by
    intro h
    exact
      fresh_f
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_right _ (h))))))
  have fresh_f_not_R : f ∉ R.fv := by
    intro h
    exact
      fresh_f
        (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_right _ (h)))))
  have fresh_f_not_S : f ∉ S.fv := by
    intro h
    exact
      fresh_f
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (h))))
  have fresh_f_ne_h : f ≠ h := by
    intro h
    exact
      fresh_f
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr h)))
  have fresh_f_not_E : f ∉ E.fv := by
    intro h
    exact fresh_f (Finset.mem_union_right _ (h))
  exact continuation fresh_f_ne_x fresh_f_ne_u fresh_f_not_D fresh_f_not_R fresh_f_not_S
      fresh_f_ne_h fresh_f_not_E

/-- Stage 2 of the certificate `gElwecutiso`, deriving `fresh_x_ne_f` through `dv_cache_0018`. -/
@[expose]
noncomputable def gElwecutisoStage2 (x u : Var) (D R S : Class) (h : Var) (E : Class)
    (dv_D_u : u ∉ D.fv) (dv_D_x : x ∉ D.fv) (dv_E_u : u ∉ E.fv) (dv_E_x : x ∉ E.fv)
    (dv_R_u : u ∉ R.fv) (dv_R_x : x ∉ R.fv) (dv_S_u : u ∉ S.fv) (dv_S_x : x ∉ S.fv) (dv_h_u : h ≠ u)
    (dv_h_x : h ≠ x) (dv_u_x : u ≠ x) (f : Var) (fresh_f_ne_x : f ≠ x) (fresh_f_ne_u : f ≠ u)
    (fresh_f_not_D : f ∉ D.fv) (fresh_f_not_R : f ∉ R.fv) (fresh_f_not_S : f ∉ S.fv)
    (fresh_f_ne_h : f ≠ h) (fresh_f_not_E : f ∉ E.fv) {Result : Type} (continuation : _ → _ → _ → _
    → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  have fresh_x_ne_f : x ≠ f := Ne.symm fresh_f_ne_x
  have fresh_u_ne_f : u ≠ f := Ne.symm fresh_f_ne_u
  have dv_cache_0001 : f ∉ (D).fv := by
    exact
      (by
        have compact_fv_not_mem_empty : f ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [fresh_f_not_D, not_false_eq_true])
  have dv_cache_0002 : u ∉ (D).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : u ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_D_u, not_false_eq_true])
  have dv_cache_0003 : x ∉ (D).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : x ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_D_x, not_false_eq_true])
  have dv_cache_0004 : f ∉ (E).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : f ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [fresh_f_not_E, not_false_eq_true])
  have dv_cache_0005 : u ∉ (E).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : u ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_E_u, not_false_eq_true])
  have dv_cache_0006 : x ∉ (E).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : x ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_E_x, not_false_eq_true])
  have dv_cache_0007 : f ∉ (R).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : f ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [fresh_f_not_R, not_false_eq_true])
  have dv_cache_0008 : u ∉ (R).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : u ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_R_u, not_false_eq_true])
  have dv_cache_0009 : x ∉ (R).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : x ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_R_x, not_false_eq_true])
  have dv_cache_0010 : f ∉ (S).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : f ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [fresh_f_not_S, not_false_eq_true])
  have dv_cache_0011 : u ∉ (S).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : u ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_S_u, not_false_eq_true])
  have dv_cache_0012 : x ∉ (S).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : x ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_S_x, not_false_eq_true])
  have dv_cache_0013 : f ≠ u :=
    by
    exact (show f ≠ u from (by exact fresh_f_ne_u))
  have dv_cache_0014 : f ≠ x :=
    by
    exact (show f ≠ x from (by exact fresh_f_ne_x))
  have dv_cache_0015 : u ≠ x :=
    by
    exact (show u ≠ x from (by exact dv_u_x))
  have dv_cache_0016 : u ∉ ((Wff.classEq (.cv f) (.cv h))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : u ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_wff_classEq,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_union,
          Finset.mem_singleton, fresh_u_ne_f, (Ne.symm dv_h_u), or_false,
          not_false_eq_true])
  have dv_cache_0017 : x ∉ ((Wff.classEq (.cv f) (.cv h))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : x ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_wff_classEq,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_union,
          Finset.mem_singleton, fresh_x_ne_f, (Ne.symm dv_h_x), or_false,
          not_false_eq_true])
  have dv_cache_0018 : f ∉ ((Class.cv h)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : f ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_singleton,
          fresh_f_ne_h, not_false_eq_true])
  exact continuation dv_cache_0001 dv_cache_0002 dv_cache_0003 dv_cache_0004 dv_cache_0005
      dv_cache_0006 dv_cache_0007 dv_cache_0008 dv_cache_0009 dv_cache_0010 dv_cache_0011
      dv_cache_0012 dv_cache_0013 dv_cache_0014 dv_cache_0015 dv_cache_0016 dv_cache_0017
      dv_cache_0018

/-- Stage 3 of the certificate `gElwecutiso`, deriving `dv_cache_0019` through `p0007`. -/
@[expose]
noncomputable def gElwecutisoStage3 (x u : Var) (D R S : Class) (h : Var) (E : Class) (f : Var)
    (fresh_f_ne_x : f ≠ x) (fresh_f_ne_u : f ≠ u) (fresh_f_not_D : f ∉ D.fv)
    (fresh_f_not_R : f ∉ R.fv) (fresh_f_not_S : f ∉ S.fv) (fresh_f_ne_h : f ≠ h)
    (fresh_f_not_E : f ∉ E.fv) (dv_cache_0001 : f ∉ (D).fv) (dv_cache_0002 : u ∉ (D).fv)
    (dv_cache_0003 : x ∉ (D).fv) (dv_cache_0004 : f ∉ (E).fv) (dv_cache_0005 : u ∉ (E).fv)
    (dv_cache_0006 : x ∉ (E).fv) (dv_cache_0007 : f ∉ (R).fv) (dv_cache_0008 : u ∉ (R).fv)
    (dv_cache_0009 : x ∉ (R).fv) (dv_cache_0010 : f ∉ (S).fv) (dv_cache_0011 : u ∉ (S).fv)
    (dv_cache_0012 : x ∉ (S).fv) (dv_cache_0013 : f ≠ u) (dv_cache_0014 : f ≠ x)
    (dv_cache_0015 : u ≠ x) (dv_cache_0016 : u ∉ ((Wff.classEq (.cv f) (.cv h))).fv)
    (dv_cache_0017 : x ∉ ((Wff.classEq (.cv f) (.cv h))).fv) (dv_cache_0018 : f ∉ ((Class.cv h)).fv)
    {Result : Type} (continuation : _ → Result) :=
  show Result from by
  have dv_cache_0019 :
    f ∉
      ((synWrex x D (synWrex u E (synWiso (.cv h) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E
                (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : f ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wrex,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_wiso,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cin,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cxp,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cima,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_ccnv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cdif,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cid,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_csn, Finset.mem_union,
          Finset.mem_erase, Finset.mem_singleton, fresh_f_not_D, fresh_f_not_E,
          fresh_f_not_R, fresh_f_ne_x, fresh_f_not_S, fresh_f_ne_u, fresh_f_ne_h,
          compact_fv_not_mem_empty, or_false, and_false, not_false_eq_true])
  have p0000 :=
    NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired.nominalDfWecutiso x u D R S f
      E dv_cache_0001 dv_cache_0002 dv_cache_0003 dv_cache_0004 dv_cache_0005
      dv_cache_0006 dv_cache_0007 dv_cache_0008 dv_cache_0009 dv_cache_0010 dv_cache_0011
      dv_cache_0012 dv_cache_0013 dv_cache_0014 dv_cache_0015
  have p0001 :=
    @gEleq2i (synCwecutiso R D S E)
      (.cab f (synWrex x D (synWrex u E (synWiso (.cv f) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))))
      (.cv h) p0000
  have p0002 := @gVex h
  have p0003 :=
    @gIsoeq1 (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
      (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
      (synCin R (synCxp
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
      (synCin S (synCxp
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
      (.cv h) (.cv f)
  have p0004 :=
    @gRexbidv (.classEq (.cv f) (.cv h))
      (synWiso (.cv f) (synCin R (synCxp
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
        (synCin S (synCxp
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
      (synWiso (.cv h) (synCin R (synCxp
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
        (synCin S (synCxp
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
      u E dv_cache_0016 p0003
  have p0005 :=
    @gRexbidv (.classEq (.cv f) (.cv h))
      (synWrex u E (synWiso (.cv f) (synCin R (synCxp
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
          (synCin S (synCxp
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
      (synWrex u E (synWiso (.cv h) (synCin R (synCxp
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
          (synCin S (synCxp
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
      x D dv_cache_0017 p0004
  have p0006 :=
    @gElab
      (synWrex x D (synWrex u E (synWiso (.cv f) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))))
      (synWrex x D (synWrex u E (synWiso (.cv h) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))))
      f (.cv h) dv_cache_0018 dv_cache_0019 p0002 p0005
  have p0007 :=
    @gBitri (.classMem (.cv h) (synCwecutiso R D S E))
      (.classMem (.cv h) (.cab f (synWrex x D (synWrex u E (synWiso (.cv f) (synCin R
                  (synCxp (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                      (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
                (synCin S (synCxp (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                      (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))))))
      (synWrex x D (synWrex u E (synWiso (.cv h) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))))
      p0001 p0006
  exact continuation p0007

/-- Checked nominal proof certificate identified upstream as `g_elwecutiso`. -/
@[expose]
noncomputable def gElwecutiso (x : Var) (u : Var) (D : Class) (R : Class) (S : Class)
    (h : Var) (E : Class) (dv_D_u : u ∉ D.fv) (dv_D_x : x ∉ D.fv) (dv_E_u : u ∉ E.fv)
    (dv_E_x : x ∉ E.fv) (dv_R_u : u ∉ R.fv) (dv_R_x : x ∉ R.fv) (dv_S_u : u ∉ S.fv)
    (dv_S_x : x ∉ S.fv) (dv_h_u : h ≠ u) (dv_h_x : h ≠ x) (dv_u_x : u ≠ x) :
    Nominal.NPrf
      (synWb (.classMem (.cv h) (synCwecutiso R D S E)) (synWrex x D (synWrex u E
            (synWiso (.cv h) (synCin R (synCxp (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))) (synCin D
                    (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))) (synCin S
                (synCxp (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (synCin E
                    (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))))) :=
  by
  let proofSupport : Finset Var :=
    ({ x } : Finset Var) ∪ ({ u } : Finset Var) ∪ D.fv ∪ R.fv ∪ S.fv ∪
        ({ h } : Finset Var) ∪
      E.fv
  let f : Var := freshVar proofSupport 0
  refine gElwecutisoStage1 x u D R S h E fun fresh_f_ne_x fresh_f_ne_u fresh_f_not_D fresh_f_not_R
      fresh_f_not_S fresh_f_ne_h fresh_f_not_E ↦ ?_
  refine gElwecutisoStage2 x u D R S h E dv_D_u dv_D_x dv_E_u dv_E_x dv_R_u dv_R_x dv_S_u dv_S_x
      dv_h_u dv_h_x dv_u_x f fresh_f_ne_x fresh_f_ne_u fresh_f_not_D fresh_f_not_R fresh_f_not_S
      fresh_f_ne_h fresh_f_not_E fun dv_cache_0001 dv_cache_0002 dv_cache_0003 dv_cache_0004
      dv_cache_0005 dv_cache_0006 dv_cache_0007 dv_cache_0008 dv_cache_0009 dv_cache_0010
      dv_cache_0011 dv_cache_0012 dv_cache_0013 dv_cache_0014 dv_cache_0015 dv_cache_0016
      dv_cache_0017 dv_cache_0018 ↦ ?_
  refine gElwecutisoStage3 x u D R S h E f fresh_f_ne_x fresh_f_ne_u fresh_f_not_D fresh_f_not_R
      fresh_f_not_S fresh_f_ne_h fresh_f_not_E dv_cache_0001 dv_cache_0002 dv_cache_0003
      dv_cache_0004 dv_cache_0005 dv_cache_0006 dv_cache_0007 dv_cache_0008 dv_cache_0009
      dv_cache_0010 dv_cache_0011 dv_cache_0012 dv_cache_0013 dv_cache_0014 dv_cache_0015
      dv_cache_0016 dv_cache_0017 dv_cache_0018 fun p0007 ↦ ?_
  exact p0007

/-- Stage 1 of the certificate `gElwecutisofun11`, deriving `fresh_x_not_D` through `fresh_x_ne_u`.
-/
@[expose]
noncomputable def gElwecutisofun11Stage1 (D R S : Class) (f : Var) (E : Class) {Result : Type}
    (continuation : _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  let proofSupport : Finset Var := D.fv ∪ R.fv ∪ S.fv ∪ ({ f } : Finset Var) ∪ E.fv
  let x : Var := freshVar proofSupport 0
  let u : Var := freshVar proofSupport 1
  have fresh_x : x ∉ proofSupport :=
    by
    change freshVar proofSupport 0 ∉ proofSupport
    exact freshVar_not_mem proofSupport 0
  have fresh_u : u ∉ proofSupport :=
    by
    change freshVar proofSupport 1 ∉ proofSupport
    exact freshVar_not_mem proofSupport 1
  have fresh_x :
    x ∉ proofSupport :=
    fresh_x
  have fresh_u :
    u ∉ proofSupport :=
    fresh_u
  have fresh_x_not_D : x ∉ D.fv := by
    intro h
    exact
      fresh_x
        (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (h)))))
  have fresh_x_not_R : x ∉ R.fv := by
    intro h
    exact
      fresh_x
        (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_right _ (h)))))
  have fresh_x_not_S : x ∉ S.fv := by
    intro h
    exact
      fresh_x
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (h))))
  have fresh_x_ne_f : x ≠ f := by
    intro h
    exact
      fresh_x
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr h)))
  have fresh_x_not_E : x ∉ E.fv := by
    intro h
    exact fresh_x (Finset.mem_union_right _ (h))
  have fresh_u_not_D : u ∉ D.fv := by
    intro h
    exact
      fresh_u
        (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (h)))))
  have fresh_u_not_R : u ∉ R.fv := by
    intro h
    exact
      fresh_u
        (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_right _ (h)))))
  have fresh_u_not_S : u ∉ S.fv := by
    intro h
    exact
      fresh_u
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (h))))
  have fresh_u_ne_f : u ≠ f := by
    intro h
    exact
      fresh_u
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr h)))
  have fresh_u_not_E : u ∉ E.fv := by
    intro h
    exact fresh_u (Finset.mem_union_right _ (h))
  have fresh_x_ne_u : x ≠ u :=
    by
    change freshVar proofSupport 0 ≠ freshVar proofSupport 1
    exact freshVar_injective proofSupport (i := 0) (j := 1) (by decide)
  exact continuation fresh_x_not_D fresh_x_not_R fresh_x_not_S fresh_x_ne_f fresh_x_not_E
      fresh_u_not_D fresh_u_not_R fresh_u_not_S fresh_u_ne_f fresh_u_not_E fresh_x_ne_u

/-- Stage 2 of the certificate `gElwecutisofun11`, deriving `fresh_f_ne_x` through `p0005`. -/
@[expose]
noncomputable def gElwecutisofun11Stage2 (D R S : Class) (f : Var) (E : Class) (x u : Var)
    (fresh_x_not_D : x ∉ D.fv) (fresh_x_not_R : x ∉ R.fv) (fresh_x_not_S : x ∉ S.fv)
    (fresh_x_ne_f : x ≠ f) (fresh_x_not_E : x ∉ E.fv) (fresh_u_not_D : u ∉ D.fv)
    (fresh_u_not_R : u ∉ R.fv) (fresh_u_not_S : u ∉ S.fv) (fresh_u_ne_f : u ≠ f)
    (fresh_u_not_E : u ∉ E.fv) (fresh_x_ne_u : x ≠ u) {Result : Type}
    (continuation : _ → _ → _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  have fresh_f_ne_x : f ≠ x := Ne.symm fresh_x_ne_f
  have fresh_f_ne_u : f ≠ u := Ne.symm fresh_u_ne_f
  have fresh_u_ne_x : u ≠ x := Ne.symm fresh_x_ne_u
  have dv_cache_0001 : u ∉ (D).fv := by
    exact
      (by
        have compact_fv_not_mem_empty : u ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [fresh_u_not_D, not_false_eq_true])
  have dv_cache_0002 : x ∉ (D).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : x ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [fresh_x_not_D, not_false_eq_true])
  have dv_cache_0003 : u ∉ (E).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : u ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [fresh_u_not_E, not_false_eq_true])
  have dv_cache_0004 : x ∉ (E).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : x ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [fresh_x_not_E, not_false_eq_true])
  have dv_cache_0005 : u ∉ (R).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : u ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [fresh_u_not_R, not_false_eq_true])
  have dv_cache_0006 : x ∉ (R).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : x ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [fresh_x_not_R, not_false_eq_true])
  have dv_cache_0007 : u ∉ (S).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : u ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [fresh_u_not_S, not_false_eq_true])
  have dv_cache_0008 : x ∉ (S).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : x ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [fresh_x_not_S, not_false_eq_true])
  have dv_cache_0009 : f ≠ u :=
    by
    exact (show f ≠ u from (by exact fresh_f_ne_u))
  have dv_cache_0010 : f ≠ x :=
    by
    exact (show f ≠ x from (by exact fresh_f_ne_x))
  have dv_cache_0011 : u ≠ x :=
    by
    exact (show u ≠ x from (by exact fresh_u_ne_x))
  have dv_cache_0012 :
    x ∉ ((synWa (synWfun (.cv f)) (synWfun (synCcnv (.cv f))))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : x ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wa,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wfun,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_ccnv, Finset.mem_union,
          Finset.mem_singleton, fresh_x_ne_f, or_false, not_false_eq_true])
  have dv_cache_0013 :
    u ∉ ((synWa (synWfun (.cv f)) (synWfun (synCcnv (.cv f))))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : u ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wa,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wfun,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_ccnv, Finset.mem_union,
          Finset.mem_singleton, fresh_u_ne_f, or_false, not_false_eq_true])
  have dv_cache_0014 : x ≠ u :=
    by
    exact (show x ≠ u from (by exact fresh_x_ne_u))
  have p0000 :=
    @gElwecutiso x u D R S f E dv_cache_0001 dv_cache_0002 dv_cache_0003 dv_cache_0004
      dv_cache_0005 dv_cache_0006 dv_cache_0007 dv_cache_0008 dv_cache_0009 dv_cache_0010
      dv_cache_0011
  have p0001 :=
    @gBiimpi (.classMem (.cv f) (synCwecutiso R D S E))
      (synWrex x D (synWrex u E (synWiso (.cv f) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))))
      p0000
  have p0002 :=
    @gIsof1o (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
      (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
      (synCin R (synCxp
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
      (synCin S (synCxp
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
      (.cv f)
  have p0003 :=
    @gF1of (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
      (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (.cv f)
  have p0004 :=
    @gSyl
      (synWiso (.cv f) (synCin R (synCxp
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
        (synCin S (synCxp
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
      (synWf1o (.cv f)
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
      (synWf (.cv f) (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
      p0002 p0003
  have p0005 :=
    @gFfun (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
      (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (.cv f)
  exact continuation dv_cache_0001 dv_cache_0012 dv_cache_0013 dv_cache_0014 p0001 p0002 p0004 p0005

/-- Stage 3 of the certificate `gElwecutisofun11`, deriving `p0006` through `p0017`. -/
@[expose]
noncomputable def gElwecutisofun11Stage3 (D R S : Class) (f : Var) (E : Class) (x u : Var)
    (dv_cache_0001 : u ∉ (D).fv)
    (dv_cache_0012 : x ∉ ((synWa (synWfun (.cv f)) (synWfun (synCcnv (.cv f))))).fv)
    (dv_cache_0013 : u ∉ ((synWa (synWfun (.cv f)) (synWfun (synCcnv (.cv f))))).fv)
    (dv_cache_0014 : x ≠ u) (p0001 : _) (p0002 : _) (p0004 : _) (p0005 : _) {Result : Type}
    (continuation : _ → Result) :=
  show Result from by
  have p0006 :=
    @gSyl
      (synWiso (.cv f) (synCin R (synCxp
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
        (synCin S (synCxp
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
      (synWf (.cv f) (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
      (synWfun (.cv f)) p0004 p0005
  have p0008 :=
    @gF1ocnv (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
      (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))) (.cv f)
  have p0009 :=
    @gSyl
      (synWiso (.cv f) (synCin R (synCxp
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
        (synCin S (synCxp
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
      (synWf1o (.cv f)
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
      (synWf1o (synCcnv (.cv f))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))
      p0002 p0008
  have p0010 :=
    @gF1of (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
      (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
      (synCcnv (.cv f))
  have p0011 :=
    @gSyl
      (synWiso (.cv f) (synCin R (synCxp
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
        (synCin S (synCxp
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
      (synWf1o (synCcnv (.cv f))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))
      (synWf (synCcnv (.cv f))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))
      p0009 p0010
  have p0012 :=
    @gFfun (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
      (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
      (synCcnv (.cv f))
  have p0013 :=
    @gSyl
      (synWiso (.cv f) (synCin R (synCxp
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
        (synCin S (synCxp
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
      (synWf (synCcnv (.cv f))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x)))))
      (synWfun (synCcnv (.cv f))) p0011 p0012
  have p0014 :=
    @gJca
      (synWiso (.cv f) (synCin R (synCxp
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
        (synCin S (synCxp
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
      (synWfun (.cv f)) (synWfun (synCcnv (.cv f))) p0006 p0013
  have p0015 :=
    @gA1i
      (.imp (synWiso (.cv f) (synCin R (synCxp
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
              (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
          (synCin S (synCxp
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
              (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
          (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
        (synWa (synWfun (.cv f)) (synWfun (synCcnv (.cv f)))))
      (synWa (.classMem (.cv x) D) (.classMem (.cv u) E)) p0014
  have p0016 :=
    @gRexlimivv
      (synWiso (.cv f) (synCin R (synCxp
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
        (synCin S (synCxp
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
        (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))
      (synWa (synWfun (.cv f)) (synWfun (synCcnv (.cv f)))) x u D E dv_cache_0001
      dv_cache_0012 dv_cache_0013 dv_cache_0014 p0015
  have p0017 :=
    @gSyl (.classMem (.cv f) (synCwecutiso R D S E))
      (synWrex x D (synWrex u E (synWiso (.cv f) (synCin R (synCxp
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
                (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))))
            (synCin S (synCxp
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))
                (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u))))))
            (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (.cv x))))
            (synCin E (synCima (synCcnv (synCdif S (synCid))) (synCsn (.cv u)))))))
      (synWa (synWfun (.cv f)) (synWfun (synCcnv (.cv f)))) p0001 p0016
  exact continuation p0017

/-- Checked nominal proof certificate identified upstream as `g_elwecutisofun11`. -/
@[expose]
noncomputable def gElwecutisofun11 (D : Class) (R : Class) (S : Class) (f : Var)
    (E : Class) :
    Nominal.NPrf
      (.imp (.classMem (.cv f) (synCwecutiso R D S E))
        (synWa (synWfun (.cv f)) (synWfun (synCcnv (.cv f))))) :=
  by
  let proofSupport : Finset Var := D.fv ∪ R.fv ∪ S.fv ∪ ({ f } : Finset Var) ∪ E.fv
  let x : Var := freshVar proofSupport 0
  let u : Var := freshVar proofSupport 1
  refine gElwecutisofun11Stage1 D R S f E fun fresh_x_not_D fresh_x_not_R fresh_x_not_S fresh_x_ne_f
      fresh_x_not_E fresh_u_not_D fresh_u_not_R fresh_u_not_S fresh_u_ne_f fresh_u_not_E
      fresh_x_ne_u ↦ ?_
  refine gElwecutisofun11Stage2 D R S f E x u fresh_x_not_D fresh_x_not_R fresh_x_not_S fresh_x_ne_f
      fresh_x_not_E fresh_u_not_D fresh_u_not_R fresh_u_not_S fresh_u_ne_f fresh_u_not_E
      fresh_x_ne_u fun dv_cache_0001 dv_cache_0012 dv_cache_0013 dv_cache_0014 p0001 p0002 p0004
      p0005 ↦ ?_
  refine gElwecutisofun11Stage3 D R S f E x u dv_cache_0001 dv_cache_0012 dv_cache_0013
      dv_cache_0014 p0001 p0002 p0004 p0005 fun p0017 ↦ ?_
  exact p0017


end NFChoice.DirectNominalPrf.WPPReplay

end
