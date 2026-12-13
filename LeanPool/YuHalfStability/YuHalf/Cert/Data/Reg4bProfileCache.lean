/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.YuHalfStability.YuHalf.Cert.Check2Eval
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.Reg4bProfile.Part0
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.Reg4bProfile.Part1
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.Reg4bProfile.Part2
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.Reg4bProfile.Part3
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.Reg4bProfile.Part4
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.Reg4bProfile.Part5
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.Reg4bProfile.Part6
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.Reg4bProfile.Part7

/-!
# Shared Region 4b profile enclosures

The same exact spatial intervals recur across noise bands and subdivision trees.
Each cached value and derivative enclosure is checked against the original evaluator.
The lookup uses the original evaluator for intervals outside the table.
-/

@[expose] public section

namespace YuHalf.Cert.Data

/-- Precomputed profile enclosures for a block of exact intervals. -/
def region4bIntervals : IntervalTable :=
  .node
    6277101735386680763835789423255616040885730481420405571584
    6277101735386680763835789423255767761076092117381831196672
    ⟨6277101735386680763835789423280912490559364265737453729931,
      54849138133799245336345556, true⟩
    ⟨6277101735386680763835789423264950446987881833226113577220,
      289653360283718314372104082, true⟩
    (
      .node
        6277101735386680763835789423215182610154354497700476485632
        6277101735386680763835789423215258470249535315681189298176
        ⟨6277101735386680763835789423223789939331188045001669497991,
          74968678224140610308733602, true⟩
        ⟨6277101735386680763835789423364260799888060880076300568511,
          85827530668242828504361690, true⟩
        (
          .node
            6277101735386680763835789423210432438377633716015762243584
            6277101735386680763835789423211660707010362179257263718400
            ⟨6277101735386680763835789423215256975171069531582366170199,
              1301433190072486457036448774, true⟩
            ⟨6277101735386680763835789423375663767830195763247359682620,
              2202458508369637918849319610, true⟩
            region4bIntervalsPart0
            region4bIntervalsPart1
        )
        (
          .node
            6277101735386680763835789423228306406620636008363793055744
            6277101735386680763835789423228609847001359280286644305920
            ⟨6277101735386680763835789423247634538829025054685424746692,
              247203269742878111570185070, true⟩
            ⟨6277101735386680763835789423336755659845419982202360100733,
              316010969048922769309566779, true⟩
            region4bIntervalsPart2
            region4bIntervalsPart3
        )
    )
    (
      .node
        6277101735386680763835789423285296303125225516374293479424
        6277101735386680763835789423285315268149020720869471682560
        ⟨6277101735386680763835789423245632252741199973094541569191,
          93663325139432026133768703, true⟩
        ⟨6277101735386680763835789422425081943239269587583563411674,
          3285440137208886821211740751, true⟩
        (
          .node
            6277101735386680763835789423280801592485762051017059336192
            6277101735386680763835789423281105032866485322939910586368
            ⟨6277101735386680763835789423269431861794373411369221598807,
              485496597375790434104615424, true⟩
            ⟨6277101735386680763835789422954047799697151747615502378534,
              7183525698158024710488837202, true⟩
            region4bIntervalsPart4
            region4bIntervalsPart5
        )
        (
          .node
            6277101735386680763835789423286249238902536747821255622656
            6277101735386680763835789423286258834751229938940329852928
            ⟨6277101735386680763835789423233317565222908195695184263597,
              85855235115999834187964748, true⟩
            ⟨6277101735386680763835789421789913667736271216279706725051,
              6534765618764135456335540909, true⟩
            region4bIntervalsPart6
            region4bIntervalsPart7
        )
    )

theorem region4bIntervals_checked : region4bIntervals.Checked :=
  ⟨by decide +kernel, by decide +kernel,
    ⟨by decide +kernel, by decide +kernel,
      ⟨by decide +kernel, by decide +kernel,
        region4bIntervalsPart0_checked,
        region4bIntervalsPart1_checked⟩,
      ⟨by decide +kernel, by decide +kernel,
        region4bIntervalsPart2_checked,
        region4bIntervalsPart3_checked⟩⟩,
    ⟨by decide +kernel, by decide +kernel,
      ⟨by decide +kernel, by decide +kernel,
        region4bIntervalsPart4_checked,
        region4bIntervalsPart5_checked⟩,
      ⟨by decide +kernel, by decide +kernel,
        region4bIntervalsPart6_checked,
        region4bIntervalsPart7_checked⟩⟩⟩

open YuHalf.Cert.Check2Eval YuHalf.Cert.KernelEval

/-- Use the checked cache in place of exact interval replay when proving the same leaf result. -/
theorem checkReg4bLeaf_eq_cached (al mu lam : B) :
    checkReg4bLeaf al mu lam = checkReg4bLeafWith
      (fun a b => (region4bIntervals.read a b).1)
      (fun a b => (region4bIntervals.read a b).2) al mu lam := by
  have values : (fun a b => (region4bIntervals.read a b).1) = GValEncl := by
    funext a b
    exact congrArg Prod.fst (region4bIntervals.read_eq region4bIntervals_checked a b)
  have derivatives : (fun a b => (region4bIntervals.read a b).2) = GDerivSafe := by
    funext a b
    exact congrArg Prod.snd (region4bIntervals.read_eq region4bIntervals_checked a b)
  rw [values, derivatives]
  rfl

end YuHalf.Cert.Data
