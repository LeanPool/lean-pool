/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Coeff.B1.Rows0To255
public import LeanPool.SandierSerfaty.CertData.Coeff.B1.Rows256To512

/-!
# Coefficient certificate A1, block 1

The final enclosure test, with the row bounds checked in two modules.
-/

public section

namespace SandierSerfaty.CertData

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Assemble

theorem fin_b1 : coeffFinB s3lo s3hi 1 256 rowCk1 cosB1 = true := by
  decide +kernel

end SandierSerfaty.CertData
