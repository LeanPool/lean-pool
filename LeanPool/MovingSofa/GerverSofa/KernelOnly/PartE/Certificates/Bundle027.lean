/-
Copyright (c) 2026 Dawid Trela. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dawid Trela
-/
module

import LeanPool.MovingSofa.GerverSofa.KernelOnly.PartE.FixedPointResiduals
import LeanPool.MovingSofa.GerverSofa.KernelOnly.PartE.ReplayData

import LeanPool.MovingSofa.KernelCertificate -- shake: keep

public import LeanPool.MovingSofa.GerverSofa.KernelOnly.Core.Bundle005
/-!
# Gerver sofa: related certificate and semantic modules

* `GerverSofa.KernelOnly.PartE.Certificates.Batch040`.
-/

-- Check for a containing rectangle before replaying the cell's own residuals.
open GerverSofa.PartE.FixedPointResiduals.BinaryGrid.ShortTaylor.DyadicReplay
open GerverSofa.PartE.ReplayData.Bundle027

noncomputable section

@[instance_reducible] private def chooseRectangle (cell : GerverSofa.PartE.AngleCell)
    [DyadicCell cell] : Decidable (cell.rejected = true) :=
  decideWithRectangleCover cover coverChecked cell

-- Reuse the integer endpoints in both the lookup and its containment check.
@[instance_reducible] private def chooseSharedRectangle (cell : GerverSofa.PartE.AngleCell)
    [DyadicCell cell] : Decidable (cell.rejected = true) :=
  decideWithSharedCover cover coverChecked cell

end

attribute [local instance 1100] chooseRectangle
attribute [local instance 1200] chooseSharedRectangle

@[expose] public section

noncomputable section

namespace GerverSofa.PartE.CoverCertificate1d94560d47

private abbrev cellRoot : AngleCell :=
  (childHL (childLH (childHL (childHL (childHH (childHH (childHL (childHH (childHH
    (e24PhiBelowRoot))))))))))

private abbrev cell0 : AngleCell :=
  childLL cellRoot

private abbrev cell1 : AngleCell :=
  childLH cellRoot

private abbrev cell2 : AngleCell :=
  childHL cellRoot

private abbrev cell3 : AngleCell :=
  childHH cellRoot

private abbrev cell00 : AngleCell :=
  childLL cell0

private abbrev cell01 : AngleCell :=
  childLH cell0

private abbrev cell02 : AngleCell :=
  childHL cell0

private abbrev cell03 : AngleCell :=
  childHH cell0

private abbrev cell10 : AngleCell :=
  childLL cell1

private abbrev cell11 : AngleCell :=
  childLH cell1

private abbrev cell12 : AngleCell :=
  childHL cell1

private abbrev cell13 : AngleCell :=
  childHH cell1

private abbrev cell20 : AngleCell :=
  childLL cell2

private abbrev cell21 : AngleCell :=
  childLH cell2

private abbrev cell22 : AngleCell :=
  childHL cell2

private abbrev cell23 : AngleCell :=
  childHH cell2

private abbrev cell30 : AngleCell :=
  childLL cell3

private abbrev cell31 : AngleCell :=
  childLH cell3

private abbrev cell32 : AngleCell :=
  childHL cell3

private abbrev cell33 : AngleCell :=
  childHH cell3

private abbrev cell000 : AngleCell :=
  childLL cell00

private abbrev cell001 : AngleCell :=
  childLH cell00

private abbrev cell002 : AngleCell :=
  childHL cell00

private abbrev cell003 : AngleCell :=
  childHH cell00

private abbrev cell010 : AngleCell :=
  childLL cell01

private abbrev cell011 : AngleCell :=
  childLH cell01

private abbrev cell012 : AngleCell :=
  childHL cell01

private abbrev cell013 : AngleCell :=
  childHH cell01

private abbrev cell020 : AngleCell :=
  childLL cell02

private abbrev cell021 : AngleCell :=
  childLH cell02

private abbrev cell022 : AngleCell :=
  childHL cell02

private abbrev cell023 : AngleCell :=
  childHH cell02

private abbrev cell030 : AngleCell :=
  childLL cell03

private abbrev cell031 : AngleCell :=
  childLH cell03

private abbrev cell032 : AngleCell :=
  childHL cell03

private abbrev cell033 : AngleCell :=
  childHH cell03

private abbrev cell120 : AngleCell :=
  childLL cell12

private abbrev cell121 : AngleCell :=
  childLH cell12

private abbrev cell122 : AngleCell :=
  childHL cell12

private abbrev cell123 : AngleCell :=
  childHH cell12

private abbrev cell200 : AngleCell :=
  childLL cell20

private abbrev cell201 : AngleCell :=
  childLH cell20

private abbrev cell202 : AngleCell :=
  childHL cell20

private abbrev cell203 : AngleCell :=
  childHH cell20

private abbrev cell210 : AngleCell :=
  childLL cell21

private abbrev cell211 : AngleCell :=
  childLH cell21

private abbrev cell212 : AngleCell :=
  childHL cell21

private abbrev cell213 : AngleCell :=
  childHH cell21

private abbrev cell220 : AngleCell :=
  childLL cell22

private abbrev cell221 : AngleCell :=
  childLH cell22

private abbrev cell222 : AngleCell :=
  childHL cell22

private abbrev cell223 : AngleCell :=
  childHH cell22

private abbrev cell230 : AngleCell :=
  childLL cell23

private abbrev cell231 : AngleCell :=
  childLH cell23

private abbrev cell232 : AngleCell :=
  childHL cell23

private abbrev cell233 : AngleCell :=
  childHH cell23

private abbrev cell300 : AngleCell :=
  childLL cell30

private abbrev cell301 : AngleCell :=
  childLH cell30

private abbrev cell302 : AngleCell :=
  childHL cell30

private abbrev cell303 : AngleCell :=
  childHH cell30

private abbrev cell310 : AngleCell :=
  childLL cell31

private abbrev cell311 : AngleCell :=
  childLH cell31

private abbrev cell312 : AngleCell :=
  childHL cell31

private abbrev cell313 : AngleCell :=
  childHH cell31

private abbrev cell320 : AngleCell :=
  childLL cell32

private abbrev cell321 : AngleCell :=
  childLH cell32

private abbrev cell322 : AngleCell :=
  childHL cell32

private abbrev cell323 : AngleCell :=
  childHH cell32

private abbrev cell330 : AngleCell :=
  childLL cell33

private abbrev cell331 : AngleCell :=
  childLH cell33

private abbrev cell332 : AngleCell :=
  childHL cell33

private abbrev cell333 : AngleCell :=
  childHH cell33

end GerverSofa.PartE.CoverCertificate1d94560d47

namespace GerverSofa.PartE.CoverCertificatefa0ec53117

private abbrev cellRoot : AngleCell :=
  (childHH (childLH (childHL (childHL (childHH (childHH (childHL (childHH (childHH
    (e24PhiBelowRoot))))))))))

private abbrev cell0 : AngleCell :=
  childLL cellRoot

private abbrev cell1 : AngleCell :=
  childLH cellRoot

private abbrev cell2 : AngleCell :=
  childHL cellRoot

private abbrev cell3 : AngleCell :=
  childHH cellRoot

private abbrev cell00 : AngleCell :=
  childLL cell0

private abbrev cell01 : AngleCell :=
  childLH cell0

private abbrev cell02 : AngleCell :=
  childHL cell0

private abbrev cell03 : AngleCell :=
  childHH cell0

private abbrev cell10 : AngleCell :=
  childLL cell1

private abbrev cell11 : AngleCell :=
  childLH cell1

private abbrev cell12 : AngleCell :=
  childHL cell1

private abbrev cell13 : AngleCell :=
  childHH cell1

private abbrev cell20 : AngleCell :=
  childLL cell2

private abbrev cell21 : AngleCell :=
  childLH cell2

private abbrev cell22 : AngleCell :=
  childHL cell2

private abbrev cell23 : AngleCell :=
  childHH cell2

private abbrev cell30 : AngleCell :=
  childLL cell3

private abbrev cell31 : AngleCell :=
  childLH cell3

private abbrev cell32 : AngleCell :=
  childHL cell3

private abbrev cell33 : AngleCell :=
  childHH cell3

private abbrev cell220 : AngleCell :=
  childLL cell22

private abbrev cell221 : AngleCell :=
  childLH cell22

private abbrev cell222 : AngleCell :=
  childHL cell22

private abbrev cell223 : AngleCell :=
  childHH cell22

end GerverSofa.PartE.CoverCertificatefa0ec53117

namespace GerverSofa.PartE.CoverCertificate38482fd67b

private abbrev cellRoot : AngleCell :=
  (childLL (childHL (childHL (childHL (childHH (childHH (childHL (childHH (childHH
    (e24PhiBelowRoot))))))))))

private abbrev cell0 : AngleCell :=
  childLL cellRoot

private abbrev cell1 : AngleCell :=
  childLH cellRoot

private abbrev cell2 : AngleCell :=
  childHL cellRoot

private abbrev cell3 : AngleCell :=
  childHH cellRoot

private abbrev cell00 : AngleCell :=
  childLL cell0

private abbrev cell01 : AngleCell :=
  childLH cell0

private abbrev cell02 : AngleCell :=
  childHL cell0

private abbrev cell03 : AngleCell :=
  childHH cell0

private abbrev cell10 : AngleCell :=
  childLL cell1

private abbrev cell11 : AngleCell :=
  childLH cell1

private abbrev cell12 : AngleCell :=
  childHL cell1

private abbrev cell13 : AngleCell :=
  childHH cell1

private abbrev cell20 : AngleCell :=
  childLL cell2

private abbrev cell21 : AngleCell :=
  childLH cell2

private abbrev cell22 : AngleCell :=
  childHL cell2

private abbrev cell23 : AngleCell :=
  childHH cell2

private abbrev cell30 : AngleCell :=
  childLL cell3

private abbrev cell31 : AngleCell :=
  childLH cell3

private abbrev cell32 : AngleCell :=
  childHL cell3

private abbrev cell33 : AngleCell :=
  childHH cell3

private abbrev cell100 : AngleCell :=
  childLL cell10

private abbrev cell101 : AngleCell :=
  childLH cell10

private abbrev cell102 : AngleCell :=
  childHL cell10

private abbrev cell103 : AngleCell :=
  childHH cell10

private abbrev cell110 : AngleCell :=
  childLL cell11

private abbrev cell111 : AngleCell :=
  childLH cell11

private abbrev cell112 : AngleCell :=
  childHL cell11

private abbrev cell113 : AngleCell :=
  childHH cell11

private abbrev cell120 : AngleCell :=
  childLL cell12

private abbrev cell121 : AngleCell :=
  childLH cell12

private abbrev cell122 : AngleCell :=
  childHL cell12

private abbrev cell123 : AngleCell :=
  childHH cell12

private abbrev cell130 : AngleCell :=
  childLL cell13

private abbrev cell131 : AngleCell :=
  childLH cell13

private abbrev cell132 : AngleCell :=
  childHL cell13

private abbrev cell133 : AngleCell :=
  childHH cell13

private abbrev cell230 : AngleCell :=
  childLL cell23

private abbrev cell231 : AngleCell :=
  childLH cell23

private abbrev cell232 : AngleCell :=
  childHL cell23

private abbrev cell233 : AngleCell :=
  childHH cell23

private abbrev cell300 : AngleCell :=
  childLL cell30

private abbrev cell301 : AngleCell :=
  childLH cell30

private abbrev cell302 : AngleCell :=
  childHL cell30

private abbrev cell303 : AngleCell :=
  childHH cell30

private abbrev cell310 : AngleCell :=
  childLL cell31

private abbrev cell311 : AngleCell :=
  childLH cell31

private abbrev cell312 : AngleCell :=
  childHL cell31

private abbrev cell313 : AngleCell :=
  childHH cell31

private abbrev cell320 : AngleCell :=
  childLL cell32

private abbrev cell321 : AngleCell :=
  childLH cell32

private abbrev cell322 : AngleCell :=
  childHL cell32

private abbrev cell323 : AngleCell :=
  childHH cell32

private abbrev cell330 : AngleCell :=
  childLL cell33

private abbrev cell331 : AngleCell :=
  childLH cell33

private abbrev cell332 : AngleCell :=
  childHL cell33

private abbrev cell333 : AngleCell :=
  childHH cell33

end GerverSofa.PartE.CoverCertificate38482fd67b

namespace GerverSofa.PartE.CoverCertificate774f03a3cd

private abbrev cellRoot : AngleCell :=
  (childLL (childLH (childHL (childHL (childHL (childHH (childHH (childHL (childHH (childHH
    (e24PhiBelowRoot)))))))))))

private abbrev cell0 : AngleCell :=
  childLL cellRoot

private abbrev cell1 : AngleCell :=
  childLH cellRoot

private abbrev cell2 : AngleCell :=
  childHL cellRoot

private abbrev cell3 : AngleCell :=
  childHH cellRoot

private abbrev cell00 : AngleCell :=
  childLL cell0

private abbrev cell01 : AngleCell :=
  childLH cell0

private abbrev cell02 : AngleCell :=
  childHL cell0

private abbrev cell03 : AngleCell :=
  childHH cell0

private abbrev cell10 : AngleCell :=
  childLL cell1

private abbrev cell11 : AngleCell :=
  childLH cell1

private abbrev cell12 : AngleCell :=
  childHL cell1

private abbrev cell13 : AngleCell :=
  childHH cell1

private abbrev cell20 : AngleCell :=
  childLL cell2

private abbrev cell21 : AngleCell :=
  childLH cell2

private abbrev cell22 : AngleCell :=
  childHL cell2

private abbrev cell23 : AngleCell :=
  childHH cell2

private abbrev cell30 : AngleCell :=
  childLL cell3

private abbrev cell31 : AngleCell :=
  childLH cell3

private abbrev cell32 : AngleCell :=
  childHL cell3

private abbrev cell33 : AngleCell :=
  childHH cell3

end GerverSofa.PartE.CoverCertificate774f03a3cd

namespace GerverSofa.PartE.CoverCertificate141819f8d7

private abbrev cellRoot : AngleCell :=
  (childLH (childLH (childHL (childHL (childHL (childHH (childHH (childHL (childHH (childHH
    (e24PhiBelowRoot)))))))))))

private abbrev cell0 : AngleCell :=
  childLL cellRoot

private abbrev cell1 : AngleCell :=
  childLH cellRoot

private abbrev cell2 : AngleCell :=
  childHL cellRoot

private abbrev cell3 : AngleCell :=
  childHH cellRoot

private abbrev cell00 : AngleCell :=
  childLL cell0

private abbrev cell01 : AngleCell :=
  childLH cell0

private abbrev cell02 : AngleCell :=
  childHL cell0

private abbrev cell03 : AngleCell :=
  childHH cell0

private abbrev cell10 : AngleCell :=
  childLL cell1

private abbrev cell11 : AngleCell :=
  childLH cell1

private abbrev cell12 : AngleCell :=
  childHL cell1

private abbrev cell13 : AngleCell :=
  childHH cell1

private abbrev cell20 : AngleCell :=
  childLL cell2

private abbrev cell21 : AngleCell :=
  childLH cell2

private abbrev cell22 : AngleCell :=
  childHL cell2

private abbrev cell23 : AngleCell :=
  childHH cell2

private abbrev cell30 : AngleCell :=
  childLL cell3

private abbrev cell31 : AngleCell :=
  childLH cell3

private abbrev cell32 : AngleCell :=
  childHL cell3

private abbrev cell33 : AngleCell :=
  childHH cell3

end GerverSofa.PartE.CoverCertificate141819f8d7

namespace GerverSofa.PartE.CoverCertificated9624571ac

private abbrev cellRoot : AngleCell :=
  (childHL (childLH (childHL (childHL (childHL (childHH (childHH (childHL (childHH (childHH
    (e24PhiBelowRoot)))))))))))

private abbrev cell0 : AngleCell :=
  childLL cellRoot

private abbrev cell1 : AngleCell :=
  childLH cellRoot

private abbrev cell2 : AngleCell :=
  childHL cellRoot

private abbrev cell3 : AngleCell :=
  childHH cellRoot

private abbrev cell00 : AngleCell :=
  childLL cell0

private abbrev cell01 : AngleCell :=
  childLH cell0

private abbrev cell02 : AngleCell :=
  childHL cell0

private abbrev cell03 : AngleCell :=
  childHH cell0

private abbrev cell10 : AngleCell :=
  childLL cell1

private abbrev cell11 : AngleCell :=
  childLH cell1

private abbrev cell12 : AngleCell :=
  childHL cell1

private abbrev cell13 : AngleCell :=
  childHH cell1

private abbrev cell20 : AngleCell :=
  childLL cell2

private abbrev cell21 : AngleCell :=
  childLH cell2

private abbrev cell22 : AngleCell :=
  childHL cell2

private abbrev cell23 : AngleCell :=
  childHH cell2

private abbrev cell30 : AngleCell :=
  childLL cell3

private abbrev cell31 : AngleCell :=
  childLH cell3

private abbrev cell32 : AngleCell :=
  childHL cell3

private abbrev cell33 : AngleCell :=
  childHH cell3

end GerverSofa.PartE.CoverCertificated9624571ac

namespace GerverSofa.PartE.CoverCertificate6840dd8bca

private abbrev cellRoot : AngleCell :=
  (childHH (childLH (childHL (childHL (childHL (childHH (childHH (childHL (childHH (childHH
    (e24PhiBelowRoot)))))))))))

private abbrev cell0 : AngleCell :=
  childLL cellRoot

private abbrev cell1 : AngleCell :=
  childLH cellRoot

private abbrev cell2 : AngleCell :=
  childHL cellRoot

private abbrev cell3 : AngleCell :=
  childHH cellRoot

private abbrev cell00 : AngleCell :=
  childLL cell0

private abbrev cell01 : AngleCell :=
  childLH cell0

private abbrev cell02 : AngleCell :=
  childHL cell0

private abbrev cell03 : AngleCell :=
  childHH cell0

private abbrev cell10 : AngleCell :=
  childLL cell1

private abbrev cell11 : AngleCell :=
  childLH cell1

private abbrev cell12 : AngleCell :=
  childHL cell1

private abbrev cell13 : AngleCell :=
  childHH cell1

private abbrev cell20 : AngleCell :=
  childLL cell2

private abbrev cell21 : AngleCell :=
  childLH cell2

private abbrev cell22 : AngleCell :=
  childHL cell2

private abbrev cell23 : AngleCell :=
  childHH cell2

private abbrev cell30 : AngleCell :=
  childLL cell3

private abbrev cell31 : AngleCell :=
  childLH cell3

private abbrev cell32 : AngleCell :=
  childHL cell3

private abbrev cell33 : AngleCell :=
  childHH cell3

end GerverSofa.PartE.CoverCertificate6840dd8bca

namespace GerverSofa.PartE.CoverCertificate781ead79bd

private abbrev cellRoot : AngleCell :=
  (childHL (childHL (childHL (childHL (childHH (childHH (childHL (childHH (childHH
    (e24PhiBelowRoot))))))))))

private abbrev cell0 : AngleCell :=
  childLL cellRoot

private abbrev cell1 : AngleCell :=
  childLH cellRoot

private abbrev cell2 : AngleCell :=
  childHL cellRoot

private abbrev cell3 : AngleCell :=
  childHH cellRoot

private abbrev cell00 : AngleCell :=
  childLL cell0

private abbrev cell01 : AngleCell :=
  childLH cell0

private abbrev cell02 : AngleCell :=
  childHL cell0

private abbrev cell03 : AngleCell :=
  childHH cell0

private abbrev cell10 : AngleCell :=
  childLL cell1

private abbrev cell11 : AngleCell :=
  childLH cell1

private abbrev cell12 : AngleCell :=
  childHL cell1

private abbrev cell13 : AngleCell :=
  childHH cell1

private abbrev cell20 : AngleCell :=
  childLL cell2

private abbrev cell21 : AngleCell :=
  childLH cell2

private abbrev cell22 : AngleCell :=
  childHL cell2

private abbrev cell23 : AngleCell :=
  childHH cell2

private abbrev cell30 : AngleCell :=
  childLL cell3

private abbrev cell31 : AngleCell :=
  childLH cell3

private abbrev cell32 : AngleCell :=
  childHL cell3

private abbrev cell33 : AngleCell :=
  childHH cell3

private abbrev cell100 : AngleCell :=
  childLL cell10

private abbrev cell101 : AngleCell :=
  childLH cell10

private abbrev cell102 : AngleCell :=
  childHL cell10

private abbrev cell103 : AngleCell :=
  childHH cell10

private abbrev cell110 : AngleCell :=
  childLL cell11

private abbrev cell111 : AngleCell :=
  childLH cell11

private abbrev cell112 : AngleCell :=
  childHL cell11

private abbrev cell113 : AngleCell :=
  childHH cell11

private abbrev cell120 : AngleCell :=
  childLL cell12

private abbrev cell121 : AngleCell :=
  childLH cell12

private abbrev cell122 : AngleCell :=
  childHL cell12

private abbrev cell123 : AngleCell :=
  childHH cell12

private abbrev cell130 : AngleCell :=
  childLL cell13

private abbrev cell131 : AngleCell :=
  childLH cell13

private abbrev cell132 : AngleCell :=
  childHL cell13

private abbrev cell133 : AngleCell :=
  childHH cell13

private abbrev cell310 : AngleCell :=
  childLL cell31

private abbrev cell311 : AngleCell :=
  childLH cell31

private abbrev cell312 : AngleCell :=
  childHL cell31

private abbrev cell313 : AngleCell :=
  childHH cell31

end GerverSofa.PartE.CoverCertificate781ead79bd

namespace GerverSofa.PartE.CoverCertificatefcce63a7f6

private abbrev cellRoot : AngleCell :=
  (childHH (childHL (childHL (childHL (childHH (childHH (childHL (childHH (childHH
    (e24PhiBelowRoot))))))))))

private abbrev cell0 : AngleCell :=
  childLL cellRoot

private abbrev cell1 : AngleCell :=
  childLH cellRoot

private abbrev cell2 : AngleCell :=
  childHL cellRoot

private abbrev cell3 : AngleCell :=
  childHH cellRoot

private abbrev cell00 : AngleCell :=
  childLL cell0

private abbrev cell01 : AngleCell :=
  childLH cell0

private abbrev cell02 : AngleCell :=
  childHL cell0

private abbrev cell03 : AngleCell :=
  childHH cell0

private abbrev cell10 : AngleCell :=
  childLL cell1

private abbrev cell11 : AngleCell :=
  childLH cell1

private abbrev cell12 : AngleCell :=
  childHL cell1

private abbrev cell13 : AngleCell :=
  childHH cell1

private abbrev cell20 : AngleCell :=
  childLL cell2

private abbrev cell21 : AngleCell :=
  childLH cell2

private abbrev cell22 : AngleCell :=
  childHL cell2

private abbrev cell23 : AngleCell :=
  childHH cell2

private abbrev cell30 : AngleCell :=
  childLL cell3

private abbrev cell31 : AngleCell :=
  childLH cell3

private abbrev cell32 : AngleCell :=
  childHL cell3

private abbrev cell33 : AngleCell :=
  childHH cell3

private abbrev cell000 : AngleCell :=
  childLL cell00

private abbrev cell001 : AngleCell :=
  childLH cell00

private abbrev cell002 : AngleCell :=
  childHL cell00

private abbrev cell003 : AngleCell :=
  childHH cell00

private abbrev cell010 : AngleCell :=
  childLL cell01

private abbrev cell011 : AngleCell :=
  childLH cell01

private abbrev cell012 : AngleCell :=
  childHL cell01

private abbrev cell013 : AngleCell :=
  childHH cell01

private abbrev cell020 : AngleCell :=
  childLL cell02

private abbrev cell021 : AngleCell :=
  childLH cell02

private abbrev cell022 : AngleCell :=
  childHL cell02

private abbrev cell023 : AngleCell :=
  childHH cell02

private abbrev cell030 : AngleCell :=
  childLL cell03

private abbrev cell031 : AngleCell :=
  childLH cell03

private abbrev cell032 : AngleCell :=
  childHL cell03

private abbrev cell033 : AngleCell :=
  childHH cell03

private abbrev cell100 : AngleCell :=
  childLL cell10

private abbrev cell101 : AngleCell :=
  childLH cell10

private abbrev cell102 : AngleCell :=
  childHL cell10

private abbrev cell103 : AngleCell :=
  childHH cell10

private abbrev cell110 : AngleCell :=
  childLL cell11

private abbrev cell111 : AngleCell :=
  childLH cell11

private abbrev cell112 : AngleCell :=
  childHL cell11

private abbrev cell113 : AngleCell :=
  childHH cell11

private abbrev cell120 : AngleCell :=
  childLL cell12

private abbrev cell121 : AngleCell :=
  childLH cell12

private abbrev cell122 : AngleCell :=
  childHL cell12

private abbrev cell123 : AngleCell :=
  childHH cell12

private abbrev cell130 : AngleCell :=
  childLL cell13

private abbrev cell131 : AngleCell :=
  childLH cell13

private abbrev cell132 : AngleCell :=
  childHL cell13

private abbrev cell133 : AngleCell :=
  childHH cell13

private abbrev cell200 : AngleCell :=
  childLL cell20

private abbrev cell201 : AngleCell :=
  childLH cell20

private abbrev cell202 : AngleCell :=
  childHL cell20

private abbrev cell203 : AngleCell :=
  childHH cell20

private abbrev cell210 : AngleCell :=
  childLL cell21

private abbrev cell211 : AngleCell :=
  childLH cell21

private abbrev cell212 : AngleCell :=
  childHL cell21

private abbrev cell213 : AngleCell :=
  childHH cell21

private abbrev cell220 : AngleCell :=
  childLL cell22

private abbrev cell221 : AngleCell :=
  childLH cell22

private abbrev cell222 : AngleCell :=
  childHL cell22

private abbrev cell223 : AngleCell :=
  childHH cell22

private abbrev cell230 : AngleCell :=
  childLL cell23

private abbrev cell231 : AngleCell :=
  childLH cell23

private abbrev cell232 : AngleCell :=
  childHL cell23

private abbrev cell233 : AngleCell :=
  childHH cell23

private abbrev cell300 : AngleCell :=
  childLL cell30

private abbrev cell301 : AngleCell :=
  childLH cell30

private abbrev cell302 : AngleCell :=
  childHL cell30

private abbrev cell303 : AngleCell :=
  childHH cell30

private abbrev cell310 : AngleCell :=
  childLL cell31

private abbrev cell311 : AngleCell :=
  childLH cell31

private abbrev cell312 : AngleCell :=
  childHL cell31

private abbrev cell313 : AngleCell :=
  childHH cell31

private abbrev cell320 : AngleCell :=
  childLL cell32

private abbrev cell321 : AngleCell :=
  childLH cell32

private abbrev cell322 : AngleCell :=
  childHL cell32

private abbrev cell323 : AngleCell :=
  childHH cell32

private abbrev cell330 : AngleCell :=
  childLL cell33

private abbrev cell331 : AngleCell :=
  childLH cell33

private abbrev cell332 : AngleCell :=
  childHL cell33

private abbrev cell333 : AngleCell :=
  childHH cell33

end GerverSofa.PartE.CoverCertificatefcce63a7f6

namespace GerverSofa.PartE.CoverCertificate84a4f6988f

private abbrev cellRoot : AngleCell :=
  (childLL (childLL (childHH (childHL (childHL (childHH (childHH (childHL (childHH (childHH
    (e24PhiBelowRoot)))))))))))

private abbrev cell0 : AngleCell :=
  childLL cellRoot

private abbrev cell1 : AngleCell :=
  childLH cellRoot

private abbrev cell2 : AngleCell :=
  childHL cellRoot

private abbrev cell3 : AngleCell :=
  childHH cellRoot

private abbrev cell00 : AngleCell :=
  childLL cell0

private abbrev cell01 : AngleCell :=
  childLH cell0

private abbrev cell02 : AngleCell :=
  childHL cell0

private abbrev cell03 : AngleCell :=
  childHH cell0

private abbrev cell10 : AngleCell :=
  childLL cell1

private abbrev cell11 : AngleCell :=
  childLH cell1

private abbrev cell12 : AngleCell :=
  childHL cell1

private abbrev cell13 : AngleCell :=
  childHH cell1

private abbrev cell20 : AngleCell :=
  childLL cell2

private abbrev cell21 : AngleCell :=
  childLH cell2

private abbrev cell22 : AngleCell :=
  childHL cell2

private abbrev cell23 : AngleCell :=
  childHH cell2

private abbrev cell30 : AngleCell :=
  childLL cell3

private abbrev cell31 : AngleCell :=
  childLH cell3

private abbrev cell32 : AngleCell :=
  childHL cell3

private abbrev cell33 : AngleCell :=
  childHH cell3

private abbrev cell130 : AngleCell :=
  childLL cell13

private abbrev cell131 : AngleCell :=
  childLH cell13

private abbrev cell132 : AngleCell :=
  childHL cell13

private abbrev cell133 : AngleCell :=
  childHH cell13

private abbrev cell310 : AngleCell :=
  childLL cell31

private abbrev cell311 : AngleCell :=
  childLH cell31

private abbrev cell312 : AngleCell :=
  childHL cell31

private abbrev cell313 : AngleCell :=
  childHH cell31

private abbrev cell330 : AngleCell :=
  childLL cell33

private abbrev cell331 : AngleCell :=
  childLH cell33

private abbrev cell332 : AngleCell :=
  childHL cell33

private abbrev cell333 : AngleCell :=
  childHH cell33

end GerverSofa.PartE.CoverCertificate84a4f6988f

namespace GerverSofa.PartE.CoverCertificate03b35dd0cf

private abbrev cellRoot : AngleCell :=
  (childLH (childLL (childHH (childHL (childHL (childHH (childHH (childHL (childHH (childHH
    (e24PhiBelowRoot)))))))))))

private abbrev cell0 : AngleCell :=
  childLL cellRoot

private abbrev cell1 : AngleCell :=
  childLH cellRoot

private abbrev cell2 : AngleCell :=
  childHL cellRoot

private abbrev cell3 : AngleCell :=
  childHH cellRoot

private abbrev cell00 : AngleCell :=
  childLL cell0

private abbrev cell01 : AngleCell :=
  childLH cell0

private abbrev cell02 : AngleCell :=
  childHL cell0

private abbrev cell03 : AngleCell :=
  childHH cell0

private abbrev cell10 : AngleCell :=
  childLL cell1

private abbrev cell11 : AngleCell :=
  childLH cell1

private abbrev cell12 : AngleCell :=
  childHL cell1

private abbrev cell13 : AngleCell :=
  childHH cell1

private abbrev cell20 : AngleCell :=
  childLL cell2

private abbrev cell21 : AngleCell :=
  childLH cell2

private abbrev cell22 : AngleCell :=
  childHL cell2

private abbrev cell23 : AngleCell :=
  childHH cell2

private abbrev cell30 : AngleCell :=
  childLL cell3

private abbrev cell31 : AngleCell :=
  childLH cell3

private abbrev cell32 : AngleCell :=
  childHL cell3

private abbrev cell33 : AngleCell :=
  childHH cell3

private abbrev cell200 : AngleCell :=
  childLL cell20

private abbrev cell201 : AngleCell :=
  childLH cell20

private abbrev cell202 : AngleCell :=
  childHL cell20

private abbrev cell203 : AngleCell :=
  childHH cell20

private abbrev cell220 : AngleCell :=
  childLL cell22

private abbrev cell221 : AngleCell :=
  childLH cell22

private abbrev cell222 : AngleCell :=
  childHL cell22

private abbrev cell223 : AngleCell :=
  childHH cell22

private abbrev cell230 : AngleCell :=
  childLL cell23

private abbrev cell231 : AngleCell :=
  childLH cell23

private abbrev cell232 : AngleCell :=
  childHL cell23

private abbrev cell233 : AngleCell :=
  childHH cell23

end GerverSofa.PartE.CoverCertificate03b35dd0cf

namespace GerverSofa.PartE.CoverCertificate2781da35b5

private abbrev cellRoot : AngleCell :=
  (childHL (childLL (childHH (childHL (childHL (childHH (childHH (childHL (childHH (childHH
    (e24PhiBelowRoot)))))))))))

private abbrev cell0 : AngleCell :=
  childLL cellRoot

private abbrev cell1 : AngleCell :=
  childLH cellRoot

private abbrev cell2 : AngleCell :=
  childHL cellRoot

private abbrev cell3 : AngleCell :=
  childHH cellRoot

private abbrev cell00 : AngleCell :=
  childLL cell0

private abbrev cell01 : AngleCell :=
  childLH cell0

private abbrev cell02 : AngleCell :=
  childHL cell0

private abbrev cell03 : AngleCell :=
  childHH cell0

private abbrev cell10 : AngleCell :=
  childLL cell1

private abbrev cell11 : AngleCell :=
  childLH cell1

private abbrev cell12 : AngleCell :=
  childHL cell1

private abbrev cell13 : AngleCell :=
  childHH cell1

private abbrev cell20 : AngleCell :=
  childLL cell2

private abbrev cell21 : AngleCell :=
  childLH cell2

private abbrev cell22 : AngleCell :=
  childHL cell2

private abbrev cell23 : AngleCell :=
  childHH cell2

private abbrev cell30 : AngleCell :=
  childLL cell3

private abbrev cell31 : AngleCell :=
  childLH cell3

private abbrev cell32 : AngleCell :=
  childHL cell3

private abbrev cell33 : AngleCell :=
  childHH cell3

private abbrev cell110 : AngleCell :=
  childLL cell11

private abbrev cell111 : AngleCell :=
  childLH cell11

private abbrev cell112 : AngleCell :=
  childHL cell11

private abbrev cell113 : AngleCell :=
  childHH cell11

private abbrev cell130 : AngleCell :=
  childLL cell13

private abbrev cell131 : AngleCell :=
  childLH cell13

private abbrev cell132 : AngleCell :=
  childHL cell13

private abbrev cell133 : AngleCell :=
  childHH cell13

private abbrev cell300 : AngleCell :=
  childLL cell30

private abbrev cell301 : AngleCell :=
  childLH cell30

private abbrev cell302 : AngleCell :=
  childHL cell30

private abbrev cell303 : AngleCell :=
  childHH cell30

private abbrev cell310 : AngleCell :=
  childLL cell31

private abbrev cell311 : AngleCell :=
  childLH cell31

private abbrev cell312 : AngleCell :=
  childHL cell31

private abbrev cell313 : AngleCell :=
  childHH cell31

private abbrev cell320 : AngleCell :=
  childLL cell32

private abbrev cell321 : AngleCell :=
  childLH cell32

private abbrev cell322 : AngleCell :=
  childHL cell32

private abbrev cell323 : AngleCell :=
  childHH cell32

private abbrev cell330 : AngleCell :=
  childLL cell33

private abbrev cell331 : AngleCell :=
  childLH cell33

private abbrev cell332 : AngleCell :=
  childHL cell33

private abbrev cell333 : AngleCell :=
  childHH cell33

end GerverSofa.PartE.CoverCertificate2781da35b5

namespace GerverSofa.PartE.CoverCertificate7c9b16d986

private abbrev cellRoot : AngleCell :=
  (childHH (childLL (childHH (childHL (childHL (childHH (childHH (childHL (childHH (childHH
    (e24PhiBelowRoot)))))))))))

private abbrev cell0 : AngleCell :=
  childLL cellRoot

private abbrev cell1 : AngleCell :=
  childLH cellRoot

private abbrev cell2 : AngleCell :=
  childHL cellRoot

private abbrev cell3 : AngleCell :=
  childHH cellRoot

private abbrev cell00 : AngleCell :=
  childLL cell0

private abbrev cell01 : AngleCell :=
  childLH cell0

private abbrev cell02 : AngleCell :=
  childHL cell0

private abbrev cell03 : AngleCell :=
  childHH cell0

private abbrev cell10 : AngleCell :=
  childLL cell1

private abbrev cell11 : AngleCell :=
  childLH cell1

private abbrev cell12 : AngleCell :=
  childHL cell1

private abbrev cell13 : AngleCell :=
  childHH cell1

private abbrev cell20 : AngleCell :=
  childLL cell2

private abbrev cell21 : AngleCell :=
  childLH cell2

private abbrev cell22 : AngleCell :=
  childHL cell2

private abbrev cell23 : AngleCell :=
  childHH cell2

private abbrev cell30 : AngleCell :=
  childLL cell3

private abbrev cell31 : AngleCell :=
  childLH cell3

private abbrev cell32 : AngleCell :=
  childHL cell3

private abbrev cell33 : AngleCell :=
  childHH cell3

private abbrev cell000 : AngleCell :=
  childLL cell00

private abbrev cell001 : AngleCell :=
  childLH cell00

private abbrev cell002 : AngleCell :=
  childHL cell00

private abbrev cell003 : AngleCell :=
  childHH cell00

private abbrev cell010 : AngleCell :=
  childLL cell01

private abbrev cell011 : AngleCell :=
  childLH cell01

private abbrev cell012 : AngleCell :=
  childHL cell01

private abbrev cell013 : AngleCell :=
  childHH cell01

private abbrev cell020 : AngleCell :=
  childLL cell02

private abbrev cell021 : AngleCell :=
  childLH cell02

private abbrev cell022 : AngleCell :=
  childHL cell02

private abbrev cell023 : AngleCell :=
  childHH cell02

private abbrev cell030 : AngleCell :=
  childLL cell03

private abbrev cell031 : AngleCell :=
  childLH cell03

private abbrev cell032 : AngleCell :=
  childHL cell03

private abbrev cell033 : AngleCell :=
  childHH cell03

private abbrev cell100 : AngleCell :=
  childLL cell10

private abbrev cell101 : AngleCell :=
  childLH cell10

private abbrev cell102 : AngleCell :=
  childHL cell10

private abbrev cell103 : AngleCell :=
  childHH cell10

private abbrev cell120 : AngleCell :=
  childLL cell12

private abbrev cell121 : AngleCell :=
  childLH cell12

private abbrev cell122 : AngleCell :=
  childHL cell12

private abbrev cell123 : AngleCell :=
  childHH cell12

private abbrev cell200 : AngleCell :=
  childLL cell20

private abbrev cell201 : AngleCell :=
  childLH cell20

private abbrev cell202 : AngleCell :=
  childHL cell20

private abbrev cell203 : AngleCell :=
  childHH cell20

private abbrev cell210 : AngleCell :=
  childLL cell21

private abbrev cell211 : AngleCell :=
  childLH cell21

private abbrev cell212 : AngleCell :=
  childHL cell21

private abbrev cell213 : AngleCell :=
  childHH cell21

private abbrev cell220 : AngleCell :=
  childLL cell22

private abbrev cell221 : AngleCell :=
  childLH cell22

private abbrev cell222 : AngleCell :=
  childHL cell22

private abbrev cell223 : AngleCell :=
  childHH cell22

private abbrev cell230 : AngleCell :=
  childLL cell23

private abbrev cell231 : AngleCell :=
  childLH cell23

private abbrev cell232 : AngleCell :=
  childHL cell23

private abbrev cell233 : AngleCell :=
  childHH cell23

private abbrev cell300 : AngleCell :=
  childLL cell30

private abbrev cell301 : AngleCell :=
  childLH cell30

private abbrev cell302 : AngleCell :=
  childHL cell30

private abbrev cell303 : AngleCell :=
  childHH cell30

private abbrev cell310 : AngleCell :=
  childLL cell31

private abbrev cell311 : AngleCell :=
  childLH cell31

private abbrev cell312 : AngleCell :=
  childHL cell31

private abbrev cell313 : AngleCell :=
  childHH cell31

private abbrev cell320 : AngleCell :=
  childLL cell32

private abbrev cell321 : AngleCell :=
  childLH cell32

private abbrev cell322 : AngleCell :=
  childHL cell32

private abbrev cell323 : AngleCell :=
  childHH cell32

private abbrev cell330 : AngleCell :=
  childLL cell33

private abbrev cell331 : AngleCell :=
  childLH cell33

private abbrev cell332 : AngleCell :=
  childHL cell33

private abbrev cell333 : AngleCell :=
  childHH cell33

end GerverSofa.PartE.CoverCertificate7c9b16d986

namespace GerverSofa.PartE.CoverCertificate7a97434462

private abbrev cellRoot : AngleCell :=
  (childLH (childHH (childHL (childHL (childHH (childHH (childHL (childHH (childHH
    (e24PhiBelowRoot))))))))))

private abbrev cell0 : AngleCell :=
  childLL cellRoot

private abbrev cell1 : AngleCell :=
  childLH cellRoot

private abbrev cell2 : AngleCell :=
  childHL cellRoot

private abbrev cell3 : AngleCell :=
  childHH cellRoot

private abbrev cell00 : AngleCell :=
  childLL cell0

private abbrev cell01 : AngleCell :=
  childLH cell0

private abbrev cell02 : AngleCell :=
  childHL cell0

private abbrev cell03 : AngleCell :=
  childHH cell0

private abbrev cell10 : AngleCell :=
  childLL cell1

private abbrev cell11 : AngleCell :=
  childLH cell1

private abbrev cell12 : AngleCell :=
  childHL cell1

private abbrev cell13 : AngleCell :=
  childHH cell1

private abbrev cell20 : AngleCell :=
  childLL cell2

private abbrev cell21 : AngleCell :=
  childLH cell2

private abbrev cell22 : AngleCell :=
  childHL cell2

private abbrev cell23 : AngleCell :=
  childHH cell2

private abbrev cell30 : AngleCell :=
  childLL cell3

private abbrev cell31 : AngleCell :=
  childLH cell3

private abbrev cell32 : AngleCell :=
  childHL cell3

private abbrev cell33 : AngleCell :=
  childHH cell3

private abbrev cell000 : AngleCell :=
  childLL cell00

private abbrev cell001 : AngleCell :=
  childLH cell00

private abbrev cell002 : AngleCell :=
  childHL cell00

private abbrev cell003 : AngleCell :=
  childHH cell00

private abbrev cell010 : AngleCell :=
  childLL cell01

private abbrev cell011 : AngleCell :=
  childLH cell01

private abbrev cell012 : AngleCell :=
  childHL cell01

private abbrev cell013 : AngleCell :=
  childHH cell01

private abbrev cell020 : AngleCell :=
  childLL cell02

private abbrev cell021 : AngleCell :=
  childLH cell02

private abbrev cell022 : AngleCell :=
  childHL cell02

private abbrev cell023 : AngleCell :=
  childHH cell02

private abbrev cell030 : AngleCell :=
  childLL cell03

private abbrev cell031 : AngleCell :=
  childLH cell03

private abbrev cell032 : AngleCell :=
  childHL cell03

private abbrev cell033 : AngleCell :=
  childHH cell03

private abbrev cell120 : AngleCell :=
  childLL cell12

private abbrev cell121 : AngleCell :=
  childLH cell12

private abbrev cell122 : AngleCell :=
  childHL cell12

private abbrev cell123 : AngleCell :=
  childHH cell12

private abbrev cell200 : AngleCell :=
  childLL cell20

private abbrev cell201 : AngleCell :=
  childLH cell20

private abbrev cell202 : AngleCell :=
  childHL cell20

private abbrev cell203 : AngleCell :=
  childHH cell20

private abbrev cell210 : AngleCell :=
  childLL cell21

private abbrev cell211 : AngleCell :=
  childLH cell21

private abbrev cell212 : AngleCell :=
  childHL cell21

private abbrev cell213 : AngleCell :=
  childHH cell21

private abbrev cell220 : AngleCell :=
  childLL cell22

private abbrev cell221 : AngleCell :=
  childLH cell22

private abbrev cell222 : AngleCell :=
  childHL cell22

private abbrev cell223 : AngleCell :=
  childHH cell22

private abbrev cell230 : AngleCell :=
  childLL cell23

private abbrev cell231 : AngleCell :=
  childLH cell23

private abbrev cell232 : AngleCell :=
  childHL cell23

private abbrev cell233 : AngleCell :=
  childHH cell23

private abbrev cell300 : AngleCell :=
  childLL cell30

private abbrev cell301 : AngleCell :=
  childLH cell30

private abbrev cell302 : AngleCell :=
  childHL cell30

private abbrev cell303 : AngleCell :=
  childHH cell30

private abbrev cell320 : AngleCell :=
  childLL cell32

private abbrev cell321 : AngleCell :=
  childLH cell32

private abbrev cell322 : AngleCell :=
  childHL cell32

private abbrev cell323 : AngleCell :=
  childHH cell32

private abbrev cell330 : AngleCell :=
  childLL cell33

private abbrev cell331 : AngleCell :=
  childLH cell33

private abbrev cell332 : AngleCell :=
  childHL cell33

private abbrev cell333 : AngleCell :=
  childHH cell33

private abbrev cell2220 : AngleCell :=
  childLL cell222

private abbrev cell2221 : AngleCell :=
  childLH cell222

private abbrev cell2222 : AngleCell :=
  childHL cell222

private abbrev cell2223 : AngleCell :=
  childHH cell222

end GerverSofa.PartE.CoverCertificate7a97434462

namespace GerverSofa.PartE.CoverCertificate993722881e

private abbrev cellRoot : AngleCell :=
  (childLL (childHL (childHH (childHL (childHL (childHH (childHH (childHL (childHH (childHH
    (e24PhiBelowRoot)))))))))))

private abbrev cell0 : AngleCell :=
  childLL cellRoot

private abbrev cell1 : AngleCell :=
  childLH cellRoot

private abbrev cell2 : AngleCell :=
  childHL cellRoot

private abbrev cell3 : AngleCell :=
  childHH cellRoot

private abbrev cell00 : AngleCell :=
  childLL cell0

private abbrev cell01 : AngleCell :=
  childLH cell0

private abbrev cell02 : AngleCell :=
  childHL cell0

private abbrev cell03 : AngleCell :=
  childHH cell0

private abbrev cell10 : AngleCell :=
  childLL cell1

private abbrev cell11 : AngleCell :=
  childLH cell1

private abbrev cell12 : AngleCell :=
  childHL cell1

private abbrev cell13 : AngleCell :=
  childHH cell1

private abbrev cell20 : AngleCell :=
  childLL cell2

private abbrev cell21 : AngleCell :=
  childLH cell2

private abbrev cell22 : AngleCell :=
  childHL cell2

private abbrev cell23 : AngleCell :=
  childHH cell2

private abbrev cell30 : AngleCell :=
  childLL cell3

private abbrev cell31 : AngleCell :=
  childLH cell3

private abbrev cell32 : AngleCell :=
  childHL cell3

private abbrev cell33 : AngleCell :=
  childHH cell3

private abbrev cell100 : AngleCell :=
  childLL cell10

private abbrev cell101 : AngleCell :=
  childLH cell10

private abbrev cell102 : AngleCell :=
  childHL cell10

private abbrev cell103 : AngleCell :=
  childHH cell10

private abbrev cell110 : AngleCell :=
  childLL cell11

private abbrev cell111 : AngleCell :=
  childLH cell11

private abbrev cell112 : AngleCell :=
  childHL cell11

private abbrev cell113 : AngleCell :=
  childHH cell11

private abbrev cell120 : AngleCell :=
  childLL cell12

private abbrev cell121 : AngleCell :=
  childLH cell12

private abbrev cell122 : AngleCell :=
  childHL cell12

private abbrev cell123 : AngleCell :=
  childHH cell12

private abbrev cell130 : AngleCell :=
  childLL cell13

private abbrev cell131 : AngleCell :=
  childLH cell13

private abbrev cell132 : AngleCell :=
  childHL cell13

private abbrev cell133 : AngleCell :=
  childHH cell13

private abbrev cell300 : AngleCell :=
  childLL cell30

private abbrev cell301 : AngleCell :=
  childLH cell30

private abbrev cell302 : AngleCell :=
  childHL cell30

private abbrev cell303 : AngleCell :=
  childHH cell30

private abbrev cell310 : AngleCell :=
  childLL cell31

private abbrev cell311 : AngleCell :=
  childLH cell31

private abbrev cell312 : AngleCell :=
  childHL cell31

private abbrev cell313 : AngleCell :=
  childHH cell31

private abbrev cell320 : AngleCell :=
  childLL cell32

private abbrev cell321 : AngleCell :=
  childLH cell32

private abbrev cell322 : AngleCell :=
  childHL cell32

private abbrev cell323 : AngleCell :=
  childHH cell32

private abbrev cell330 : AngleCell :=
  childLL cell33

private abbrev cell331 : AngleCell :=
  childLH cell33

private abbrev cell332 : AngleCell :=
  childHL cell33

private abbrev cell333 : AngleCell :=
  childHH cell33

end GerverSofa.PartE.CoverCertificate993722881e

namespace GerverSofa.PartE.CoverCertificate8f03b44673

private abbrev cellRoot : AngleCell :=
  (childLL (childLH (childHL (childHH (childHL (childHL (childHH (childHH (childHL (childHH
    (childHH (e24PhiBelowRoot))))))))))))

private abbrev cell0 : AngleCell :=
  childLL cellRoot

private abbrev cell1 : AngleCell :=
  childLH cellRoot

private abbrev cell2 : AngleCell :=
  childHL cellRoot

private abbrev cell3 : AngleCell :=
  childHH cellRoot

private abbrev cell00 : AngleCell :=
  childLL cell0

private abbrev cell01 : AngleCell :=
  childLH cell0

private abbrev cell02 : AngleCell :=
  childHL cell0

private abbrev cell03 : AngleCell :=
  childHH cell0

private abbrev cell10 : AngleCell :=
  childLL cell1

private abbrev cell11 : AngleCell :=
  childLH cell1

private abbrev cell12 : AngleCell :=
  childHL cell1

private abbrev cell13 : AngleCell :=
  childHH cell1

private abbrev cell20 : AngleCell :=
  childLL cell2

private abbrev cell21 : AngleCell :=
  childLH cell2

private abbrev cell22 : AngleCell :=
  childHL cell2

private abbrev cell23 : AngleCell :=
  childHH cell2

private abbrev cell30 : AngleCell :=
  childLL cell3

private abbrev cell31 : AngleCell :=
  childLH cell3

private abbrev cell32 : AngleCell :=
  childHL cell3

private abbrev cell33 : AngleCell :=
  childHH cell3

end GerverSofa.PartE.CoverCertificate8f03b44673

namespace GerverSofa.PartE.CoverCertificatefffe180fcd

private abbrev cellRoot : AngleCell :=
  (childLH (childLH (childHL (childHH (childHL (childHL (childHH (childHH (childHL (childHH
    (childHH (e24PhiBelowRoot))))))))))))

private abbrev cell0 : AngleCell :=
  childLL cellRoot

private abbrev cell1 : AngleCell :=
  childLH cellRoot

private abbrev cell2 : AngleCell :=
  childHL cellRoot

private abbrev cell3 : AngleCell :=
  childHH cellRoot

private abbrev cell00 : AngleCell :=
  childLL cell0

private abbrev cell01 : AngleCell :=
  childLH cell0

private abbrev cell02 : AngleCell :=
  childHL cell0

private abbrev cell03 : AngleCell :=
  childHH cell0

private abbrev cell10 : AngleCell :=
  childLL cell1

private abbrev cell11 : AngleCell :=
  childLH cell1

private abbrev cell12 : AngleCell :=
  childHL cell1

private abbrev cell13 : AngleCell :=
  childHH cell1

private abbrev cell20 : AngleCell :=
  childLL cell2

private abbrev cell21 : AngleCell :=
  childLH cell2

private abbrev cell22 : AngleCell :=
  childHL cell2

private abbrev cell23 : AngleCell :=
  childHH cell2

private abbrev cell30 : AngleCell :=
  childLL cell3

private abbrev cell31 : AngleCell :=
  childLH cell3

private abbrev cell32 : AngleCell :=
  childHL cell3

private abbrev cell33 : AngleCell :=
  childHH cell3

end GerverSofa.PartE.CoverCertificatefffe180fcd

namespace GerverSofa.PartE.CoverCertificated2a9415b82

private abbrev cellRoot : AngleCell :=
  (childLH (childHL (childLH (childHL (childHH (childHL (childHL (childHH (childHH (childHL
    (childHH (childHH (e24PhiBelowRoot)))))))))))))

private abbrev cell0 : AngleCell :=
  childLL cellRoot

private abbrev cell1 : AngleCell :=
  childLH cellRoot

private abbrev cell2 : AngleCell :=
  childHL cellRoot

private abbrev cell3 : AngleCell :=
  childHH cellRoot

end GerverSofa.PartE.CoverCertificated2a9415b82

namespace GerverSofa.PartE.CoverCertificatef93658a45e

private abbrev cellRoot : AngleCell :=
  (childHL (childHL (childLH (childHL (childHH (childHL (childHL (childHH (childHH (childHL
    (childHH (childHH (e24PhiBelowRoot)))))))))))))

private abbrev cell0 : AngleCell :=
  childLL cellRoot

private abbrev cell1 : AngleCell :=
  childLH cellRoot

private abbrev cell2 : AngleCell :=
  childHL cellRoot

private abbrev cell3 : AngleCell :=
  childHH cellRoot

end GerverSofa.PartE.CoverCertificatef93658a45e

namespace GerverSofa.PartE.CoverCertificate3d3c2d6223

private abbrev cellRoot : AngleCell :=
  (childHH (childHL (childLH (childHL (childHH (childHL (childHL (childHH (childHH (childHL
    (childHH (childHH (e24PhiBelowRoot)))))))))))))

private abbrev cell0 : AngleCell :=
  childLL cellRoot

private abbrev cell1 : AngleCell :=
  childLH cellRoot

private abbrev cell2 : AngleCell :=
  childHL cellRoot

private abbrev cell3 : AngleCell :=
  childHH cellRoot

end GerverSofa.PartE.CoverCertificate3d3c2d6223

namespace GerverSofa.PartE.CoverCertificatea6d03c9687

private abbrev cellRoot : AngleCell :=
  (childHH (childLH (childHL (childHH (childHL (childHL (childHH (childHH (childHL (childHH
    (childHH (e24PhiBelowRoot))))))))))))

private abbrev cell0 : AngleCell :=
  childLL cellRoot

private abbrev cell1 : AngleCell :=
  childLH cellRoot

private abbrev cell2 : AngleCell :=
  childHL cellRoot

private abbrev cell3 : AngleCell :=
  childHH cellRoot

private abbrev cell00 : AngleCell :=
  childLL cell0

private abbrev cell01 : AngleCell :=
  childLH cell0

private abbrev cell02 : AngleCell :=
  childHL cell0

private abbrev cell03 : AngleCell :=
  childHH cell0

private abbrev cell10 : AngleCell :=
  childLL cell1

private abbrev cell11 : AngleCell :=
  childLH cell1

private abbrev cell12 : AngleCell :=
  childHL cell1

private abbrev cell13 : AngleCell :=
  childHH cell1

private abbrev cell20 : AngleCell :=
  childLL cell2

private abbrev cell21 : AngleCell :=
  childLH cell2

private abbrev cell22 : AngleCell :=
  childHL cell2

private abbrev cell23 : AngleCell :=
  childHH cell2

private abbrev cell30 : AngleCell :=
  childLL cell3

private abbrev cell31 : AngleCell :=
  childLH cell3

private abbrev cell32 : AngleCell :=
  childHL cell3

private abbrev cell33 : AngleCell :=
  childHH cell3

end GerverSofa.PartE.CoverCertificatea6d03c9687

namespace GerverSofa.PartE.CoverCertificatefce6b2559b

private abbrev cellRoot : AngleCell :=
  (childHL (childHL (childHH (childHL (childHL (childHH (childHH (childHL (childHH (childHH
    (e24PhiBelowRoot)))))))))))

private abbrev cell0 : AngleCell :=
  childLL cellRoot

private abbrev cell1 : AngleCell :=
  childLH cellRoot

private abbrev cell2 : AngleCell :=
  childHL cellRoot

private abbrev cell3 : AngleCell :=
  childHH cellRoot

private abbrev cell00 : AngleCell :=
  childLL cell0

private abbrev cell01 : AngleCell :=
  childLH cell0

private abbrev cell02 : AngleCell :=
  childHL cell0

private abbrev cell03 : AngleCell :=
  childHH cell0

private abbrev cell10 : AngleCell :=
  childLL cell1

private abbrev cell11 : AngleCell :=
  childLH cell1

private abbrev cell12 : AngleCell :=
  childHL cell1

private abbrev cell13 : AngleCell :=
  childHH cell1

private abbrev cell20 : AngleCell :=
  childLL cell2

private abbrev cell21 : AngleCell :=
  childLH cell2

private abbrev cell22 : AngleCell :=
  childHL cell2

private abbrev cell23 : AngleCell :=
  childHH cell2

private abbrev cell30 : AngleCell :=
  childLL cell3

private abbrev cell31 : AngleCell :=
  childLH cell3

private abbrev cell32 : AngleCell :=
  childHL cell3

private abbrev cell33 : AngleCell :=
  childHH cell3

private abbrev cell100 : AngleCell :=
  childLL cell10

private abbrev cell101 : AngleCell :=
  childLH cell10

private abbrev cell102 : AngleCell :=
  childHL cell10

private abbrev cell103 : AngleCell :=
  childHH cell10

private abbrev cell110 : AngleCell :=
  childLL cell11

private abbrev cell111 : AngleCell :=
  childLH cell11

private abbrev cell112 : AngleCell :=
  childHL cell11

private abbrev cell113 : AngleCell :=
  childHH cell11

private abbrev cell120 : AngleCell :=
  childLL cell12

private abbrev cell121 : AngleCell :=
  childLH cell12

private abbrev cell122 : AngleCell :=
  childHL cell12

private abbrev cell123 : AngleCell :=
  childHH cell12

private abbrev cell130 : AngleCell :=
  childLL cell13

private abbrev cell131 : AngleCell :=
  childLH cell13

private abbrev cell132 : AngleCell :=
  childHL cell13

private abbrev cell133 : AngleCell :=
  childHH cell13

private abbrev cell230 : AngleCell :=
  childLL cell23

private abbrev cell231 : AngleCell :=
  childLH cell23

private abbrev cell232 : AngleCell :=
  childHL cell23

private abbrev cell233 : AngleCell :=
  childHH cell23

private abbrev cell300 : AngleCell :=
  childLL cell30

private abbrev cell301 : AngleCell :=
  childLH cell30

private abbrev cell302 : AngleCell :=
  childHL cell30

private abbrev cell303 : AngleCell :=
  childHH cell30

private abbrev cell310 : AngleCell :=
  childLL cell31

private abbrev cell311 : AngleCell :=
  childLH cell31

private abbrev cell312 : AngleCell :=
  childHL cell31

private abbrev cell313 : AngleCell :=
  childHH cell31

private abbrev cell320 : AngleCell :=
  childLL cell32

private abbrev cell321 : AngleCell :=
  childLH cell32

private abbrev cell322 : AngleCell :=
  childHL cell32

private abbrev cell323 : AngleCell :=
  childHH cell32

private abbrev cell330 : AngleCell :=
  childLL cell33

private abbrev cell331 : AngleCell :=
  childLH cell33

private abbrev cell332 : AngleCell :=
  childHL cell33

private abbrev cell333 : AngleCell :=
  childHH cell33

end GerverSofa.PartE.CoverCertificatefce6b2559b

namespace GerverSofa.PartE.CoverCertificate0ac0b8c68f

private abbrev cellRoot : AngleCell :=
  (childLL (childHH (childHL (childHH (childHL (childHL (childHH (childHH (childHL (childHH
    (childHH (e24PhiBelowRoot))))))))))))

private abbrev cell0 : AngleCell :=
  childLL cellRoot

private abbrev cell1 : AngleCell :=
  childLH cellRoot

private abbrev cell2 : AngleCell :=
  childHL cellRoot

private abbrev cell3 : AngleCell :=
  childHH cellRoot

private abbrev cell00 : AngleCell :=
  childLL cell0

private abbrev cell01 : AngleCell :=
  childLH cell0

private abbrev cell02 : AngleCell :=
  childHL cell0

private abbrev cell03 : AngleCell :=
  childHH cell0

private abbrev cell10 : AngleCell :=
  childLL cell1

private abbrev cell11 : AngleCell :=
  childLH cell1

private abbrev cell12 : AngleCell :=
  childHL cell1

private abbrev cell13 : AngleCell :=
  childHH cell1

private abbrev cell20 : AngleCell :=
  childLL cell2

private abbrev cell21 : AngleCell :=
  childLH cell2

private abbrev cell22 : AngleCell :=
  childHL cell2

private abbrev cell23 : AngleCell :=
  childHH cell2

private abbrev cell30 : AngleCell :=
  childLL cell3

private abbrev cell31 : AngleCell :=
  childLH cell3

private abbrev cell32 : AngleCell :=
  childHL cell3

private abbrev cell33 : AngleCell :=
  childHH cell3

end GerverSofa.PartE.CoverCertificate0ac0b8c68f

namespace GerverSofa.PartE.CoverCertificate9ea4339e1a

private abbrev cellRoot : AngleCell :=
  (childLH (childHH (childHL (childHH (childHL (childHL (childHH (childHH (childHL (childHH
    (childHH (e24PhiBelowRoot))))))))))))

private abbrev cell0 : AngleCell :=
  childLL cellRoot

private abbrev cell1 : AngleCell :=
  childLH cellRoot

private abbrev cell2 : AngleCell :=
  childHL cellRoot

private abbrev cell3 : AngleCell :=
  childHH cellRoot

private abbrev cell00 : AngleCell :=
  childLL cell0

private abbrev cell01 : AngleCell :=
  childLH cell0

private abbrev cell02 : AngleCell :=
  childHL cell0

private abbrev cell03 : AngleCell :=
  childHH cell0

private abbrev cell10 : AngleCell :=
  childLL cell1

private abbrev cell11 : AngleCell :=
  childLH cell1

private abbrev cell12 : AngleCell :=
  childHL cell1

private abbrev cell13 : AngleCell :=
  childHH cell1

private abbrev cell20 : AngleCell :=
  childLL cell2

private abbrev cell21 : AngleCell :=
  childLH cell2

private abbrev cell22 : AngleCell :=
  childHL cell2

private abbrev cell23 : AngleCell :=
  childHH cell2

private abbrev cell30 : AngleCell :=
  childLL cell3

private abbrev cell31 : AngleCell :=
  childLH cell3

private abbrev cell32 : AngleCell :=
  childHL cell3

private abbrev cell33 : AngleCell :=
  childHH cell3

end GerverSofa.PartE.CoverCertificate9ea4339e1a

namespace GerverSofa.PartE.CoverCertificatec65ef0b520

private abbrev cellRoot : AngleCell :=
  (childHL (childHH (childHL (childHH (childHL (childHL (childHH (childHH (childHL (childHH
    (childHH (e24PhiBelowRoot))))))))))))

private abbrev cell0 : AngleCell :=
  childLL cellRoot

private abbrev cell1 : AngleCell :=
  childLH cellRoot

private abbrev cell2 : AngleCell :=
  childHL cellRoot

private abbrev cell3 : AngleCell :=
  childHH cellRoot

private abbrev cell00 : AngleCell :=
  childLL cell0

private abbrev cell01 : AngleCell :=
  childLH cell0

private abbrev cell02 : AngleCell :=
  childHL cell0

private abbrev cell03 : AngleCell :=
  childHH cell0

private abbrev cell10 : AngleCell :=
  childLL cell1

private abbrev cell11 : AngleCell :=
  childLH cell1

private abbrev cell12 : AngleCell :=
  childHL cell1

private abbrev cell13 : AngleCell :=
  childHH cell1

private abbrev cell20 : AngleCell :=
  childLL cell2

private abbrev cell21 : AngleCell :=
  childLH cell2

private abbrev cell22 : AngleCell :=
  childHL cell2

private abbrev cell23 : AngleCell :=
  childHH cell2

private abbrev cell30 : AngleCell :=
  childLL cell3

private abbrev cell31 : AngleCell :=
  childLH cell3

private abbrev cell32 : AngleCell :=
  childHL cell3

private abbrev cell33 : AngleCell :=
  childHH cell3

end GerverSofa.PartE.CoverCertificatec65ef0b520

namespace GerverSofa.PartE.CoverCertificate64e89cb34c

private abbrev cellRoot : AngleCell :=
  (childHH (childHH (childHL (childHH (childHL (childHL (childHH (childHH (childHL (childHH
    (childHH (e24PhiBelowRoot))))))))))))

private abbrev cell0 : AngleCell :=
  childLL cellRoot

private abbrev cell1 : AngleCell :=
  childLH cellRoot

private abbrev cell2 : AngleCell :=
  childHL cellRoot

private abbrev cell3 : AngleCell :=
  childHH cellRoot

private abbrev cell00 : AngleCell :=
  childLL cell0

private abbrev cell01 : AngleCell :=
  childLH cell0

private abbrev cell02 : AngleCell :=
  childHL cell0

private abbrev cell03 : AngleCell :=
  childHH cell0

private abbrev cell10 : AngleCell :=
  childLL cell1

private abbrev cell11 : AngleCell :=
  childLH cell1

private abbrev cell12 : AngleCell :=
  childHL cell1

private abbrev cell13 : AngleCell :=
  childHH cell1

private abbrev cell20 : AngleCell :=
  childLL cell2

private abbrev cell21 : AngleCell :=
  childLH cell2

private abbrev cell22 : AngleCell :=
  childHL cell2

private abbrev cell23 : AngleCell :=
  childHH cell2

private abbrev cell30 : AngleCell :=
  childLL cell3

private abbrev cell31 : AngleCell :=
  childLH cell3

private abbrev cell32 : AngleCell :=
  childHL cell3

private abbrev cell33 : AngleCell :=
  childHH cell3

end GerverSofa.PartE.CoverCertificate64e89cb34c

namespace GerverSofa.PartE.CoverCertificatef71635c89a

private abbrev cellRoot : AngleCell :=
  (childLL (childHH (childHH (childHL (childHL (childHH (childHH (childHL (childHH (childHH
    (e24PhiBelowRoot)))))))))))

private abbrev cell0 : AngleCell :=
  childLL cellRoot

private abbrev cell1 : AngleCell :=
  childLH cellRoot

private abbrev cell2 : AngleCell :=
  childHL cellRoot

private abbrev cell3 : AngleCell :=
  childHH cellRoot

private abbrev cell00 : AngleCell :=
  childLL cell0

private abbrev cell01 : AngleCell :=
  childLH cell0

private abbrev cell02 : AngleCell :=
  childHL cell0

private abbrev cell03 : AngleCell :=
  childHH cell0

private abbrev cell10 : AngleCell :=
  childLL cell1

private abbrev cell11 : AngleCell :=
  childLH cell1

private abbrev cell12 : AngleCell :=
  childHL cell1

private abbrev cell13 : AngleCell :=
  childHH cell1

private abbrev cell20 : AngleCell :=
  childLL cell2

private abbrev cell21 : AngleCell :=
  childLH cell2

private abbrev cell22 : AngleCell :=
  childHL cell2

private abbrev cell23 : AngleCell :=
  childHH cell2

private abbrev cell30 : AngleCell :=
  childLL cell3

private abbrev cell31 : AngleCell :=
  childLH cell3

private abbrev cell32 : AngleCell :=
  childHL cell3

private abbrev cell33 : AngleCell :=
  childHH cell3

private abbrev cell000 : AngleCell :=
  childLL cell00

private abbrev cell001 : AngleCell :=
  childLH cell00

private abbrev cell002 : AngleCell :=
  childHL cell00

private abbrev cell003 : AngleCell :=
  childHH cell00

private abbrev cell010 : AngleCell :=
  childLL cell01

private abbrev cell011 : AngleCell :=
  childLH cell01

private abbrev cell012 : AngleCell :=
  childHL cell01

private abbrev cell013 : AngleCell :=
  childHH cell01

private abbrev cell020 : AngleCell :=
  childLL cell02

private abbrev cell021 : AngleCell :=
  childLH cell02

private abbrev cell022 : AngleCell :=
  childHL cell02

private abbrev cell023 : AngleCell :=
  childHH cell02

private abbrev cell030 : AngleCell :=
  childLL cell03

private abbrev cell031 : AngleCell :=
  childLH cell03

private abbrev cell032 : AngleCell :=
  childHL cell03

private abbrev cell033 : AngleCell :=
  childHH cell03

private abbrev cell120 : AngleCell :=
  childLL cell12

private abbrev cell121 : AngleCell :=
  childLH cell12

private abbrev cell122 : AngleCell :=
  childHL cell12

private abbrev cell123 : AngleCell :=
  childHH cell12

private abbrev cell200 : AngleCell :=
  childLL cell20

private abbrev cell201 : AngleCell :=
  childLH cell20

private abbrev cell202 : AngleCell :=
  childHL cell20

private abbrev cell203 : AngleCell :=
  childHH cell20

private abbrev cell210 : AngleCell :=
  childLL cell21

private abbrev cell211 : AngleCell :=
  childLH cell21

private abbrev cell212 : AngleCell :=
  childHL cell21

private abbrev cell213 : AngleCell :=
  childHH cell21

private abbrev cell220 : AngleCell :=
  childLL cell22

private abbrev cell221 : AngleCell :=
  childLH cell22

private abbrev cell222 : AngleCell :=
  childHL cell22

private abbrev cell223 : AngleCell :=
  childHH cell22

private abbrev cell230 : AngleCell :=
  childLL cell23

private abbrev cell231 : AngleCell :=
  childLH cell23

private abbrev cell232 : AngleCell :=
  childHL cell23

private abbrev cell233 : AngleCell :=
  childHH cell23

private abbrev cell300 : AngleCell :=
  childLL cell30

private abbrev cell301 : AngleCell :=
  childLH cell30

private abbrev cell302 : AngleCell :=
  childHL cell30

private abbrev cell303 : AngleCell :=
  childHH cell30

private abbrev cell310 : AngleCell :=
  childLL cell31

private abbrev cell311 : AngleCell :=
  childLH cell31

private abbrev cell312 : AngleCell :=
  childHL cell31

private abbrev cell313 : AngleCell :=
  childHH cell31

private abbrev cell320 : AngleCell :=
  childLL cell32

private abbrev cell321 : AngleCell :=
  childLH cell32

private abbrev cell322 : AngleCell :=
  childHL cell32

private abbrev cell323 : AngleCell :=
  childHH cell32

private abbrev cell330 : AngleCell :=
  childLL cell33

private abbrev cell331 : AngleCell :=
  childLH cell33

private abbrev cell332 : AngleCell :=
  childHL cell33

private abbrev cell333 : AngleCell :=
  childHH cell33

end GerverSofa.PartE.CoverCertificatef71635c89a

namespace GerverSofa.PartE.CoverCertificate4d208d4148

private abbrev cellRoot : AngleCell :=
  (childLH (childHH (childHH (childHL (childHL (childHH (childHH (childHL (childHH (childHH
    (e24PhiBelowRoot)))))))))))

private abbrev cell0 : AngleCell :=
  childLL cellRoot

private abbrev cell1 : AngleCell :=
  childLH cellRoot

private abbrev cell2 : AngleCell :=
  childHL cellRoot

private abbrev cell3 : AngleCell :=
  childHH cellRoot

private abbrev cell00 : AngleCell :=
  childLL cell0

private abbrev cell01 : AngleCell :=
  childLH cell0

private abbrev cell02 : AngleCell :=
  childHL cell0

private abbrev cell03 : AngleCell :=
  childHH cell0

private abbrev cell10 : AngleCell :=
  childLL cell1

private abbrev cell11 : AngleCell :=
  childLH cell1

private abbrev cell12 : AngleCell :=
  childHL cell1

private abbrev cell13 : AngleCell :=
  childHH cell1

private abbrev cell20 : AngleCell :=
  childLL cell2

private abbrev cell21 : AngleCell :=
  childLH cell2

private abbrev cell22 : AngleCell :=
  childHL cell2

private abbrev cell23 : AngleCell :=
  childHH cell2

private abbrev cell30 : AngleCell :=
  childLL cell3

private abbrev cell31 : AngleCell :=
  childLH cell3

private abbrev cell32 : AngleCell :=
  childHL cell3

private abbrev cell33 : AngleCell :=
  childHH cell3

private abbrev cell220 : AngleCell :=
  childLL cell22

private abbrev cell221 : AngleCell :=
  childLH cell22

private abbrev cell222 : AngleCell :=
  childHL cell22

private abbrev cell223 : AngleCell :=
  childHH cell22

end GerverSofa.PartE.CoverCertificate4d208d4148

namespace GerverSofa.PartE.CoverCertificatebbc2bd14f5

private abbrev cellRoot : AngleCell :=
  (childLL (childHL (childHH (childHH (childHL (childHL (childHH (childHH (childHL (childHH
    (childHH (e24PhiBelowRoot))))))))))))

private abbrev cell0 : AngleCell :=
  childLL cellRoot

private abbrev cell1 : AngleCell :=
  childLH cellRoot

private abbrev cell2 : AngleCell :=
  childHL cellRoot

private abbrev cell3 : AngleCell :=
  childHH cellRoot

private abbrev cell00 : AngleCell :=
  childLL cell0

private abbrev cell01 : AngleCell :=
  childLH cell0

private abbrev cell02 : AngleCell :=
  childHL cell0

private abbrev cell03 : AngleCell :=
  childHH cell0

private abbrev cell10 : AngleCell :=
  childLL cell1

private abbrev cell11 : AngleCell :=
  childLH cell1

private abbrev cell12 : AngleCell :=
  childHL cell1

private abbrev cell13 : AngleCell :=
  childHH cell1

private abbrev cell20 : AngleCell :=
  childLL cell2

private abbrev cell21 : AngleCell :=
  childLH cell2

private abbrev cell22 : AngleCell :=
  childHL cell2

private abbrev cell23 : AngleCell :=
  childHH cell2

private abbrev cell30 : AngleCell :=
  childLL cell3

private abbrev cell31 : AngleCell :=
  childLH cell3

private abbrev cell32 : AngleCell :=
  childHL cell3

private abbrev cell33 : AngleCell :=
  childHH cell3

private abbrev cell130 : AngleCell :=
  childLL cell13

private abbrev cell131 : AngleCell :=
  childLH cell13

private abbrev cell132 : AngleCell :=
  childHL cell13

private abbrev cell133 : AngleCell :=
  childHH cell13

private abbrev cell310 : AngleCell :=
  childLL cell31

private abbrev cell311 : AngleCell :=
  childLH cell31

private abbrev cell312 : AngleCell :=
  childHL cell31

private abbrev cell313 : AngleCell :=
  childHH cell31

private abbrev cell330 : AngleCell :=
  childLL cell33

private abbrev cell331 : AngleCell :=
  childLH cell33

private abbrev cell332 : AngleCell :=
  childHL cell33

private abbrev cell333 : AngleCell :=
  childHH cell33

end GerverSofa.PartE.CoverCertificatebbc2bd14f5

namespace GerverSofa.PartE.CoverCertificate0f826c338a

private abbrev cellRoot : AngleCell :=
  (childLH (childHL (childHH (childHH (childHL (childHL (childHH (childHH (childHL (childHH
    (childHH (e24PhiBelowRoot))))))))))))

private abbrev cell0 : AngleCell :=
  childLL cellRoot

private abbrev cell1 : AngleCell :=
  childLH cellRoot

private abbrev cell2 : AngleCell :=
  childHL cellRoot

private abbrev cell3 : AngleCell :=
  childHH cellRoot

private abbrev cell00 : AngleCell :=
  childLL cell0

private abbrev cell01 : AngleCell :=
  childLH cell0

private abbrev cell02 : AngleCell :=
  childHL cell0

private abbrev cell03 : AngleCell :=
  childHH cell0

private abbrev cell10 : AngleCell :=
  childLL cell1

private abbrev cell11 : AngleCell :=
  childLH cell1

private abbrev cell12 : AngleCell :=
  childHL cell1

private abbrev cell13 : AngleCell :=
  childHH cell1

private abbrev cell20 : AngleCell :=
  childLL cell2

private abbrev cell21 : AngleCell :=
  childLH cell2

private abbrev cell22 : AngleCell :=
  childHL cell2

private abbrev cell23 : AngleCell :=
  childHH cell2

private abbrev cell30 : AngleCell :=
  childLL cell3

private abbrev cell31 : AngleCell :=
  childLH cell3

private abbrev cell32 : AngleCell :=
  childHL cell3

private abbrev cell33 : AngleCell :=
  childHH cell3

private abbrev cell200 : AngleCell :=
  childLL cell20

private abbrev cell201 : AngleCell :=
  childLH cell20

private abbrev cell202 : AngleCell :=
  childHL cell20

private abbrev cell203 : AngleCell :=
  childHH cell20

private abbrev cell220 : AngleCell :=
  childLL cell22

private abbrev cell221 : AngleCell :=
  childLH cell22

private abbrev cell222 : AngleCell :=
  childHL cell22

private abbrev cell223 : AngleCell :=
  childHH cell22

private abbrev cell230 : AngleCell :=
  childLL cell23

private abbrev cell231 : AngleCell :=
  childLH cell23

private abbrev cell232 : AngleCell :=
  childHL cell23

private abbrev cell233 : AngleCell :=
  childHH cell23

end GerverSofa.PartE.CoverCertificate0f826c338a

namespace GerverSofa.PartE.CoverCertificate8518e81351

private abbrev cellRoot : AngleCell :=
  (childHL (childHL (childHH (childHH (childHL (childHL (childHH (childHH (childHL (childHH
    (childHH (e24PhiBelowRoot))))))))))))

private abbrev cell0 : AngleCell :=
  childLL cellRoot

private abbrev cell1 : AngleCell :=
  childLH cellRoot

private abbrev cell2 : AngleCell :=
  childHL cellRoot

private abbrev cell3 : AngleCell :=
  childHH cellRoot

private abbrev cell00 : AngleCell :=
  childLL cell0

private abbrev cell01 : AngleCell :=
  childLH cell0

private abbrev cell02 : AngleCell :=
  childHL cell0

private abbrev cell03 : AngleCell :=
  childHH cell0

private abbrev cell10 : AngleCell :=
  childLL cell1

private abbrev cell11 : AngleCell :=
  childLH cell1

private abbrev cell12 : AngleCell :=
  childHL cell1

private abbrev cell13 : AngleCell :=
  childHH cell1

private abbrev cell20 : AngleCell :=
  childLL cell2

private abbrev cell21 : AngleCell :=
  childLH cell2

private abbrev cell22 : AngleCell :=
  childHL cell2

private abbrev cell23 : AngleCell :=
  childHH cell2

private abbrev cell30 : AngleCell :=
  childLL cell3

private abbrev cell31 : AngleCell :=
  childLH cell3

private abbrev cell32 : AngleCell :=
  childHL cell3

private abbrev cell33 : AngleCell :=
  childHH cell3

private abbrev cell110 : AngleCell :=
  childLL cell11

private abbrev cell111 : AngleCell :=
  childLH cell11

private abbrev cell112 : AngleCell :=
  childHL cell11

private abbrev cell113 : AngleCell :=
  childHH cell11

private abbrev cell130 : AngleCell :=
  childLL cell13

private abbrev cell131 : AngleCell :=
  childLH cell13

private abbrev cell132 : AngleCell :=
  childHL cell13

private abbrev cell133 : AngleCell :=
  childHH cell13

private abbrev cell310 : AngleCell :=
  childLL cell31

private abbrev cell311 : AngleCell :=
  childLH cell31

private abbrev cell312 : AngleCell :=
  childHL cell31

private abbrev cell313 : AngleCell :=
  childHH cell31

private abbrev cell330 : AngleCell :=
  childLL cell33

private abbrev cell331 : AngleCell :=
  childLH cell33

private abbrev cell332 : AngleCell :=
  childHL cell33

private abbrev cell333 : AngleCell :=
  childHH cell33

end GerverSofa.PartE.CoverCertificate8518e81351

namespace GerverSofa.PartE.CoverCertificate4ecdb55cf7

private abbrev cellRoot : AngleCell :=
  (childHH (childHL (childHH (childHH (childHL (childHL (childHH (childHH (childHL (childHH
    (childHH (e24PhiBelowRoot))))))))))))

private abbrev cell0 : AngleCell :=
  childLL cellRoot

private abbrev cell1 : AngleCell :=
  childLH cellRoot

private abbrev cell2 : AngleCell :=
  childHL cellRoot

private abbrev cell3 : AngleCell :=
  childHH cellRoot

private abbrev cell00 : AngleCell :=
  childLL cell0

private abbrev cell01 : AngleCell :=
  childLH cell0

private abbrev cell02 : AngleCell :=
  childHL cell0

private abbrev cell03 : AngleCell :=
  childHH cell0

private abbrev cell10 : AngleCell :=
  childLL cell1

private abbrev cell11 : AngleCell :=
  childLH cell1

private abbrev cell12 : AngleCell :=
  childHL cell1

private abbrev cell13 : AngleCell :=
  childHH cell1

private abbrev cell20 : AngleCell :=
  childLL cell2

private abbrev cell21 : AngleCell :=
  childLH cell2

private abbrev cell22 : AngleCell :=
  childHL cell2

private abbrev cell23 : AngleCell :=
  childHH cell2

private abbrev cell30 : AngleCell :=
  childLL cell3

private abbrev cell31 : AngleCell :=
  childLH cell3

private abbrev cell32 : AngleCell :=
  childHL cell3

private abbrev cell33 : AngleCell :=
  childHH cell3

private abbrev cell000 : AngleCell :=
  childLL cell00

private abbrev cell001 : AngleCell :=
  childLH cell00

private abbrev cell002 : AngleCell :=
  childHL cell00

private abbrev cell003 : AngleCell :=
  childHH cell00

private abbrev cell010 : AngleCell :=
  childLL cell01

private abbrev cell011 : AngleCell :=
  childLH cell01

private abbrev cell012 : AngleCell :=
  childHL cell01

private abbrev cell013 : AngleCell :=
  childHH cell01

private abbrev cell020 : AngleCell :=
  childLL cell02

private abbrev cell021 : AngleCell :=
  childLH cell02

private abbrev cell022 : AngleCell :=
  childHL cell02

private abbrev cell023 : AngleCell :=
  childHH cell02

private abbrev cell030 : AngleCell :=
  childLL cell03

private abbrev cell031 : AngleCell :=
  childLH cell03

private abbrev cell032 : AngleCell :=
  childHL cell03

private abbrev cell033 : AngleCell :=
  childHH cell03

private abbrev cell100 : AngleCell :=
  childLL cell10

private abbrev cell101 : AngleCell :=
  childLH cell10

private abbrev cell102 : AngleCell :=
  childHL cell10

private abbrev cell103 : AngleCell :=
  childHH cell10

private abbrev cell120 : AngleCell :=
  childLL cell12

private abbrev cell121 : AngleCell :=
  childLH cell12

private abbrev cell122 : AngleCell :=
  childHL cell12

private abbrev cell123 : AngleCell :=
  childHH cell12

private abbrev cell130 : AngleCell :=
  childLL cell13

private abbrev cell131 : AngleCell :=
  childLH cell13

private abbrev cell132 : AngleCell :=
  childHL cell13

private abbrev cell133 : AngleCell :=
  childHH cell13

private abbrev cell200 : AngleCell :=
  childLL cell20

private abbrev cell201 : AngleCell :=
  childLH cell20

private abbrev cell202 : AngleCell :=
  childHL cell20

private abbrev cell203 : AngleCell :=
  childHH cell20

private abbrev cell210 : AngleCell :=
  childLL cell21

private abbrev cell211 : AngleCell :=
  childLH cell21

private abbrev cell212 : AngleCell :=
  childHL cell21

private abbrev cell213 : AngleCell :=
  childHH cell21

private abbrev cell220 : AngleCell :=
  childLL cell22

private abbrev cell221 : AngleCell :=
  childLH cell22

private abbrev cell222 : AngleCell :=
  childHL cell22

private abbrev cell223 : AngleCell :=
  childHH cell22

private abbrev cell230 : AngleCell :=
  childLL cell23

private abbrev cell231 : AngleCell :=
  childLH cell23

private abbrev cell232 : AngleCell :=
  childHL cell23

private abbrev cell233 : AngleCell :=
  childHH cell23

private abbrev cell300 : AngleCell :=
  childLL cell30

private abbrev cell301 : AngleCell :=
  childLH cell30

private abbrev cell302 : AngleCell :=
  childHL cell30

private abbrev cell303 : AngleCell :=
  childHH cell30

private abbrev cell310 : AngleCell :=
  childLL cell31

private abbrev cell311 : AngleCell :=
  childLH cell31

private abbrev cell312 : AngleCell :=
  childHL cell31

private abbrev cell313 : AngleCell :=
  childHH cell31

private abbrev cell320 : AngleCell :=
  childLL cell32

private abbrev cell321 : AngleCell :=
  childLH cell32

private abbrev cell322 : AngleCell :=
  childHL cell32

private abbrev cell323 : AngleCell :=
  childHH cell32

private abbrev cell330 : AngleCell :=
  childLL cell33

private abbrev cell331 : AngleCell :=
  childLH cell33

private abbrev cell332 : AngleCell :=
  childHL cell33

private abbrev cell333 : AngleCell :=
  childHH cell33

end GerverSofa.PartE.CoverCertificate4ecdb55cf7

namespace GerverSofa.PartE.CertificateCells6309ffd285

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233221` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233221 : AngleCell :=
  childLH (childHL (childHL (childHH phiBelowCell3323)))

end GerverSofa.PartE.CertificateCells6309ffd285

namespace GerverSofa.PartE.CertificateCells48d3b8afd4

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233221` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233221 : AngleCell :=
  childLH (childHL (childHL (childHH phiBelowCell3323)))

end GerverSofa.PartE.CertificateCells48d3b8afd4

namespace GerverSofa.PartE.CertificateCellsf95c4e9f9f

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233222` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233222 : AngleCell :=
  childHL (childHL (childHL (childHH phiBelowCell3323)))

end GerverSofa.PartE.CertificateCellsf95c4e9f9f

namespace GerverSofa.PartE.CertificateCells38449ac605

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233222` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233222 : AngleCell :=
  childHL (childHL (childHL (childHH phiBelowCell3323)))

end GerverSofa.PartE.CertificateCells38449ac605

namespace GerverSofa.PartE.CertificateCells43ee04fc11

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233222` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233222 : AngleCell :=
  childHL (childHL (childHL (childHH phiBelowCell3323)))

end GerverSofa.PartE.CertificateCells43ee04fc11

namespace GerverSofa.PartE.CertificateCells303915a97c

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233222` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233222 : AngleCell :=
  childHL (childHL (childHL (childHH phiBelowCell3323)))

end GerverSofa.PartE.CertificateCells303915a97c

namespace GerverSofa.PartE.CertificateCells88a95e6b6b

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233222` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233222 : AngleCell :=
  childHL (childHL (childHL (childHH phiBelowCell3323)))

end GerverSofa.PartE.CertificateCells88a95e6b6b

namespace GerverSofa.PartE.CertificateCells4611c2250a

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233222` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233222 : AngleCell :=
  childHL (childHL (childHL (childHH phiBelowCell3323)))

end GerverSofa.PartE.CertificateCells4611c2250a

namespace GerverSofa.PartE.CertificateCellscbfda2707a

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233222` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233222 : AngleCell :=
  childHL (childHL (childHL (childHH phiBelowCell3323)))

end GerverSofa.PartE.CertificateCellscbfda2707a

namespace GerverSofa.PartE.CertificateCells003531f536

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233223` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233223 : AngleCell :=
  childHH (childHL (childHL (childHH phiBelowCell3323)))

end GerverSofa.PartE.CertificateCells003531f536

namespace GerverSofa.PartE.CertificateCells1f3e328824

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233223` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233223 : AngleCell :=
  childHH (childHL (childHL (childHH phiBelowCell3323)))

end GerverSofa.PartE.CertificateCells1f3e328824

namespace GerverSofa.PartE.CertificateCells47ff5dcac0

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233223` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233223 : AngleCell :=
  childHH (childHL (childHL (childHH phiBelowCell3323)))

end GerverSofa.PartE.CertificateCells47ff5dcac0

namespace GerverSofa.PartE.CertificateCells65a3665007

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233223` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233223 : AngleCell :=
  childHH (childHL (childHL (childHH phiBelowCell3323)))

end GerverSofa.PartE.CertificateCells65a3665007

namespace GerverSofa.PartE.CertificateCells45a72ee869

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233223` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233223 : AngleCell :=
  childHH (childHL (childHL (childHH phiBelowCell3323)))

end GerverSofa.PartE.CertificateCells45a72ee869

namespace GerverSofa.PartE.CertificateCells3d2f3b2d12

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233223` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233223 : AngleCell :=
  childHH (childHL (childHL (childHH phiBelowCell3323)))

end GerverSofa.PartE.CertificateCells3d2f3b2d12

namespace GerverSofa.PartE.CertificateCellsce18f6e886

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233223` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233223 : AngleCell :=
  childHH (childHL (childHL (childHH phiBelowCell3323)))

end GerverSofa.PartE.CertificateCellsce18f6e886

namespace GerverSofa.PartE.CertificateCellsb5cebfd5b6

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233223` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233223 : AngleCell :=
  childHH (childHL (childHL (childHH phiBelowCell3323)))

end GerverSofa.PartE.CertificateCellsb5cebfd5b6

namespace GerverSofa.PartE.CertificateCells2aad13d936

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233223` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233223 : AngleCell :=
  childHH (childHL (childHL (childHH phiBelowCell3323)))

/-- Subcell `332332232120` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell332332232120 : AngleCell :=
  childLL (childHL (childLH (childHL phiBelowCell33233223)))

end GerverSofa.PartE.CertificateCells2aad13d936

namespace GerverSofa.PartE.CertificateCells6a90bc785d

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233223` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233223 : AngleCell :=
  childHH (childHL (childHL (childHH phiBelowCell3323)))

/-- Subcell `332332232120` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell332332232120 : AngleCell :=
  childLL (childHL (childLH (childHL phiBelowCell33233223)))

end GerverSofa.PartE.CertificateCells6a90bc785d

namespace GerverSofa.PartE.CertificateCellsdb781a1ec8

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233223` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233223 : AngleCell :=
  childHH (childHL (childHL (childHH phiBelowCell3323)))

/-- Subcell `332332232120` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell332332232120 : AngleCell :=
  childLL (childHL (childLH (childHL phiBelowCell33233223)))

end GerverSofa.PartE.CertificateCellsdb781a1ec8

namespace GerverSofa.PartE.CertificateCells1cfc9442b0

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233223` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233223 : AngleCell :=
  childHH (childHL (childHL (childHH phiBelowCell3323)))

/-- Subcell `332332232120` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell332332232120 : AngleCell :=
  childLL (childHL (childLH (childHL phiBelowCell33233223)))

end GerverSofa.PartE.CertificateCells1cfc9442b0

namespace GerverSofa.PartE.CertificateCells2dfa44feb0

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233223` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233223 : AngleCell :=
  childHH (childHL (childHL (childHH phiBelowCell3323)))

/-- Subcell `332332232121` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell332332232121 : AngleCell :=
  childLH (childHL (childLH (childHL phiBelowCell33233223)))

end GerverSofa.PartE.CertificateCells2dfa44feb0

namespace GerverSofa.PartE.CertificateCells0c5519e954

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233223` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233223 : AngleCell :=
  childHH (childHL (childHL (childHH phiBelowCell3323)))

/-- Subcell `332332232122` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell332332232122 : AngleCell :=
  childHL (childHL (childLH (childHL phiBelowCell33233223)))

end GerverSofa.PartE.CertificateCells0c5519e954

namespace GerverSofa.PartE.CertificateCells06dff71a35

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233223` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233223 : AngleCell :=
  childHH (childHL (childHL (childHH phiBelowCell3323)))

/-- Subcell `332332232123` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell332332232123 : AngleCell :=
  childHH (childHL (childLH (childHL phiBelowCell33233223)))

end GerverSofa.PartE.CertificateCells06dff71a35

namespace GerverSofa.PartE.CertificateCells529c7df50a

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233223` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233223 : AngleCell :=
  childHH (childHL (childHL (childHH phiBelowCell3323)))

end GerverSofa.PartE.CertificateCells529c7df50a

namespace GerverSofa.PartE.CertificateCells25a838feeb

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233223` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233223 : AngleCell :=
  childHH (childHL (childHL (childHH phiBelowCell3323)))

end GerverSofa.PartE.CertificateCells25a838feeb

namespace GerverSofa.PartE.CertificateCellsbc23e0e6af

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233223` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233223 : AngleCell :=
  childHH (childHL (childHL (childHH phiBelowCell3323)))

end GerverSofa.PartE.CertificateCellsbc23e0e6af

namespace GerverSofa.PartE.CertificateCells13f9420722

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233223` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233223 : AngleCell :=
  childHH (childHL (childHL (childHH phiBelowCell3323)))

end GerverSofa.PartE.CertificateCells13f9420722

namespace GerverSofa.PartE.CertificateCells8f726fb04b

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233223` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233223 : AngleCell :=
  childHH (childHL (childHL (childHH phiBelowCell3323)))

end GerverSofa.PartE.CertificateCells8f726fb04b

namespace GerverSofa.PartE.CertificateCells7e3f428846

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233223` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233223 : AngleCell :=
  childHH (childHL (childHL (childHH phiBelowCell3323)))

end GerverSofa.PartE.CertificateCells7e3f428846

namespace GerverSofa.PartE.CertificateCells4caf1a7a91

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233223` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233223 : AngleCell :=
  childHH (childHL (childHL (childHH phiBelowCell3323)))

end GerverSofa.PartE.CertificateCells4caf1a7a91

namespace GerverSofa.PartE.CertificateCells2907beb942

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233223` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233223 : AngleCell :=
  childHH (childHL (childHL (childHH phiBelowCell3323)))

end GerverSofa.PartE.CertificateCells2907beb942

namespace GerverSofa.PartE.CertificateCellsb81ac6c2c5

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233223` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233223 : AngleCell :=
  childHH (childHL (childHL (childHH phiBelowCell3323)))

end GerverSofa.PartE.CertificateCellsb81ac6c2c5

namespace GerverSofa.PartE.CertificateCells6afa02519f

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233223` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233223 : AngleCell :=
  childHH (childHL (childHL (childHH phiBelowCell3323)))

end GerverSofa.PartE.CertificateCells6afa02519f

namespace GerverSofa.PartE.CertificateCells27566e6112

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233223` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233223 : AngleCell :=
  childHH (childHL (childHL (childHH phiBelowCell3323)))

end GerverSofa.PartE.CertificateCells27566e6112

namespace GerverSofa.PartE.CertificateCellsc20116b798

/-- Subcell `3323` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell3323 : AngleCell :=
  childHH (childHL (childHH (childHH e24PhiBelowRoot)))

/-- Subcell `33233223` of the phi-below root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev phiBelowCell33233223 : AngleCell :=
  childHH (childHL (childHL (childHH phiBelowCell3323)))

end GerverSofa.PartE.CertificateCellsc20116b798

section

/-
Copyright (c) 2026 Dawid Trela. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dawid Trela
-/
/-!
# Gerver sofa dependency batch

* `KernelOnly.PartE.PhiBelow.Leaf00388`.
* `KernelOnly.PartE.PhiBelow.Leaf00389`.
* `KernelOnly.PartE.PhiBelow.Leaf00392`.
* `KernelOnly.PartE.PhiBelow.Leaf00394`.
* `KernelOnly.PartE.PhiBelow.Leaf00395`.
* `KernelOnly.PartE.PhiBelow.Leaf00396`.
* `KernelOnly.PartE.PhiBelow.Leaf00397`.
* `KernelOnly.PartE.PhiBelow.Leaf00399`.
* `KernelOnly.PartE.PhiBelow.Leaf00400`.
* `KernelOnly.PartE.PhiBelow.Leaf00404`.
* `KernelOnly.PartE.PhiBelow.Leaf00405`.
* `KernelOnly.PartE.PhiBelow.Leaf00406`.
* `KernelOnly.PartE.PhiBelow.Leaf00407`.
* `KernelOnly.PartE.PhiBelow.Leaf00409`.
* `KernelOnly.PartE.PhiBelow.Leaf00411`.
* `KernelOnly.PartE.PhiBelow.Leaf00413`.
* `KernelOnly.PartE.PhiBelow.Leaf00414`.
* `KernelOnly.PartE.PhiBelow.Leaf00417`.
* `KernelOnly.PartE.PhiBelow.Leaf00418`.
* `KernelOnly.PartE.PhiBelow.Leaf00419`.
* `KernelOnly.PartE.PhiBelow.Leaf00420`.
* `KernelOnly.PartE.PhiBelow.Leaf00422`.
* `KernelOnly.PartE.PhiBelow.Leaf00423`.
* `KernelOnly.PartE.PhiBelow.Leaf00424`.
* `KernelOnly.PartE.PhiBelow.Leaf00426`.
* `KernelOnly.PartE.PhiBelow.Leaf00428`.
* `KernelOnly.PartE.PhiBelow.Leaf00430`.
* `KernelOnly.PartE.PhiBelow.Leaf00431`.
* `KernelOnly.PartE.PhiBelow.Leaf00432`.
* `KernelOnly.PartE.PhiBelow.Leaf00433`.
* `KernelOnly.PartE.PhiBelow.Leaf00437`.
* `KernelOnly.PartE.PhiBelow.Leaf00438`.
* `KernelOnly.PartE.PhiBelow.Leaf00440`.
* `KernelOnly.PartE.PhiBelow.Leaf00441`.
* `KernelOnly.PartE.PhiBelow.Leaf00442`.
* `KernelOnly.PartE.PhiBelow.Leaf00443`.
-/

@[expose] public section

noncomputable section

@[expose] public section

noncomputable section

namespace GerverSofa
namespace PartE

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below Leaf33233_c2_c2_c1_c2_5_00388
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCells6309ffd285
namespace CoverCertificate1d94560d47

private theorem checked000 : adaptiveCoverCheck 2 cell000 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell000 (by gerver_kernel_decide)

private theorem checked001 : adaptiveCoverCheck 2 cell001 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell001 (by gerver_kernel_decide)

private theorem checked002 : adaptiveCoverCheck 2 cell002 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell002 (by gerver_kernel_decide)

private theorem checked003 : adaptiveCoverCheck 2 cell003 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell003 (by gerver_kernel_decide)

private theorem checked010 : adaptiveCoverCheck 2 cell010 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell010 (by gerver_kernel_decide)

private theorem checked011 : adaptiveCoverCheck 2 cell011 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell011 (by gerver_kernel_decide)

private theorem checked012 : adaptiveCoverCheck 2 cell012 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell012 (by gerver_kernel_decide)

private theorem checked013 : adaptiveCoverCheck 2 cell013 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell013 (by gerver_kernel_decide)

private theorem checked020 : adaptiveCoverCheck 2 cell020 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell020 (by gerver_kernel_decide)

private theorem checked021 : adaptiveCoverCheck 2 cell021 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell021 (by gerver_kernel_decide)

private theorem checked022 : adaptiveCoverCheck 2 cell022 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell022 (by gerver_kernel_decide)

private theorem checked023 : adaptiveCoverCheck 2 cell023 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell023 (by gerver_kernel_decide)

private theorem checked030 : adaptiveCoverCheck 2 cell030 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell030 (by gerver_kernel_decide)

private theorem checked031 : adaptiveCoverCheck 2 cell031 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell031 (by gerver_kernel_decide)

private theorem checked032 : adaptiveCoverCheck 2 cell032 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell032 (by gerver_kernel_decide)

private theorem checked033 : adaptiveCoverCheck 2 cell033 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell033 (by gerver_kernel_decide)

private theorem checked120 : adaptiveCoverCheck 2 cell120 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell120 (by gerver_kernel_decide)

private theorem checked121 : adaptiveCoverCheck 2 cell121 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell121 (by gerver_kernel_decide)

private theorem checked122 : adaptiveCoverCheck 2 cell122 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell122 (by gerver_kernel_decide)

private theorem checked123 : adaptiveCoverCheck 2 cell123 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell123 (by gerver_kernel_decide)

private theorem checked200 : adaptiveCoverCheck 2 cell200 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell200 (by gerver_kernel_decide)

private theorem checked201 : adaptiveCoverCheck 2 cell201 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell201 (by gerver_kernel_decide)

private theorem checked202 : adaptiveCoverCheck 2 cell202 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell202 (by gerver_kernel_decide)

private theorem checked203 : adaptiveCoverCheck 2 cell203 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell203 (by gerver_kernel_decide)

private theorem checked210 : adaptiveCoverCheck 2 cell210 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell210 (by gerver_kernel_decide)

private theorem checked211 : adaptiveCoverCheck 2 cell211 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell211 (by gerver_kernel_decide)

private theorem checked212 : adaptiveCoverCheck 2 cell212 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell212 (by gerver_kernel_decide)

private theorem checked213 : adaptiveCoverCheck 2 cell213 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell213 (by gerver_kernel_decide)

private theorem checked220 : adaptiveCoverCheck 2 cell220 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell220 (by gerver_kernel_decide)

private theorem checked221 : adaptiveCoverCheck 2 cell221 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell221 (by gerver_kernel_decide)

private theorem checked222 : adaptiveCoverCheck 2 cell222 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell222 (by gerver_kernel_decide)

private theorem checked223 : adaptiveCoverCheck 2 cell223 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell223 (by gerver_kernel_decide)

private theorem checked230 : adaptiveCoverCheck 2 cell230 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell230 (by gerver_kernel_decide)

private theorem checked231 : adaptiveCoverCheck 2 cell231 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell231 (by gerver_kernel_decide)

private theorem checked232 : adaptiveCoverCheck 2 cell232 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell232 (by gerver_kernel_decide)

private theorem checked233 : adaptiveCoverCheck 2 cell233 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell233 (by gerver_kernel_decide)

private theorem checked300 : adaptiveCoverCheck 2 cell300 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell300 (by gerver_kernel_decide)

private theorem checked301 : adaptiveCoverCheck 2 cell301 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell301 (by gerver_kernel_decide)

private theorem checked302 : adaptiveCoverCheck 2 cell302 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell302 (by gerver_kernel_decide)

private theorem checked303 : adaptiveCoverCheck 2 cell303 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell303 (by gerver_kernel_decide)

private theorem checked310 : adaptiveCoverCheck 2 cell310 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell310 (by gerver_kernel_decide)

private theorem checked311 : adaptiveCoverCheck 2 cell311 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell311 (by gerver_kernel_decide)

private theorem checked312 : adaptiveCoverCheck 2 cell312 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell312 (by gerver_kernel_decide)

private theorem checked313 : adaptiveCoverCheck 2 cell313 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell313 (by gerver_kernel_decide)

private theorem checked320 : adaptiveCoverCheck 2 cell320 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell320 (by gerver_kernel_decide)

private theorem checked321 : adaptiveCoverCheck 2 cell321 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell321 (by gerver_kernel_decide)

private theorem checked322 : adaptiveCoverCheck 2 cell322 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell322 (by gerver_kernel_decide)

private theorem checked323 : adaptiveCoverCheck 2 cell323 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell323 (by gerver_kernel_decide)

private theorem checked330 : adaptiveCoverCheck 2 cell330 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell330 (by gerver_kernel_decide)

private theorem checked331 : adaptiveCoverCheck 2 cell331 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell331 (by gerver_kernel_decide)

private theorem checked332 : adaptiveCoverCheck 2 cell332 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell332 (by gerver_kernel_decide)

private theorem checked333 : adaptiveCoverCheck 2 cell333 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell333 (by gerver_kernel_decide)

private theorem checked00 : adaptiveCoverCheck 3 cell00 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell00
    checked000 checked001 checked002 checked003

private theorem checked01 : adaptiveCoverCheck 3 cell01 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell01
    checked010 checked011 checked012 checked013

private theorem checked02 : adaptiveCoverCheck 3 cell02 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell02
    checked020 checked021 checked022 checked023

private theorem checked03 : adaptiveCoverCheck 3 cell03 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell03
    checked030 checked031 checked032 checked033

private theorem checked10 : adaptiveCoverCheck 3 cell10 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell10 (by gerver_kernel_decide)

private theorem checked11 : adaptiveCoverCheck 3 cell11 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell11 (by gerver_kernel_decide)

private theorem checked12 : adaptiveCoverCheck 3 cell12 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell12
    checked120 checked121 checked122 checked123

private theorem checked13 : adaptiveCoverCheck 3 cell13 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell13 (by gerver_kernel_decide)

private theorem checked20 : adaptiveCoverCheck 3 cell20 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell20
    checked200 checked201 checked202 checked203

private theorem checked21 : adaptiveCoverCheck 3 cell21 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell21
    checked210 checked211 checked212 checked213

private theorem checked22 : adaptiveCoverCheck 3 cell22 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell22
    checked220 checked221 checked222 checked223

private theorem checked23 : adaptiveCoverCheck 3 cell23 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell23
    checked230 checked231 checked232 checked233

private theorem checked30 : adaptiveCoverCheck 3 cell30 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell30
    checked300 checked301 checked302 checked303

private theorem checked31 : adaptiveCoverCheck 3 cell31 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell31
    checked310 checked311 checked312 checked313

private theorem checked32 : adaptiveCoverCheck 3 cell32 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell32
    checked320 checked321 checked322 checked323

private theorem checked33 : adaptiveCoverCheck 3 cell33 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell33
    checked330 checked331 checked332 checked333

private theorem checked0 : adaptiveCoverCheck 4 cell0 = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cell0
    checked00 checked01 checked02 checked03

private theorem checked1 : adaptiveCoverCheck 4 cell1 = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cell1
    checked10 checked11 checked12 checked13

private theorem checked2 : adaptiveCoverCheck 4 cell2 = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cell2
    checked20 checked21 checked22 checked23

private theorem checked3 : adaptiveCoverCheck 4 cell3 = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cell3
    checked30 checked31 checked32 checked33

private theorem checkedRoot : adaptiveCoverCheck 5 cellRoot = true := by
  exact adaptiveCoverCheck_succ_of_children 4 cellRoot
    checked0 checked1 checked2 checked3

end CoverCertificate1d94560d47

theorem e24KC2PhiBelowLeaf33233_c2_c2_c1_c2 :
    adaptiveCoverCheck 5 (childHL phiBelowCell33233221) = true := by
  exact CoverCertificate1d94560d47.checkedRoot

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below Leaf33233_c2_c2_c1_c3_5_00389
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCells48d3b8afd4
namespace CoverCertificatefa0ec53117

private theorem checked220 : adaptiveCoverCheck 2 cell220 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell220 (by gerver_kernel_decide)

private theorem checked221 : adaptiveCoverCheck 2 cell221 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell221 (by gerver_kernel_decide)

private theorem checked222 : adaptiveCoverCheck 2 cell222 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell222 (by gerver_kernel_decide)

private theorem checked223 : adaptiveCoverCheck 2 cell223 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell223 (by gerver_kernel_decide)

private theorem checked00 : adaptiveCoverCheck 3 cell00 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell00 (by gerver_kernel_decide)

private theorem checked01 : adaptiveCoverCheck 3 cell01 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell01 (by gerver_kernel_decide)

private theorem checked02 : adaptiveCoverCheck 3 cell02 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell02 (by gerver_kernel_decide)

private theorem checked03 : adaptiveCoverCheck 3 cell03 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell03 (by gerver_kernel_decide)

private theorem checked10 : adaptiveCoverCheck 3 cell10 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell10 (by gerver_kernel_decide)

private theorem checked11 : adaptiveCoverCheck 3 cell11 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell11 (by gerver_kernel_decide)

private theorem checked12 : adaptiveCoverCheck 3 cell12 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell12 (by gerver_kernel_decide)

private theorem checked13 : adaptiveCoverCheck 3 cell13 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell13 (by gerver_kernel_decide)

private theorem checked20 : adaptiveCoverCheck 3 cell20 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell20 (by gerver_kernel_decide)

private theorem checked21 : adaptiveCoverCheck 3 cell21 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell21 (by gerver_kernel_decide)

private theorem checked22 : adaptiveCoverCheck 3 cell22 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell22
    checked220 checked221 checked222 checked223

private theorem checked23 : adaptiveCoverCheck 3 cell23 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell23 (by gerver_kernel_decide)

private theorem checked30 : adaptiveCoverCheck 3 cell30 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell30 (by gerver_kernel_decide)

private theorem checked31 : adaptiveCoverCheck 3 cell31 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell31 (by gerver_kernel_decide)

private theorem checked32 : adaptiveCoverCheck 3 cell32 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell32 (by gerver_kernel_decide)

private theorem checked33 : adaptiveCoverCheck 3 cell33 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell33 (by gerver_kernel_decide)

private theorem checked0 : adaptiveCoverCheck 4 cell0 = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cell0
    checked00 checked01 checked02 checked03

private theorem checked1 : adaptiveCoverCheck 4 cell1 = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cell1
    checked10 checked11 checked12 checked13

private theorem checked2 : adaptiveCoverCheck 4 cell2 = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cell2
    checked20 checked21 checked22 checked23

private theorem checked3 : adaptiveCoverCheck 4 cell3 = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cell3
    checked30 checked31 checked32 checked33

private theorem checkedRoot : adaptiveCoverCheck 5 cellRoot = true := by
  exact adaptiveCoverCheck_succ_of_children 4 cellRoot
    checked0 checked1 checked2 checked3

end CoverCertificatefa0ec53117

theorem e24KC2PhiBelowLeaf33233_c2_c2_c1_c3 :
    adaptiveCoverCheck 5 (childHH phiBelowCell33233221) = true := by
  exact CoverCertificatefa0ec53117.checkedRoot

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below Leaf33233_c2_c2_c2_c0_5_00392
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCellsf95c4e9f9f
namespace CoverCertificate38482fd67b

private theorem checked100 : adaptiveCoverCheck 2 cell100 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell100 (by gerver_kernel_decide)

private theorem checked101 : adaptiveCoverCheck 2 cell101 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell101 (by gerver_kernel_decide)

private theorem checked102 : adaptiveCoverCheck 2 cell102 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell102 (by gerver_kernel_decide)

private theorem checked103 : adaptiveCoverCheck 2 cell103 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell103 (by gerver_kernel_decide)

private theorem checked110 : adaptiveCoverCheck 2 cell110 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell110 (by gerver_kernel_decide)

private theorem checked111 : adaptiveCoverCheck 2 cell111 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell111 (by gerver_kernel_decide)

private theorem checked112 : adaptiveCoverCheck 2 cell112 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell112 (by gerver_kernel_decide)

private theorem checked113 : adaptiveCoverCheck 2 cell113 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell113 (by gerver_kernel_decide)

private theorem checked120 : adaptiveCoverCheck 2 cell120 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell120 (by gerver_kernel_decide)

private theorem checked121 : adaptiveCoverCheck 2 cell121 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell121 (by gerver_kernel_decide)

private theorem checked122 : adaptiveCoverCheck 2 cell122 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell122 (by gerver_kernel_decide)

private theorem checked123 : adaptiveCoverCheck 2 cell123 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell123 (by gerver_kernel_decide)

private theorem checked130 : adaptiveCoverCheck 2 cell130 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell130 (by gerver_kernel_decide)

private theorem checked131 : adaptiveCoverCheck 2 cell131 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell131 (by gerver_kernel_decide)

private theorem checked132 : adaptiveCoverCheck 2 cell132 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell132 (by gerver_kernel_decide)

private theorem checked133 : adaptiveCoverCheck 2 cell133 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell133 (by gerver_kernel_decide)

private theorem checked230 : adaptiveCoverCheck 2 cell230 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell230 (by gerver_kernel_decide)

private theorem checked231 : adaptiveCoverCheck 2 cell231 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell231 (by gerver_kernel_decide)

private theorem checked232 : adaptiveCoverCheck 2 cell232 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell232 (by gerver_kernel_decide)

private theorem checked233 : adaptiveCoverCheck 2 cell233 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell233 (by gerver_kernel_decide)

private theorem checked300 : adaptiveCoverCheck 2 cell300 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell300 (by gerver_kernel_decide)

private theorem checked301 : adaptiveCoverCheck 2 cell301 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell301 (by gerver_kernel_decide)

private theorem checked302 : adaptiveCoverCheck 2 cell302 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell302 (by gerver_kernel_decide)

private theorem checked303 : adaptiveCoverCheck 2 cell303 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell303 (by gerver_kernel_decide)

private theorem checked310 : adaptiveCoverCheck 2 cell310 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell310 (by gerver_kernel_decide)

private theorem checked311 : adaptiveCoverCheck 2 cell311 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell311 (by gerver_kernel_decide)

private theorem checked312 : adaptiveCoverCheck 2 cell312 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell312 (by gerver_kernel_decide)

private theorem checked313 : adaptiveCoverCheck 2 cell313 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell313 (by gerver_kernel_decide)

private theorem checked320 : adaptiveCoverCheck 2 cell320 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell320 (by gerver_kernel_decide)

private theorem checked321 : adaptiveCoverCheck 2 cell321 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell321 (by gerver_kernel_decide)

private theorem checked322 : adaptiveCoverCheck 2 cell322 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell322 (by gerver_kernel_decide)

private theorem checked323 : adaptiveCoverCheck 2 cell323 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell323 (by gerver_kernel_decide)

private theorem checked330 : adaptiveCoverCheck 2 cell330 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell330 (by gerver_kernel_decide)

private theorem checked331 : adaptiveCoverCheck 2 cell331 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell331 (by gerver_kernel_decide)

private theorem checked332 : adaptiveCoverCheck 2 cell332 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell332 (by gerver_kernel_decide)

private theorem checked333 : adaptiveCoverCheck 2 cell333 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell333 (by gerver_kernel_decide)

private theorem checked00 : adaptiveCoverCheck 3 cell00 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell00 (by gerver_kernel_decide)

private theorem checked01 : adaptiveCoverCheck 3 cell01 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell01 (by gerver_kernel_decide)

private theorem checked02 : adaptiveCoverCheck 3 cell02 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell02 (by gerver_kernel_decide)

private theorem checked03 : adaptiveCoverCheck 3 cell03 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell03 (by gerver_kernel_decide)

private theorem checked10 : adaptiveCoverCheck 3 cell10 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell10
    checked100 checked101 checked102 checked103

private theorem checked11 : adaptiveCoverCheck 3 cell11 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell11
    checked110 checked111 checked112 checked113

private theorem checked12 : adaptiveCoverCheck 3 cell12 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell12
    checked120 checked121 checked122 checked123

private theorem checked13 : adaptiveCoverCheck 3 cell13 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell13
    checked130 checked131 checked132 checked133

private theorem checked20 : adaptiveCoverCheck 3 cell20 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell20 (by gerver_kernel_decide)

private theorem checked21 : adaptiveCoverCheck 3 cell21 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell21 (by gerver_kernel_decide)

private theorem checked22 : adaptiveCoverCheck 3 cell22 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell22 (by gerver_kernel_decide)

private theorem checked23 : adaptiveCoverCheck 3 cell23 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell23
    checked230 checked231 checked232 checked233

private theorem checked30 : adaptiveCoverCheck 3 cell30 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell30
    checked300 checked301 checked302 checked303

private theorem checked31 : adaptiveCoverCheck 3 cell31 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell31
    checked310 checked311 checked312 checked313

private theorem checked32 : adaptiveCoverCheck 3 cell32 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell32
    checked320 checked321 checked322 checked323

private theorem checked33 : adaptiveCoverCheck 3 cell33 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell33
    checked330 checked331 checked332 checked333

private theorem checked0 : adaptiveCoverCheck 4 cell0 = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cell0
    checked00 checked01 checked02 checked03

private theorem checked1 : adaptiveCoverCheck 4 cell1 = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cell1
    checked10 checked11 checked12 checked13

private theorem checked2 : adaptiveCoverCheck 4 cell2 = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cell2
    checked20 checked21 checked22 checked23

private theorem checked3 : adaptiveCoverCheck 4 cell3 = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cell3
    checked30 checked31 checked32 checked33

private theorem checkedRoot : adaptiveCoverCheck 5 cellRoot = true := by
  exact adaptiveCoverCheck_succ_of_children 4 cellRoot
    checked0 checked1 checked2 checked3

end CoverCertificate38482fd67b

theorem e24KC2PhiBelowLeaf33233_c2_c2_c2_c0 :
    adaptiveCoverCheck 5 (childLL phiBelowCell33233222) = true := by
  exact CoverCertificate38482fd67b.checkedRoot

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below Leaf33233_c2_c2_c2_c1_c0_4_00394
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCells38449ac605
namespace CoverCertificate774f03a3cd

private theorem checked00 : adaptiveCoverCheck 2 cell00 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell00 (by gerver_kernel_decide)

private theorem checked01 : adaptiveCoverCheck 2 cell01 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell01 (by gerver_kernel_decide)

private theorem checked02 : adaptiveCoverCheck 2 cell02 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell02 (by gerver_kernel_decide)

private theorem checked03 : adaptiveCoverCheck 2 cell03 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell03 (by gerver_kernel_decide)

private theorem checked10 : adaptiveCoverCheck 2 cell10 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell10 (by gerver_kernel_decide)

private theorem checked11 : adaptiveCoverCheck 2 cell11 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell11 (by gerver_kernel_decide)

private theorem checked12 : adaptiveCoverCheck 2 cell12 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell12 (by gerver_kernel_decide)

private theorem checked13 : adaptiveCoverCheck 2 cell13 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell13 (by gerver_kernel_decide)

private theorem checked20 : adaptiveCoverCheck 2 cell20 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell20 (by gerver_kernel_decide)

private theorem checked21 : adaptiveCoverCheck 2 cell21 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell21 (by gerver_kernel_decide)

private theorem checked22 : adaptiveCoverCheck 2 cell22 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell22 (by gerver_kernel_decide)

private theorem checked23 : adaptiveCoverCheck 2 cell23 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell23 (by gerver_kernel_decide)

private theorem checked30 : adaptiveCoverCheck 2 cell30 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell30 (by gerver_kernel_decide)

private theorem checked31 : adaptiveCoverCheck 2 cell31 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell31 (by gerver_kernel_decide)

private theorem checked32 : adaptiveCoverCheck 2 cell32 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell32 (by gerver_kernel_decide)

private theorem checked33 : adaptiveCoverCheck 2 cell33 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell33 (by gerver_kernel_decide)

private theorem checked0 : adaptiveCoverCheck 3 cell0 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell0
    checked00 checked01 checked02 checked03

private theorem checked1 : adaptiveCoverCheck 3 cell1 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell1
    checked10 checked11 checked12 checked13

private theorem checked2 : adaptiveCoverCheck 3 cell2 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell2
    checked20 checked21 checked22 checked23

private theorem checked3 : adaptiveCoverCheck 3 cell3 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell3
    checked30 checked31 checked32 checked33

private theorem checkedRoot : adaptiveCoverCheck 4 cellRoot = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cellRoot
    checked0 checked1 checked2 checked3

end CoverCertificate774f03a3cd

theorem e24KC2PhiBelowLeaf33233_c2_c2_c2_c1_c0 :
    adaptiveCoverCheck 4 (childLL (childLH phiBelowCell33233222)) = true := by
  exact CoverCertificate774f03a3cd.checkedRoot

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below Leaf33233_c2_c2_c2_c1_c1_4_00395
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCells43ee04fc11
namespace CoverCertificate141819f8d7

private theorem checked00 : adaptiveCoverCheck 2 cell00 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell00 (by gerver_kernel_decide)

private theorem checked01 : adaptiveCoverCheck 2 cell01 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell01 (by gerver_kernel_decide)

private theorem checked02 : adaptiveCoverCheck 2 cell02 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell02 (by gerver_kernel_decide)

private theorem checked03 : adaptiveCoverCheck 2 cell03 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell03 (by gerver_kernel_decide)

private theorem checked10 : adaptiveCoverCheck 2 cell10 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell10 (by gerver_kernel_decide)

private theorem checked11 : adaptiveCoverCheck 2 cell11 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell11 (by gerver_kernel_decide)

private theorem checked12 : adaptiveCoverCheck 2 cell12 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell12 (by gerver_kernel_decide)

private theorem checked13 : adaptiveCoverCheck 2 cell13 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell13 (by gerver_kernel_decide)

private theorem checked20 : adaptiveCoverCheck 2 cell20 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell20 (by gerver_kernel_decide)

private theorem checked21 : adaptiveCoverCheck 2 cell21 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell21 (by gerver_kernel_decide)

private theorem checked22 : adaptiveCoverCheck 2 cell22 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell22 (by gerver_kernel_decide)

private theorem checked23 : adaptiveCoverCheck 2 cell23 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell23 (by gerver_kernel_decide)

private theorem checked30 : adaptiveCoverCheck 2 cell30 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell30 (by gerver_kernel_decide)

private theorem checked31 : adaptiveCoverCheck 2 cell31 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell31 (by gerver_kernel_decide)

private theorem checked32 : adaptiveCoverCheck 2 cell32 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell32 (by gerver_kernel_decide)

private theorem checked33 : adaptiveCoverCheck 2 cell33 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell33 (by gerver_kernel_decide)

private theorem checked0 : adaptiveCoverCheck 3 cell0 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell0
    checked00 checked01 checked02 checked03

private theorem checked1 : adaptiveCoverCheck 3 cell1 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell1
    checked10 checked11 checked12 checked13

private theorem checked2 : adaptiveCoverCheck 3 cell2 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell2
    checked20 checked21 checked22 checked23

private theorem checked3 : adaptiveCoverCheck 3 cell3 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell3
    checked30 checked31 checked32 checked33

private theorem checkedRoot : adaptiveCoverCheck 4 cellRoot = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cellRoot
    checked0 checked1 checked2 checked3

end CoverCertificate141819f8d7

theorem e24KC2PhiBelowLeaf33233_c2_c2_c2_c1_c1 :
    adaptiveCoverCheck 4 (childLH (childLH phiBelowCell33233222)) = true := by
  exact CoverCertificate141819f8d7.checkedRoot

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below Leaf33233_c2_c2_c2_c1_c2_4_00396
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCells303915a97c
namespace CoverCertificated9624571ac

private theorem checked00 : adaptiveCoverCheck 2 cell00 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell00 (by gerver_kernel_decide)

private theorem checked01 : adaptiveCoverCheck 2 cell01 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell01 (by gerver_kernel_decide)

private theorem checked02 : adaptiveCoverCheck 2 cell02 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell02 (by gerver_kernel_decide)

private theorem checked03 : adaptiveCoverCheck 2 cell03 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell03 (by gerver_kernel_decide)

private theorem checked10 : adaptiveCoverCheck 2 cell10 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell10 (by gerver_kernel_decide)

private theorem checked11 : adaptiveCoverCheck 2 cell11 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell11 (by gerver_kernel_decide)

private theorem checked12 : adaptiveCoverCheck 2 cell12 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell12 (by gerver_kernel_decide)

private theorem checked13 : adaptiveCoverCheck 2 cell13 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell13 (by gerver_kernel_decide)

private theorem checked20 : adaptiveCoverCheck 2 cell20 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell20 (by gerver_kernel_decide)

private theorem checked21 : adaptiveCoverCheck 2 cell21 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell21 (by gerver_kernel_decide)

private theorem checked22 : adaptiveCoverCheck 2 cell22 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell22 (by gerver_kernel_decide)

private theorem checked23 : adaptiveCoverCheck 2 cell23 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell23 (by gerver_kernel_decide)

private theorem checked30 : adaptiveCoverCheck 2 cell30 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell30 (by gerver_kernel_decide)

private theorem checked31 : adaptiveCoverCheck 2 cell31 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell31 (by gerver_kernel_decide)

private theorem checked32 : adaptiveCoverCheck 2 cell32 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell32 (by gerver_kernel_decide)

private theorem checked33 : adaptiveCoverCheck 2 cell33 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell33 (by gerver_kernel_decide)

private theorem checked0 : adaptiveCoverCheck 3 cell0 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell0
    checked00 checked01 checked02 checked03

private theorem checked1 : adaptiveCoverCheck 3 cell1 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell1
    checked10 checked11 checked12 checked13

private theorem checked2 : adaptiveCoverCheck 3 cell2 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell2
    checked20 checked21 checked22 checked23

private theorem checked3 : adaptiveCoverCheck 3 cell3 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell3
    checked30 checked31 checked32 checked33

private theorem checkedRoot : adaptiveCoverCheck 4 cellRoot = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cellRoot
    checked0 checked1 checked2 checked3

end CoverCertificated9624571ac

theorem e24KC2PhiBelowLeaf33233_c2_c2_c2_c1_c2 :
    adaptiveCoverCheck 4 (childHL (childLH phiBelowCell33233222)) = true := by
  exact CoverCertificated9624571ac.checkedRoot

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below Leaf33233_c2_c2_c2_c1_c3_4_00397
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCells88a95e6b6b
namespace CoverCertificate6840dd8bca

private theorem checked00 : adaptiveCoverCheck 2 cell00 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell00 (by gerver_kernel_decide)

private theorem checked01 : adaptiveCoverCheck 2 cell01 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell01 (by gerver_kernel_decide)

private theorem checked02 : adaptiveCoverCheck 2 cell02 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell02 (by gerver_kernel_decide)

private theorem checked03 : adaptiveCoverCheck 2 cell03 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell03 (by gerver_kernel_decide)

private theorem checked10 : adaptiveCoverCheck 2 cell10 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell10 (by gerver_kernel_decide)

private theorem checked11 : adaptiveCoverCheck 2 cell11 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell11 (by gerver_kernel_decide)

private theorem checked12 : adaptiveCoverCheck 2 cell12 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell12 (by gerver_kernel_decide)

private theorem checked13 : adaptiveCoverCheck 2 cell13 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell13 (by gerver_kernel_decide)

private theorem checked20 : adaptiveCoverCheck 2 cell20 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell20 (by gerver_kernel_decide)

private theorem checked21 : adaptiveCoverCheck 2 cell21 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell21 (by gerver_kernel_decide)

private theorem checked22 : adaptiveCoverCheck 2 cell22 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell22 (by gerver_kernel_decide)

private theorem checked23 : adaptiveCoverCheck 2 cell23 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell23 (by gerver_kernel_decide)

private theorem checked30 : adaptiveCoverCheck 2 cell30 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell30 (by gerver_kernel_decide)

private theorem checked31 : adaptiveCoverCheck 2 cell31 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell31 (by gerver_kernel_decide)

private theorem checked32 : adaptiveCoverCheck 2 cell32 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell32 (by gerver_kernel_decide)

private theorem checked33 : adaptiveCoverCheck 2 cell33 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell33 (by gerver_kernel_decide)

private theorem checked0 : adaptiveCoverCheck 3 cell0 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell0
    checked00 checked01 checked02 checked03

private theorem checked1 : adaptiveCoverCheck 3 cell1 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell1
    checked10 checked11 checked12 checked13

private theorem checked2 : adaptiveCoverCheck 3 cell2 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell2
    checked20 checked21 checked22 checked23

private theorem checked3 : adaptiveCoverCheck 3 cell3 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell3
    checked30 checked31 checked32 checked33

private theorem checkedRoot : adaptiveCoverCheck 4 cellRoot = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cellRoot
    checked0 checked1 checked2 checked3

end CoverCertificate6840dd8bca

theorem e24KC2PhiBelowLeaf33233_c2_c2_c2_c1_c3 :
    adaptiveCoverCheck 4 (childHH (childLH phiBelowCell33233222)) = true := by
  exact CoverCertificate6840dd8bca.checkedRoot

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below Leaf33233_c2_c2_c2_c2_5_00399
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCells4611c2250a
namespace CoverCertificate781ead79bd

private theorem checked100 : adaptiveCoverCheck 2 cell100 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell100 (by gerver_kernel_decide)

private theorem checked101 : adaptiveCoverCheck 2 cell101 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell101 (by gerver_kernel_decide)

private theorem checked102 : adaptiveCoverCheck 2 cell102 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell102 (by gerver_kernel_decide)

private theorem checked103 : adaptiveCoverCheck 2 cell103 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell103 (by gerver_kernel_decide)

private theorem checked110 : adaptiveCoverCheck 2 cell110 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell110 (by gerver_kernel_decide)

private theorem checked111 : adaptiveCoverCheck 2 cell111 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell111 (by gerver_kernel_decide)

private theorem checked112 : adaptiveCoverCheck 2 cell112 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell112 (by gerver_kernel_decide)

private theorem checked113 : adaptiveCoverCheck 2 cell113 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell113 (by gerver_kernel_decide)

private theorem checked120 : adaptiveCoverCheck 2 cell120 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell120 (by gerver_kernel_decide)

private theorem checked121 : adaptiveCoverCheck 2 cell121 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell121 (by gerver_kernel_decide)

private theorem checked122 : adaptiveCoverCheck 2 cell122 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell122 (by gerver_kernel_decide)

private theorem checked123 : adaptiveCoverCheck 2 cell123 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell123 (by gerver_kernel_decide)

private theorem checked130 : adaptiveCoverCheck 2 cell130 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell130 (by gerver_kernel_decide)

private theorem checked131 : adaptiveCoverCheck 2 cell131 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell131 (by gerver_kernel_decide)

private theorem checked132 : adaptiveCoverCheck 2 cell132 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell132 (by gerver_kernel_decide)

private theorem checked133 : adaptiveCoverCheck 2 cell133 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell133 (by gerver_kernel_decide)

private theorem checked310 : adaptiveCoverCheck 2 cell310 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell310 (by gerver_kernel_decide)

private theorem checked311 : adaptiveCoverCheck 2 cell311 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell311 (by gerver_kernel_decide)

private theorem checked312 : adaptiveCoverCheck 2 cell312 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell312 (by gerver_kernel_decide)

private theorem checked313 : adaptiveCoverCheck 2 cell313 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell313 (by gerver_kernel_decide)

private theorem checked00 : adaptiveCoverCheck 3 cell00 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell00 (by gerver_kernel_decide)

private theorem checked01 : adaptiveCoverCheck 3 cell01 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell01 (by gerver_kernel_decide)

private theorem checked02 : adaptiveCoverCheck 3 cell02 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell02 (by gerver_kernel_decide)

private theorem checked03 : adaptiveCoverCheck 3 cell03 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell03 (by gerver_kernel_decide)

private theorem checked10 : adaptiveCoverCheck 3 cell10 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell10
    checked100 checked101 checked102 checked103

private theorem checked11 : adaptiveCoverCheck 3 cell11 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell11
    checked110 checked111 checked112 checked113

private theorem checked12 : adaptiveCoverCheck 3 cell12 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell12
    checked120 checked121 checked122 checked123

private theorem checked13 : adaptiveCoverCheck 3 cell13 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell13
    checked130 checked131 checked132 checked133

private theorem checked20 : adaptiveCoverCheck 3 cell20 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell20 (by gerver_kernel_decide)

private theorem checked21 : adaptiveCoverCheck 3 cell21 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell21 (by gerver_kernel_decide)

private theorem checked22 : adaptiveCoverCheck 3 cell22 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell22 (by gerver_kernel_decide)

private theorem checked23 : adaptiveCoverCheck 3 cell23 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell23 (by gerver_kernel_decide)

private theorem checked30 : adaptiveCoverCheck 3 cell30 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell30 (by gerver_kernel_decide)

private theorem checked31 : adaptiveCoverCheck 3 cell31 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell31
    checked310 checked311 checked312 checked313

private theorem checked32 : adaptiveCoverCheck 3 cell32 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell32 (by gerver_kernel_decide)

private theorem checked33 : adaptiveCoverCheck 3 cell33 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell33 (by gerver_kernel_decide)

private theorem checked0 : adaptiveCoverCheck 4 cell0 = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cell0
    checked00 checked01 checked02 checked03

private theorem checked1 : adaptiveCoverCheck 4 cell1 = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cell1
    checked10 checked11 checked12 checked13

private theorem checked2 : adaptiveCoverCheck 4 cell2 = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cell2
    checked20 checked21 checked22 checked23

private theorem checked3 : adaptiveCoverCheck 4 cell3 = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cell3
    checked30 checked31 checked32 checked33

private theorem checkedRoot : adaptiveCoverCheck 5 cellRoot = true := by
  exact adaptiveCoverCheck_succ_of_children 4 cellRoot
    checked0 checked1 checked2 checked3

end CoverCertificate781ead79bd

theorem e24KC2PhiBelowLeaf33233_c2_c2_c2_c2 :
    adaptiveCoverCheck 5 (childHL phiBelowCell33233222) = true := by
  exact CoverCertificate781ead79bd.checkedRoot

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below Leaf33233_c2_c2_c2_c3_5_00400
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCellscbfda2707a
namespace CoverCertificatefcce63a7f6

private theorem checked000 : adaptiveCoverCheck 2 cell000 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell000 (by gerver_kernel_decide)

private theorem checked001 : adaptiveCoverCheck 2 cell001 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell001 (by gerver_kernel_decide)

private theorem checked002 : adaptiveCoverCheck 2 cell002 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell002 (by gerver_kernel_decide)

private theorem checked003 : adaptiveCoverCheck 2 cell003 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell003 (by gerver_kernel_decide)

private theorem checked010 : adaptiveCoverCheck 2 cell010 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell010 (by gerver_kernel_decide)

private theorem checked011 : adaptiveCoverCheck 2 cell011 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell011 (by gerver_kernel_decide)

private theorem checked012 : adaptiveCoverCheck 2 cell012 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell012 (by gerver_kernel_decide)

private theorem checked013 : adaptiveCoverCheck 2 cell013 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell013 (by gerver_kernel_decide)

private theorem checked020 : adaptiveCoverCheck 2 cell020 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell020 (by gerver_kernel_decide)

private theorem checked021 : adaptiveCoverCheck 2 cell021 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell021 (by gerver_kernel_decide)

private theorem checked022 : adaptiveCoverCheck 2 cell022 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell022 (by gerver_kernel_decide)

private theorem checked023 : adaptiveCoverCheck 2 cell023 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell023 (by gerver_kernel_decide)

private theorem checked030 : adaptiveCoverCheck 2 cell030 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell030 (by gerver_kernel_decide)

private theorem checked031 : adaptiveCoverCheck 2 cell031 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell031 (by gerver_kernel_decide)

private theorem checked032 : adaptiveCoverCheck 2 cell032 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell032 (by gerver_kernel_decide)

private theorem checked033 : adaptiveCoverCheck 2 cell033 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell033 (by gerver_kernel_decide)

private theorem checked100 : adaptiveCoverCheck 2 cell100 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell100 (by gerver_kernel_decide)

private theorem checked101 : adaptiveCoverCheck 2 cell101 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell101 (by gerver_kernel_decide)

private theorem checked102 : adaptiveCoverCheck 2 cell102 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell102 (by gerver_kernel_decide)

private theorem checked103 : adaptiveCoverCheck 2 cell103 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell103 (by gerver_kernel_decide)

private theorem checked110 : adaptiveCoverCheck 2 cell110 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell110 (by gerver_kernel_decide)

private theorem checked111 : adaptiveCoverCheck 2 cell111 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell111 (by gerver_kernel_decide)

private theorem checked112 : adaptiveCoverCheck 2 cell112 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell112 (by gerver_kernel_decide)

private theorem checked113 : adaptiveCoverCheck 2 cell113 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell113 (by gerver_kernel_decide)

private theorem checked120 : adaptiveCoverCheck 2 cell120 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell120 (by gerver_kernel_decide)

private theorem checked121 : adaptiveCoverCheck 2 cell121 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell121 (by gerver_kernel_decide)

private theorem checked122 : adaptiveCoverCheck 2 cell122 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell122 (by gerver_kernel_decide)

private theorem checked123 : adaptiveCoverCheck 2 cell123 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell123 (by gerver_kernel_decide)

private theorem checked130 : adaptiveCoverCheck 2 cell130 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell130 (by gerver_kernel_decide)

private theorem checked131 : adaptiveCoverCheck 2 cell131 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell131 (by gerver_kernel_decide)

private theorem checked132 : adaptiveCoverCheck 2 cell132 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell132 (by gerver_kernel_decide)

private theorem checked133 : adaptiveCoverCheck 2 cell133 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell133 (by gerver_kernel_decide)

private theorem checked200 : adaptiveCoverCheck 2 cell200 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell200 (by gerver_kernel_decide)

private theorem checked201 : adaptiveCoverCheck 2 cell201 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell201 (by gerver_kernel_decide)

private theorem checked202 : adaptiveCoverCheck 2 cell202 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell202 (by gerver_kernel_decide)

private theorem checked203 : adaptiveCoverCheck 2 cell203 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell203 (by gerver_kernel_decide)

private theorem checked210 : adaptiveCoverCheck 2 cell210 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell210 (by gerver_kernel_decide)

private theorem checked211 : adaptiveCoverCheck 2 cell211 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell211 (by gerver_kernel_decide)

private theorem checked212 : adaptiveCoverCheck 2 cell212 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell212 (by gerver_kernel_decide)

private theorem checked213 : adaptiveCoverCheck 2 cell213 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell213 (by gerver_kernel_decide)

private theorem checked220 : adaptiveCoverCheck 2 cell220 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell220 (by gerver_kernel_decide)

private theorem checked221 : adaptiveCoverCheck 2 cell221 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell221 (by gerver_kernel_decide)

private theorem checked222 : adaptiveCoverCheck 2 cell222 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell222 (by gerver_kernel_decide)

private theorem checked223 : adaptiveCoverCheck 2 cell223 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell223 (by gerver_kernel_decide)

private theorem checked230 : adaptiveCoverCheck 2 cell230 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell230 (by gerver_kernel_decide)

private theorem checked231 : adaptiveCoverCheck 2 cell231 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell231 (by gerver_kernel_decide)

private theorem checked232 : adaptiveCoverCheck 2 cell232 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell232 (by gerver_kernel_decide)

private theorem checked233 : adaptiveCoverCheck 2 cell233 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell233 (by gerver_kernel_decide)

private theorem checked300 : adaptiveCoverCheck 2 cell300 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell300 (by gerver_kernel_decide)

private theorem checked301 : adaptiveCoverCheck 2 cell301 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell301 (by gerver_kernel_decide)

private theorem checked302 : adaptiveCoverCheck 2 cell302 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell302 (by gerver_kernel_decide)

private theorem checked303 : adaptiveCoverCheck 2 cell303 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell303 (by gerver_kernel_decide)

private theorem checked310 : adaptiveCoverCheck 2 cell310 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell310 (by gerver_kernel_decide)

private theorem checked311 : adaptiveCoverCheck 2 cell311 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell311 (by gerver_kernel_decide)

private theorem checked312 : adaptiveCoverCheck 2 cell312 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell312 (by gerver_kernel_decide)

private theorem checked313 : adaptiveCoverCheck 2 cell313 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell313 (by gerver_kernel_decide)

private theorem checked320 : adaptiveCoverCheck 2 cell320 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell320 (by gerver_kernel_decide)

private theorem checked321 : adaptiveCoverCheck 2 cell321 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell321 (by gerver_kernel_decide)

private theorem checked322 : adaptiveCoverCheck 2 cell322 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell322 (by gerver_kernel_decide)

private theorem checked323 : adaptiveCoverCheck 2 cell323 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell323 (by gerver_kernel_decide)

private theorem checked330 : adaptiveCoverCheck 2 cell330 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell330 (by gerver_kernel_decide)

private theorem checked331 : adaptiveCoverCheck 2 cell331 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell331 (by gerver_kernel_decide)

private theorem checked332 : adaptiveCoverCheck 2 cell332 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell332 (by gerver_kernel_decide)

private theorem checked333 : adaptiveCoverCheck 2 cell333 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell333 (by gerver_kernel_decide)

private theorem checked00 : adaptiveCoverCheck 3 cell00 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell00
    checked000 checked001 checked002 checked003

private theorem checked01 : adaptiveCoverCheck 3 cell01 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell01
    checked010 checked011 checked012 checked013

private theorem checked02 : adaptiveCoverCheck 3 cell02 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell02
    checked020 checked021 checked022 checked023

private theorem checked03 : adaptiveCoverCheck 3 cell03 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell03
    checked030 checked031 checked032 checked033

private theorem checked10 : adaptiveCoverCheck 3 cell10 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell10
    checked100 checked101 checked102 checked103

private theorem checked11 : adaptiveCoverCheck 3 cell11 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell11
    checked110 checked111 checked112 checked113

private theorem checked12 : adaptiveCoverCheck 3 cell12 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell12
    checked120 checked121 checked122 checked123

private theorem checked13 : adaptiveCoverCheck 3 cell13 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell13
    checked130 checked131 checked132 checked133

private theorem checked20 : adaptiveCoverCheck 3 cell20 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell20
    checked200 checked201 checked202 checked203

private theorem checked21 : adaptiveCoverCheck 3 cell21 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell21
    checked210 checked211 checked212 checked213

private theorem checked22 : adaptiveCoverCheck 3 cell22 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell22
    checked220 checked221 checked222 checked223

private theorem checked23 : adaptiveCoverCheck 3 cell23 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell23
    checked230 checked231 checked232 checked233

private theorem checked30 : adaptiveCoverCheck 3 cell30 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell30
    checked300 checked301 checked302 checked303

private theorem checked31 : adaptiveCoverCheck 3 cell31 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell31
    checked310 checked311 checked312 checked313

private theorem checked32 : adaptiveCoverCheck 3 cell32 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell32
    checked320 checked321 checked322 checked323

private theorem checked33 : adaptiveCoverCheck 3 cell33 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell33
    checked330 checked331 checked332 checked333

private theorem checked0 : adaptiveCoverCheck 4 cell0 = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cell0
    checked00 checked01 checked02 checked03

private theorem checked1 : adaptiveCoverCheck 4 cell1 = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cell1
    checked10 checked11 checked12 checked13

private theorem checked2 : adaptiveCoverCheck 4 cell2 = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cell2
    checked20 checked21 checked22 checked23

private theorem checked3 : adaptiveCoverCheck 4 cell3 = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cell3
    checked30 checked31 checked32 checked33

private theorem checkedRoot : adaptiveCoverCheck 5 cellRoot = true := by
  exact adaptiveCoverCheck_succ_of_children 4 cellRoot
    checked0 checked1 checked2 checked3

end CoverCertificatefcce63a7f6

theorem e24KC2PhiBelowLeaf33233_c2_c2_c2_c3 :
    adaptiveCoverCheck 5 (childHH phiBelowCell33233222) = true := by
  exact CoverCertificatefcce63a7f6.checkedRoot

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below Leaf33233_c2_c2_c3_c0_c0_4_00404
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCells003531f536
namespace CoverCertificate84a4f6988f

private theorem checked130 : adaptiveCoverCheck 1 cell130 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell130 (by gerver_kernel_decide)

private theorem checked131 : adaptiveCoverCheck 1 cell131 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell131 (by gerver_kernel_decide)

private theorem checked132 : adaptiveCoverCheck 1 cell132 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell132 (by gerver_kernel_decide)

private theorem checked133 : adaptiveCoverCheck 1 cell133 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell133 (by gerver_kernel_decide)

private theorem checked310 : adaptiveCoverCheck 1 cell310 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell310 (by gerver_kernel_decide)

private theorem checked311 : adaptiveCoverCheck 1 cell311 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell311 (by gerver_kernel_decide)

private theorem checked312 : adaptiveCoverCheck 1 cell312 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell312 (by gerver_kernel_decide)

private theorem checked313 : adaptiveCoverCheck 1 cell313 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell313 (by gerver_kernel_decide)

private theorem checked330 : adaptiveCoverCheck 1 cell330 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell330 (by gerver_kernel_decide)

private theorem checked331 : adaptiveCoverCheck 1 cell331 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell331 (by gerver_kernel_decide)

private theorem checked332 : adaptiveCoverCheck 1 cell332 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell332 (by gerver_kernel_decide)

private theorem checked333 : adaptiveCoverCheck 1 cell333 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell333 (by gerver_kernel_decide)

private theorem checked00 : adaptiveCoverCheck 2 cell00 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell00 (by gerver_kernel_decide)

private theorem checked01 : adaptiveCoverCheck 2 cell01 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell01 (by gerver_kernel_decide)

private theorem checked02 : adaptiveCoverCheck 2 cell02 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell02 (by gerver_kernel_decide)

private theorem checked03 : adaptiveCoverCheck 2 cell03 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell03 (by gerver_kernel_decide)

private theorem checked10 : adaptiveCoverCheck 2 cell10 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell10 (by gerver_kernel_decide)

private theorem checked11 : adaptiveCoverCheck 2 cell11 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell11 (by gerver_kernel_decide)

private theorem checked12 : adaptiveCoverCheck 2 cell12 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell12 (by gerver_kernel_decide)

private theorem checked13 : adaptiveCoverCheck 2 cell13 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell13
    checked130 checked131 checked132 checked133

private theorem checked20 : adaptiveCoverCheck 2 cell20 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell20 (by gerver_kernel_decide)

private theorem checked21 : adaptiveCoverCheck 2 cell21 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell21 (by gerver_kernel_decide)

private theorem checked22 : adaptiveCoverCheck 2 cell22 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell22 (by gerver_kernel_decide)

private theorem checked23 : adaptiveCoverCheck 2 cell23 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell23 (by gerver_kernel_decide)

private theorem checked30 : adaptiveCoverCheck 2 cell30 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell30 (by gerver_kernel_decide)

private theorem checked31 : adaptiveCoverCheck 2 cell31 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell31
    checked310 checked311 checked312 checked313

private theorem checked32 : adaptiveCoverCheck 2 cell32 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell32 (by gerver_kernel_decide)

private theorem checked33 : adaptiveCoverCheck 2 cell33 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell33
    checked330 checked331 checked332 checked333

private theorem checked0 : adaptiveCoverCheck 3 cell0 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell0
    checked00 checked01 checked02 checked03

private theorem checked1 : adaptiveCoverCheck 3 cell1 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell1
    checked10 checked11 checked12 checked13

private theorem checked2 : adaptiveCoverCheck 3 cell2 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell2
    checked20 checked21 checked22 checked23

private theorem checked3 : adaptiveCoverCheck 3 cell3 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell3
    checked30 checked31 checked32 checked33

private theorem checkedRoot : adaptiveCoverCheck 4 cellRoot = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cellRoot
    checked0 checked1 checked2 checked3

end CoverCertificate84a4f6988f

theorem e24KC2PhiBelowLeaf33233_c2_c2_c3_c0_c0 :
    adaptiveCoverCheck 4 (childLL (childLL phiBelowCell33233223)) = true := by
  exact CoverCertificate84a4f6988f.checkedRoot

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below Leaf33233_c2_c2_c3_c0_c1_4_00405
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCells1f3e328824
namespace CoverCertificate03b35dd0cf

private theorem checked200 : adaptiveCoverCheck 1 cell200 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell200 (by gerver_kernel_decide)

private theorem checked201 : adaptiveCoverCheck 1 cell201 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell201 (by gerver_kernel_decide)

private theorem checked202 : adaptiveCoverCheck 1 cell202 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell202 (by gerver_kernel_decide)

private theorem checked203 : adaptiveCoverCheck 1 cell203 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell203 (by gerver_kernel_decide)

private theorem checked220 : adaptiveCoverCheck 1 cell220 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell220 (by gerver_kernel_decide)

private theorem checked221 : adaptiveCoverCheck 1 cell221 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell221 (by gerver_kernel_decide)

private theorem checked222 : adaptiveCoverCheck 1 cell222 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell222 (by gerver_kernel_decide)

private theorem checked223 : adaptiveCoverCheck 1 cell223 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell223 (by gerver_kernel_decide)

private theorem checked230 : adaptiveCoverCheck 1 cell230 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell230 (by gerver_kernel_decide)

private theorem checked231 : adaptiveCoverCheck 1 cell231 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell231 (by gerver_kernel_decide)

private theorem checked232 : adaptiveCoverCheck 1 cell232 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell232 (by gerver_kernel_decide)

private theorem checked233 : adaptiveCoverCheck 1 cell233 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell233 (by gerver_kernel_decide)

private theorem checked00 : adaptiveCoverCheck 2 cell00 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell00 (by gerver_kernel_decide)

private theorem checked01 : adaptiveCoverCheck 2 cell01 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell01 (by gerver_kernel_decide)

private theorem checked02 : adaptiveCoverCheck 2 cell02 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell02 (by gerver_kernel_decide)

private theorem checked03 : adaptiveCoverCheck 2 cell03 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell03 (by gerver_kernel_decide)

private theorem checked10 : adaptiveCoverCheck 2 cell10 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell10 (by gerver_kernel_decide)

private theorem checked11 : adaptiveCoverCheck 2 cell11 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell11 (by gerver_kernel_decide)

private theorem checked12 : adaptiveCoverCheck 2 cell12 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell12 (by gerver_kernel_decide)

private theorem checked13 : adaptiveCoverCheck 2 cell13 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell13 (by gerver_kernel_decide)

private theorem checked20 : adaptiveCoverCheck 2 cell20 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell20
    checked200 checked201 checked202 checked203

private theorem checked21 : adaptiveCoverCheck 2 cell21 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell21 (by gerver_kernel_decide)

private theorem checked22 : adaptiveCoverCheck 2 cell22 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell22
    checked220 checked221 checked222 checked223

private theorem checked23 : adaptiveCoverCheck 2 cell23 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell23
    checked230 checked231 checked232 checked233

private theorem checked30 : adaptiveCoverCheck 2 cell30 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell30 (by gerver_kernel_decide)

private theorem checked31 : adaptiveCoverCheck 2 cell31 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell31 (by gerver_kernel_decide)

private theorem checked32 : adaptiveCoverCheck 2 cell32 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell32 (by gerver_kernel_decide)

private theorem checked33 : adaptiveCoverCheck 2 cell33 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell33 (by gerver_kernel_decide)

private theorem checked0 : adaptiveCoverCheck 3 cell0 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell0
    checked00 checked01 checked02 checked03

private theorem checked1 : adaptiveCoverCheck 3 cell1 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell1
    checked10 checked11 checked12 checked13

private theorem checked2 : adaptiveCoverCheck 3 cell2 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell2
    checked20 checked21 checked22 checked23

private theorem checked3 : adaptiveCoverCheck 3 cell3 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell3
    checked30 checked31 checked32 checked33

private theorem checkedRoot : adaptiveCoverCheck 4 cellRoot = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cellRoot
    checked0 checked1 checked2 checked3

end CoverCertificate03b35dd0cf

theorem e24KC2PhiBelowLeaf33233_c2_c2_c3_c0_c1 :
    adaptiveCoverCheck 4 (childLH (childLL phiBelowCell33233223)) = true := by
  exact CoverCertificate03b35dd0cf.checkedRoot

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below Leaf33233_c2_c2_c3_c0_c2_4_00406
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCells47ff5dcac0
namespace CoverCertificate2781da35b5

private theorem checked110 : adaptiveCoverCheck 1 cell110 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell110 (by gerver_kernel_decide)

private theorem checked111 : adaptiveCoverCheck 1 cell111 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell111 (by gerver_kernel_decide)

private theorem checked112 : adaptiveCoverCheck 1 cell112 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell112 (by gerver_kernel_decide)

private theorem checked113 : adaptiveCoverCheck 1 cell113 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell113 (by gerver_kernel_decide)

private theorem checked130 : adaptiveCoverCheck 1 cell130 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell130 (by gerver_kernel_decide)

private theorem checked131 : adaptiveCoverCheck 1 cell131 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell131 (by gerver_kernel_decide)

private theorem checked132 : adaptiveCoverCheck 1 cell132 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell132 (by gerver_kernel_decide)

private theorem checked133 : adaptiveCoverCheck 1 cell133 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell133 (by gerver_kernel_decide)

private theorem checked300 : adaptiveCoverCheck 1 cell300 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell300 (by gerver_kernel_decide)

private theorem checked301 : adaptiveCoverCheck 1 cell301 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell301 (by gerver_kernel_decide)

private theorem checked302 : adaptiveCoverCheck 1 cell302 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell302 (by gerver_kernel_decide)

private theorem checked303 : adaptiveCoverCheck 1 cell303 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell303 (by gerver_kernel_decide)

private theorem checked310 : adaptiveCoverCheck 1 cell310 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell310 (by gerver_kernel_decide)

private theorem checked311 : adaptiveCoverCheck 1 cell311 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell311 (by gerver_kernel_decide)

private theorem checked312 : adaptiveCoverCheck 1 cell312 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell312 (by gerver_kernel_decide)

private theorem checked313 : adaptiveCoverCheck 1 cell313 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell313 (by gerver_kernel_decide)

private theorem checked320 : adaptiveCoverCheck 1 cell320 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell320 (by gerver_kernel_decide)

private theorem checked321 : adaptiveCoverCheck 1 cell321 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell321 (by gerver_kernel_decide)

private theorem checked322 : adaptiveCoverCheck 1 cell322 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell322 (by gerver_kernel_decide)

private theorem checked323 : adaptiveCoverCheck 1 cell323 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell323 (by gerver_kernel_decide)

private theorem checked330 : adaptiveCoverCheck 1 cell330 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell330 (by gerver_kernel_decide)

private theorem checked331 : adaptiveCoverCheck 1 cell331 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell331 (by gerver_kernel_decide)

private theorem checked332 : adaptiveCoverCheck 1 cell332 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell332 (by gerver_kernel_decide)

private theorem checked333 : adaptiveCoverCheck 1 cell333 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell333 (by gerver_kernel_decide)

private theorem checked00 : adaptiveCoverCheck 2 cell00 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell00 (by gerver_kernel_decide)

private theorem checked01 : adaptiveCoverCheck 2 cell01 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell01 (by gerver_kernel_decide)

private theorem checked02 : adaptiveCoverCheck 2 cell02 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell02 (by gerver_kernel_decide)

private theorem checked03 : adaptiveCoverCheck 2 cell03 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell03 (by gerver_kernel_decide)

private theorem checked10 : adaptiveCoverCheck 2 cell10 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell10 (by gerver_kernel_decide)

private theorem checked11 : adaptiveCoverCheck 2 cell11 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell11
    checked110 checked111 checked112 checked113

private theorem checked12 : adaptiveCoverCheck 2 cell12 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell12 (by gerver_kernel_decide)

private theorem checked13 : adaptiveCoverCheck 2 cell13 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell13
    checked130 checked131 checked132 checked133

private theorem checked20 : adaptiveCoverCheck 2 cell20 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell20 (by gerver_kernel_decide)

private theorem checked21 : adaptiveCoverCheck 2 cell21 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell21 (by gerver_kernel_decide)

private theorem checked22 : adaptiveCoverCheck 2 cell22 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell22 (by gerver_kernel_decide)

private theorem checked23 : adaptiveCoverCheck 2 cell23 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell23 (by gerver_kernel_decide)

private theorem checked30 : adaptiveCoverCheck 2 cell30 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell30
    checked300 checked301 checked302 checked303

private theorem checked31 : adaptiveCoverCheck 2 cell31 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell31
    checked310 checked311 checked312 checked313

private theorem checked32 : adaptiveCoverCheck 2 cell32 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell32
    checked320 checked321 checked322 checked323

private theorem checked33 : adaptiveCoverCheck 2 cell33 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell33
    checked330 checked331 checked332 checked333

private theorem checked0 : adaptiveCoverCheck 3 cell0 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell0
    checked00 checked01 checked02 checked03

private theorem checked1 : adaptiveCoverCheck 3 cell1 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell1
    checked10 checked11 checked12 checked13

private theorem checked2 : adaptiveCoverCheck 3 cell2 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell2
    checked20 checked21 checked22 checked23

private theorem checked3 : adaptiveCoverCheck 3 cell3 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell3
    checked30 checked31 checked32 checked33

private theorem checkedRoot : adaptiveCoverCheck 4 cellRoot = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cellRoot
    checked0 checked1 checked2 checked3

end CoverCertificate2781da35b5

theorem e24KC2PhiBelowLeaf33233_c2_c2_c3_c0_c2 :
    adaptiveCoverCheck 4 (childHL (childLL phiBelowCell33233223)) = true := by
  exact CoverCertificate2781da35b5.checkedRoot

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below Leaf33233_c2_c2_c3_c0_c3_4_00407
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCells65a3665007
namespace CoverCertificate7c9b16d986

private theorem checked000 : adaptiveCoverCheck 1 cell000 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell000 (by gerver_kernel_decide)

private theorem checked001 : adaptiveCoverCheck 1 cell001 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell001 (by gerver_kernel_decide)

private theorem checked002 : adaptiveCoverCheck 1 cell002 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell002 (by gerver_kernel_decide)

private theorem checked003 : adaptiveCoverCheck 1 cell003 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell003 (by gerver_kernel_decide)

private theorem checked010 : adaptiveCoverCheck 1 cell010 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell010 (by gerver_kernel_decide)

private theorem checked011 : adaptiveCoverCheck 1 cell011 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell011 (by gerver_kernel_decide)

private theorem checked012 : adaptiveCoverCheck 1 cell012 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell012 (by gerver_kernel_decide)

private theorem checked013 : adaptiveCoverCheck 1 cell013 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell013 (by gerver_kernel_decide)

private theorem checked020 : adaptiveCoverCheck 1 cell020 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell020 (by gerver_kernel_decide)

private theorem checked021 : adaptiveCoverCheck 1 cell021 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell021 (by gerver_kernel_decide)

private theorem checked022 : adaptiveCoverCheck 1 cell022 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell022 (by gerver_kernel_decide)

private theorem checked023 : adaptiveCoverCheck 1 cell023 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell023 (by gerver_kernel_decide)

private theorem checked030 : adaptiveCoverCheck 1 cell030 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell030 (by gerver_kernel_decide)

private theorem checked031 : adaptiveCoverCheck 1 cell031 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell031 (by gerver_kernel_decide)

private theorem checked032 : adaptiveCoverCheck 1 cell032 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell032 (by gerver_kernel_decide)

private theorem checked033 : adaptiveCoverCheck 1 cell033 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell033 (by gerver_kernel_decide)

private theorem checked100 : adaptiveCoverCheck 1 cell100 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell100 (by gerver_kernel_decide)

private theorem checked101 : adaptiveCoverCheck 1 cell101 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell101 (by gerver_kernel_decide)

private theorem checked102 : adaptiveCoverCheck 1 cell102 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell102 (by gerver_kernel_decide)

private theorem checked103 : adaptiveCoverCheck 1 cell103 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell103 (by gerver_kernel_decide)

private theorem checked120 : adaptiveCoverCheck 1 cell120 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell120 (by gerver_kernel_decide)

private theorem checked121 : adaptiveCoverCheck 1 cell121 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell121 (by gerver_kernel_decide)

private theorem checked122 : adaptiveCoverCheck 1 cell122 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell122 (by gerver_kernel_decide)

private theorem checked123 : adaptiveCoverCheck 1 cell123 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell123 (by gerver_kernel_decide)

private theorem checked200 : adaptiveCoverCheck 1 cell200 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell200 (by gerver_kernel_decide)

private theorem checked201 : adaptiveCoverCheck 1 cell201 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell201 (by gerver_kernel_decide)

private theorem checked202 : adaptiveCoverCheck 1 cell202 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell202 (by gerver_kernel_decide)

private theorem checked203 : adaptiveCoverCheck 1 cell203 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell203 (by gerver_kernel_decide)

private theorem checked210 : adaptiveCoverCheck 1 cell210 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell210 (by gerver_kernel_decide)

private theorem checked211 : adaptiveCoverCheck 1 cell211 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell211 (by gerver_kernel_decide)

private theorem checked212 : adaptiveCoverCheck 1 cell212 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell212 (by gerver_kernel_decide)

private theorem checked213 : adaptiveCoverCheck 1 cell213 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell213 (by gerver_kernel_decide)

private theorem checked220 : adaptiveCoverCheck 1 cell220 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell220 (by gerver_kernel_decide)

private theorem checked221 : adaptiveCoverCheck 1 cell221 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell221 (by gerver_kernel_decide)

private theorem checked222 : adaptiveCoverCheck 1 cell222 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell222 (by gerver_kernel_decide)

private theorem checked223 : adaptiveCoverCheck 1 cell223 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell223 (by gerver_kernel_decide)

private theorem checked230 : adaptiveCoverCheck 1 cell230 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell230 (by gerver_kernel_decide)

private theorem checked231 : adaptiveCoverCheck 1 cell231 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell231 (by gerver_kernel_decide)

private theorem checked232 : adaptiveCoverCheck 1 cell232 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell232 (by gerver_kernel_decide)

private theorem checked233 : adaptiveCoverCheck 1 cell233 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell233 (by gerver_kernel_decide)

private theorem checked300 : adaptiveCoverCheck 1 cell300 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell300 (by gerver_kernel_decide)

private theorem checked301 : adaptiveCoverCheck 1 cell301 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell301 (by gerver_kernel_decide)

private theorem checked302 : adaptiveCoverCheck 1 cell302 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell302 (by gerver_kernel_decide)

private theorem checked303 : adaptiveCoverCheck 1 cell303 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell303 (by gerver_kernel_decide)

private theorem checked310 : adaptiveCoverCheck 1 cell310 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell310 (by gerver_kernel_decide)

private theorem checked311 : adaptiveCoverCheck 1 cell311 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell311 (by gerver_kernel_decide)

private theorem checked312 : adaptiveCoverCheck 1 cell312 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell312 (by gerver_kernel_decide)

private theorem checked313 : adaptiveCoverCheck 1 cell313 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell313 (by gerver_kernel_decide)

private theorem checked320 : adaptiveCoverCheck 1 cell320 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell320 (by gerver_kernel_decide)

private theorem checked321 : adaptiveCoverCheck 1 cell321 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell321 (by gerver_kernel_decide)

private theorem checked322 : adaptiveCoverCheck 1 cell322 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell322 (by gerver_kernel_decide)

private theorem checked323 : adaptiveCoverCheck 1 cell323 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell323 (by gerver_kernel_decide)

private theorem checked330 : adaptiveCoverCheck 1 cell330 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell330 (by gerver_kernel_decide)

private theorem checked331 : adaptiveCoverCheck 1 cell331 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell331 (by gerver_kernel_decide)

private theorem checked332 : adaptiveCoverCheck 1 cell332 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell332 (by gerver_kernel_decide)

private theorem checked333 : adaptiveCoverCheck 1 cell333 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell333 (by gerver_kernel_decide)

private theorem checked00 : adaptiveCoverCheck 2 cell00 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell00
    checked000 checked001 checked002 checked003

private theorem checked01 : adaptiveCoverCheck 2 cell01 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell01
    checked010 checked011 checked012 checked013

private theorem checked02 : adaptiveCoverCheck 2 cell02 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell02
    checked020 checked021 checked022 checked023

private theorem checked03 : adaptiveCoverCheck 2 cell03 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell03
    checked030 checked031 checked032 checked033

private theorem checked10 : adaptiveCoverCheck 2 cell10 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell10
    checked100 checked101 checked102 checked103

private theorem checked11 : adaptiveCoverCheck 2 cell11 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell11 (by gerver_kernel_decide)

private theorem checked12 : adaptiveCoverCheck 2 cell12 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell12
    checked120 checked121 checked122 checked123

private theorem checked13 : adaptiveCoverCheck 2 cell13 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell13 (by gerver_kernel_decide)

private theorem checked20 : adaptiveCoverCheck 2 cell20 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell20
    checked200 checked201 checked202 checked203

private theorem checked21 : adaptiveCoverCheck 2 cell21 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell21
    checked210 checked211 checked212 checked213

private theorem checked22 : adaptiveCoverCheck 2 cell22 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell22
    checked220 checked221 checked222 checked223

private theorem checked23 : adaptiveCoverCheck 2 cell23 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell23
    checked230 checked231 checked232 checked233

private theorem checked30 : adaptiveCoverCheck 2 cell30 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell30
    checked300 checked301 checked302 checked303

private theorem checked31 : adaptiveCoverCheck 2 cell31 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell31
    checked310 checked311 checked312 checked313

private theorem checked32 : adaptiveCoverCheck 2 cell32 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell32
    checked320 checked321 checked322 checked323

private theorem checked33 : adaptiveCoverCheck 2 cell33 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell33
    checked330 checked331 checked332 checked333

private theorem checked0 : adaptiveCoverCheck 3 cell0 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell0
    checked00 checked01 checked02 checked03

private theorem checked1 : adaptiveCoverCheck 3 cell1 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell1
    checked10 checked11 checked12 checked13

private theorem checked2 : adaptiveCoverCheck 3 cell2 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell2
    checked20 checked21 checked22 checked23

private theorem checked3 : adaptiveCoverCheck 3 cell3 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell3
    checked30 checked31 checked32 checked33

private theorem checkedRoot : adaptiveCoverCheck 4 cellRoot = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cellRoot
    checked0 checked1 checked2 checked3

end CoverCertificate7c9b16d986

theorem e24KC2PhiBelowLeaf33233_c2_c2_c3_c0_c3 :
    adaptiveCoverCheck 4 (childHH (childLL phiBelowCell33233223)) = true := by
  exact CoverCertificate7c9b16d986.checkedRoot

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below Leaf33233_c2_c2_c3_c1_5_00409
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCells45a72ee869
namespace CoverCertificate7a97434462

private theorem checked2220 : adaptiveCoverCheck 1 cell2220 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell2220 (by gerver_kernel_decide)

private theorem checked2221 : adaptiveCoverCheck 1 cell2221 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell2221 (by gerver_kernel_decide)

private theorem checked2222 : adaptiveCoverCheck 1 cell2222 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell2222 (by gerver_kernel_decide)

private theorem checked2223 : adaptiveCoverCheck 1 cell2223 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell2223 (by gerver_kernel_decide)

private theorem checked000 : adaptiveCoverCheck 2 cell000 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell000 (by gerver_kernel_decide)

private theorem checked001 : adaptiveCoverCheck 2 cell001 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell001 (by gerver_kernel_decide)

private theorem checked002 : adaptiveCoverCheck 2 cell002 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell002 (by gerver_kernel_decide)

private theorem checked003 : adaptiveCoverCheck 2 cell003 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell003 (by gerver_kernel_decide)

private theorem checked010 : adaptiveCoverCheck 2 cell010 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell010 (by gerver_kernel_decide)

private theorem checked011 : adaptiveCoverCheck 2 cell011 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell011 (by gerver_kernel_decide)

private theorem checked012 : adaptiveCoverCheck 2 cell012 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell012 (by gerver_kernel_decide)

private theorem checked013 : adaptiveCoverCheck 2 cell013 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell013 (by gerver_kernel_decide)

private theorem checked020 : adaptiveCoverCheck 2 cell020 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell020 (by gerver_kernel_decide)

private theorem checked021 : adaptiveCoverCheck 2 cell021 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell021 (by gerver_kernel_decide)

private theorem checked022 : adaptiveCoverCheck 2 cell022 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell022 (by gerver_kernel_decide)

private theorem checked023 : adaptiveCoverCheck 2 cell023 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell023 (by gerver_kernel_decide)

private theorem checked030 : adaptiveCoverCheck 2 cell030 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell030 (by gerver_kernel_decide)

private theorem checked031 : adaptiveCoverCheck 2 cell031 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell031 (by gerver_kernel_decide)

private theorem checked032 : adaptiveCoverCheck 2 cell032 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell032 (by gerver_kernel_decide)

private theorem checked033 : adaptiveCoverCheck 2 cell033 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell033 (by gerver_kernel_decide)

private theorem checked120 : adaptiveCoverCheck 2 cell120 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell120 (by gerver_kernel_decide)

private theorem checked121 : adaptiveCoverCheck 2 cell121 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell121 (by gerver_kernel_decide)

private theorem checked122 : adaptiveCoverCheck 2 cell122 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell122 (by gerver_kernel_decide)

private theorem checked123 : adaptiveCoverCheck 2 cell123 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell123 (by gerver_kernel_decide)

private theorem checked200 : adaptiveCoverCheck 2 cell200 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell200 (by gerver_kernel_decide)

private theorem checked201 : adaptiveCoverCheck 2 cell201 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell201 (by gerver_kernel_decide)

private theorem checked202 : adaptiveCoverCheck 2 cell202 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell202 (by gerver_kernel_decide)

private theorem checked203 : adaptiveCoverCheck 2 cell203 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell203 (by gerver_kernel_decide)

private theorem checked210 : adaptiveCoverCheck 2 cell210 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell210 (by gerver_kernel_decide)

private theorem checked211 : adaptiveCoverCheck 2 cell211 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell211 (by gerver_kernel_decide)

private theorem checked212 : adaptiveCoverCheck 2 cell212 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell212 (by gerver_kernel_decide)

private theorem checked213 : adaptiveCoverCheck 2 cell213 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell213 (by gerver_kernel_decide)

private theorem checked220 : adaptiveCoverCheck 2 cell220 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell220 (by gerver_kernel_decide)

private theorem checked221 : adaptiveCoverCheck 2 cell221 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell221 (by gerver_kernel_decide)

private theorem checked222 : adaptiveCoverCheck 2 cell222 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell222
    checked2220 checked2221 checked2222 checked2223

private theorem checked223 : adaptiveCoverCheck 2 cell223 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell223 (by gerver_kernel_decide)

private theorem checked230 : adaptiveCoverCheck 2 cell230 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell230 (by gerver_kernel_decide)

private theorem checked231 : adaptiveCoverCheck 2 cell231 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell231 (by gerver_kernel_decide)

private theorem checked232 : adaptiveCoverCheck 2 cell232 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell232 (by gerver_kernel_decide)

private theorem checked233 : adaptiveCoverCheck 2 cell233 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell233 (by gerver_kernel_decide)

private theorem checked300 : adaptiveCoverCheck 2 cell300 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell300 (by gerver_kernel_decide)

private theorem checked301 : adaptiveCoverCheck 2 cell301 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell301 (by gerver_kernel_decide)

private theorem checked302 : adaptiveCoverCheck 2 cell302 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell302 (by gerver_kernel_decide)

private theorem checked303 : adaptiveCoverCheck 2 cell303 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell303 (by gerver_kernel_decide)

private theorem checked320 : adaptiveCoverCheck 2 cell320 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell320 (by gerver_kernel_decide)

private theorem checked321 : adaptiveCoverCheck 2 cell321 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell321 (by gerver_kernel_decide)

private theorem checked322 : adaptiveCoverCheck 2 cell322 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell322 (by gerver_kernel_decide)

private theorem checked323 : adaptiveCoverCheck 2 cell323 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell323 (by gerver_kernel_decide)

private theorem checked330 : adaptiveCoverCheck 2 cell330 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell330 (by gerver_kernel_decide)

private theorem checked331 : adaptiveCoverCheck 2 cell331 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell331 (by gerver_kernel_decide)

private theorem checked332 : adaptiveCoverCheck 2 cell332 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell332 (by gerver_kernel_decide)

private theorem checked333 : adaptiveCoverCheck 2 cell333 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell333 (by gerver_kernel_decide)

private theorem checked00 : adaptiveCoverCheck 3 cell00 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell00
    checked000 checked001 checked002 checked003

private theorem checked01 : adaptiveCoverCheck 3 cell01 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell01
    checked010 checked011 checked012 checked013

private theorem checked02 : adaptiveCoverCheck 3 cell02 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell02
    checked020 checked021 checked022 checked023

private theorem checked03 : adaptiveCoverCheck 3 cell03 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell03
    checked030 checked031 checked032 checked033

private theorem checked10 : adaptiveCoverCheck 3 cell10 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell10 (by gerver_kernel_decide)

private theorem checked11 : adaptiveCoverCheck 3 cell11 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell11 (by gerver_kernel_decide)

private theorem checked12 : adaptiveCoverCheck 3 cell12 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell12
    checked120 checked121 checked122 checked123

private theorem checked13 : adaptiveCoverCheck 3 cell13 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell13 (by gerver_kernel_decide)

private theorem checked20 : adaptiveCoverCheck 3 cell20 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell20
    checked200 checked201 checked202 checked203

private theorem checked21 : adaptiveCoverCheck 3 cell21 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell21
    checked210 checked211 checked212 checked213

private theorem checked22 : adaptiveCoverCheck 3 cell22 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell22
    checked220 checked221 checked222 checked223

private theorem checked23 : adaptiveCoverCheck 3 cell23 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell23
    checked230 checked231 checked232 checked233

private theorem checked30 : adaptiveCoverCheck 3 cell30 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell30
    checked300 checked301 checked302 checked303

private theorem checked31 : adaptiveCoverCheck 3 cell31 = true :=
  adaptiveCoverCheck_true_of_rejected 3 cell31 (by gerver_kernel_decide)

private theorem checked32 : adaptiveCoverCheck 3 cell32 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell32
    checked320 checked321 checked322 checked323

private theorem checked33 : adaptiveCoverCheck 3 cell33 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell33
    checked330 checked331 checked332 checked333

private theorem checked0 : adaptiveCoverCheck 4 cell0 = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cell0
    checked00 checked01 checked02 checked03

private theorem checked1 : adaptiveCoverCheck 4 cell1 = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cell1
    checked10 checked11 checked12 checked13

private theorem checked2 : adaptiveCoverCheck 4 cell2 = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cell2
    checked20 checked21 checked22 checked23

private theorem checked3 : adaptiveCoverCheck 4 cell3 = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cell3
    checked30 checked31 checked32 checked33

private theorem checkedRoot : adaptiveCoverCheck 5 cellRoot = true := by
  exact adaptiveCoverCheck_succ_of_children 4 cellRoot
    checked0 checked1 checked2 checked3

end CoverCertificate7a97434462

theorem e24KC2PhiBelowLeaf33233_c2_c2_c3_c1 :
    adaptiveCoverCheck 5 (childLH phiBelowCell33233223) = true := by
  exact CoverCertificate7a97434462.checkedRoot

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below Leaf33233_c2_c2_c3_c2_c0_4_00411
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCells3d2f3b2d12
namespace CoverCertificate993722881e

private theorem checked100 : adaptiveCoverCheck 1 cell100 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell100 (by gerver_kernel_decide)

private theorem checked101 : adaptiveCoverCheck 1 cell101 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell101 (by gerver_kernel_decide)

private theorem checked102 : adaptiveCoverCheck 1 cell102 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell102 (by gerver_kernel_decide)

private theorem checked103 : adaptiveCoverCheck 1 cell103 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell103 (by gerver_kernel_decide)

private theorem checked110 : adaptiveCoverCheck 1 cell110 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell110 (by gerver_kernel_decide)

private theorem checked111 : adaptiveCoverCheck 1 cell111 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell111 (by gerver_kernel_decide)

private theorem checked112 : adaptiveCoverCheck 1 cell112 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell112 (by gerver_kernel_decide)

private theorem checked113 : adaptiveCoverCheck 1 cell113 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell113 (by gerver_kernel_decide)

private theorem checked120 : adaptiveCoverCheck 1 cell120 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell120 (by gerver_kernel_decide)

private theorem checked121 : adaptiveCoverCheck 1 cell121 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell121 (by gerver_kernel_decide)

private theorem checked122 : adaptiveCoverCheck 1 cell122 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell122 (by gerver_kernel_decide)

private theorem checked123 : adaptiveCoverCheck 1 cell123 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell123 (by gerver_kernel_decide)

private theorem checked130 : adaptiveCoverCheck 1 cell130 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell130 (by gerver_kernel_decide)

private theorem checked131 : adaptiveCoverCheck 1 cell131 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell131 (by gerver_kernel_decide)

private theorem checked132 : adaptiveCoverCheck 1 cell132 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell132 (by gerver_kernel_decide)

private theorem checked133 : adaptiveCoverCheck 1 cell133 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell133 (by gerver_kernel_decide)

private theorem checked300 : adaptiveCoverCheck 1 cell300 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell300 (by gerver_kernel_decide)

private theorem checked301 : adaptiveCoverCheck 1 cell301 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell301 (by gerver_kernel_decide)

private theorem checked302 : adaptiveCoverCheck 1 cell302 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell302 (by gerver_kernel_decide)

private theorem checked303 : adaptiveCoverCheck 1 cell303 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell303 (by gerver_kernel_decide)

private theorem checked310 : adaptiveCoverCheck 1 cell310 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell310 (by gerver_kernel_decide)

private theorem checked311 : adaptiveCoverCheck 1 cell311 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell311 (by gerver_kernel_decide)

private theorem checked312 : adaptiveCoverCheck 1 cell312 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell312 (by gerver_kernel_decide)

private theorem checked313 : adaptiveCoverCheck 1 cell313 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell313 (by gerver_kernel_decide)

private theorem checked320 : adaptiveCoverCheck 1 cell320 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell320 (by gerver_kernel_decide)

private theorem checked321 : adaptiveCoverCheck 1 cell321 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell321 (by gerver_kernel_decide)

private theorem checked322 : adaptiveCoverCheck 1 cell322 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell322 (by gerver_kernel_decide)

private theorem checked323 : adaptiveCoverCheck 1 cell323 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell323 (by gerver_kernel_decide)

private theorem checked330 : adaptiveCoverCheck 1 cell330 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell330 (by gerver_kernel_decide)

private theorem checked331 : adaptiveCoverCheck 1 cell331 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell331 (by gerver_kernel_decide)

private theorem checked332 : adaptiveCoverCheck 1 cell332 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell332 (by gerver_kernel_decide)

private theorem checked333 : adaptiveCoverCheck 1 cell333 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell333 (by gerver_kernel_decide)

private theorem checked00 : adaptiveCoverCheck 2 cell00 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell00 (by gerver_kernel_decide)

private theorem checked01 : adaptiveCoverCheck 2 cell01 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell01 (by gerver_kernel_decide)

private theorem checked02 : adaptiveCoverCheck 2 cell02 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell02 (by gerver_kernel_decide)

private theorem checked03 : adaptiveCoverCheck 2 cell03 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell03 (by gerver_kernel_decide)

private theorem checked10 : adaptiveCoverCheck 2 cell10 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell10
    checked100 checked101 checked102 checked103

private theorem checked11 : adaptiveCoverCheck 2 cell11 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell11
    checked110 checked111 checked112 checked113

private theorem checked12 : adaptiveCoverCheck 2 cell12 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell12
    checked120 checked121 checked122 checked123

private theorem checked13 : adaptiveCoverCheck 2 cell13 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell13
    checked130 checked131 checked132 checked133

private theorem checked20 : adaptiveCoverCheck 2 cell20 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell20 (by gerver_kernel_decide)

private theorem checked21 : adaptiveCoverCheck 2 cell21 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell21 (by gerver_kernel_decide)

private theorem checked22 : adaptiveCoverCheck 2 cell22 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell22 (by gerver_kernel_decide)

private theorem checked23 : adaptiveCoverCheck 2 cell23 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell23 (by gerver_kernel_decide)

private theorem checked30 : adaptiveCoverCheck 2 cell30 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell30
    checked300 checked301 checked302 checked303

private theorem checked31 : adaptiveCoverCheck 2 cell31 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell31
    checked310 checked311 checked312 checked313

private theorem checked32 : adaptiveCoverCheck 2 cell32 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell32
    checked320 checked321 checked322 checked323

private theorem checked33 : adaptiveCoverCheck 2 cell33 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell33
    checked330 checked331 checked332 checked333

private theorem checked0 : adaptiveCoverCheck 3 cell0 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell0
    checked00 checked01 checked02 checked03

private theorem checked1 : adaptiveCoverCheck 3 cell1 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell1
    checked10 checked11 checked12 checked13

private theorem checked2 : adaptiveCoverCheck 3 cell2 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell2
    checked20 checked21 checked22 checked23

private theorem checked3 : adaptiveCoverCheck 3 cell3 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell3
    checked30 checked31 checked32 checked33

private theorem checkedRoot : adaptiveCoverCheck 4 cellRoot = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cellRoot
    checked0 checked1 checked2 checked3

end CoverCertificate993722881e

theorem e24KC2PhiBelowLeaf33233_c2_c2_c3_c2_c0 :
    adaptiveCoverCheck 4 (childLL (childHL phiBelowCell33233223)) = true := by
  exact CoverCertificate993722881e.checkedRoot

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below
Leaf33233_c2_c2_c3_c2_c1_c0_3_00413
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCellsce18f6e886
namespace CoverCertificate8f03b44673

private theorem checked00 : adaptiveCoverCheck 1 cell00 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell00 (by gerver_kernel_decide)

private theorem checked01 : adaptiveCoverCheck 1 cell01 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell01 (by gerver_kernel_decide)

private theorem checked02 : adaptiveCoverCheck 1 cell02 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell02 (by gerver_kernel_decide)

private theorem checked03 : adaptiveCoverCheck 1 cell03 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell03 (by gerver_kernel_decide)

private theorem checked10 : adaptiveCoverCheck 1 cell10 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell10 (by gerver_kernel_decide)

private theorem checked11 : adaptiveCoverCheck 1 cell11 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell11 (by gerver_kernel_decide)

private theorem checked12 : adaptiveCoverCheck 1 cell12 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell12 (by gerver_kernel_decide)

private theorem checked13 : adaptiveCoverCheck 1 cell13 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell13 (by gerver_kernel_decide)

private theorem checked20 : adaptiveCoverCheck 1 cell20 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell20 (by gerver_kernel_decide)

private theorem checked21 : adaptiveCoverCheck 1 cell21 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell21 (by gerver_kernel_decide)

private theorem checked22 : adaptiveCoverCheck 1 cell22 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell22 (by gerver_kernel_decide)

private theorem checked23 : adaptiveCoverCheck 1 cell23 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell23 (by gerver_kernel_decide)

private theorem checked30 : adaptiveCoverCheck 1 cell30 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell30 (by gerver_kernel_decide)

private theorem checked31 : adaptiveCoverCheck 1 cell31 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell31 (by gerver_kernel_decide)

private theorem checked32 : adaptiveCoverCheck 1 cell32 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell32 (by gerver_kernel_decide)

private theorem checked33 : adaptiveCoverCheck 1 cell33 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell33 (by gerver_kernel_decide)

private theorem checked0 : adaptiveCoverCheck 2 cell0 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell0
    checked00 checked01 checked02 checked03

private theorem checked1 : adaptiveCoverCheck 2 cell1 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell1
    checked10 checked11 checked12 checked13

private theorem checked2 : adaptiveCoverCheck 2 cell2 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell2
    checked20 checked21 checked22 checked23

private theorem checked3 : adaptiveCoverCheck 2 cell3 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell3
    checked30 checked31 checked32 checked33

private theorem checkedRoot : adaptiveCoverCheck 3 cellRoot = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cellRoot
    checked0 checked1 checked2 checked3

end CoverCertificate8f03b44673

theorem e24KC2PhiBelowLeaf33233_c2_c2_c3_c2_c1_c0 :
    adaptiveCoverCheck 3 (childLL (childLH (childHL phiBelowCell33233223))) = true := by
  exact CoverCertificate8f03b44673.checkedRoot

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below
Leaf33233_c2_c2_c3_c2_c1_c1_3_00414
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCellsb5cebfd5b6
namespace CoverCertificatefffe180fcd

private theorem checked00 : adaptiveCoverCheck 1 cell00 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell00 (by gerver_kernel_decide)

private theorem checked01 : adaptiveCoverCheck 1 cell01 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell01 (by gerver_kernel_decide)

private theorem checked02 : adaptiveCoverCheck 1 cell02 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell02 (by gerver_kernel_decide)

private theorem checked03 : adaptiveCoverCheck 1 cell03 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell03 (by gerver_kernel_decide)

private theorem checked10 : adaptiveCoverCheck 1 cell10 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell10 (by gerver_kernel_decide)

private theorem checked11 : adaptiveCoverCheck 1 cell11 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell11 (by gerver_kernel_decide)

private theorem checked12 : adaptiveCoverCheck 1 cell12 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell12 (by gerver_kernel_decide)

private theorem checked13 : adaptiveCoverCheck 1 cell13 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell13 (by gerver_kernel_decide)

private theorem checked20 : adaptiveCoverCheck 1 cell20 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell20 (by gerver_kernel_decide)

private theorem checked21 : adaptiveCoverCheck 1 cell21 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell21 (by gerver_kernel_decide)

private theorem checked22 : adaptiveCoverCheck 1 cell22 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell22 (by gerver_kernel_decide)

private theorem checked23 : adaptiveCoverCheck 1 cell23 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell23 (by gerver_kernel_decide)

private theorem checked30 : adaptiveCoverCheck 1 cell30 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell30 (by gerver_kernel_decide)

private theorem checked31 : adaptiveCoverCheck 1 cell31 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell31 (by gerver_kernel_decide)

private theorem checked32 : adaptiveCoverCheck 1 cell32 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell32 (by gerver_kernel_decide)

private theorem checked33 : adaptiveCoverCheck 1 cell33 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell33 (by gerver_kernel_decide)

private theorem checked0 : adaptiveCoverCheck 2 cell0 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell0
    checked00 checked01 checked02 checked03

private theorem checked1 : adaptiveCoverCheck 2 cell1 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell1
    checked10 checked11 checked12 checked13

private theorem checked2 : adaptiveCoverCheck 2 cell2 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell2
    checked20 checked21 checked22 checked23

private theorem checked3 : adaptiveCoverCheck 2 cell3 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell3
    checked30 checked31 checked32 checked33

private theorem checkedRoot : adaptiveCoverCheck 3 cellRoot = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cellRoot
    checked0 checked1 checked2 checked3

end CoverCertificatefffe180fcd

theorem e24KC2PhiBelowLeaf33233_c2_c2_c3_c2_c1_c1 :
    adaptiveCoverCheck 3 (childLH (childLH (childHL phiBelowCell33233223))) = true := by
  exact CoverCertificatefffe180fcd.checkedRoot

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below
Leaf33233_c2_c2_c3_c2_c1_c2_c0_c0_1_00417
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCells2aad13d936
theorem e24KC2PhiBelowLeaf33233_c2_c2_c3_c2_c1_c2_c0_c0 :
    adaptiveCoverCheck 1 (childLL phiBelowCell332332232120) = true := by
  gerver_kernel_decide

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below
Leaf33233_c2_c2_c3_c2_c1_c2_c0_c1_1_00418
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCells6a90bc785d
theorem e24KC2PhiBelowLeaf33233_c2_c2_c3_c2_c1_c2_c0_c1 :
    adaptiveCoverCheck 1 (childLH phiBelowCell332332232120) = true := by
  gerver_kernel_decide

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below
Leaf33233_c2_c2_c3_c2_c1_c2_c0_c2_1_00419
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCellsdb781a1ec8
theorem e24KC2PhiBelowLeaf33233_c2_c2_c3_c2_c1_c2_c0_c2 :
    adaptiveCoverCheck 1 (childHL phiBelowCell332332232120) = true := by
  gerver_kernel_decide

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below
Leaf33233_c2_c2_c3_c2_c1_c2_c0_c3_1_00420
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCells1cfc9442b0
theorem e24KC2PhiBelowLeaf33233_c2_c2_c3_c2_c1_c2_c0_c3 :
    adaptiveCoverCheck 1 (childHH phiBelowCell332332232120) = true := by
  gerver_kernel_decide

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below
Leaf33233_c2_c2_c3_c2_c1_c2_c1_2_00422
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCells2dfa44feb0
namespace CoverCertificated2a9415b82

private theorem checked0 : adaptiveCoverCheck 1 cell0 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell0 (by gerver_kernel_decide)

private theorem checked1 : adaptiveCoverCheck 1 cell1 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell1 (by gerver_kernel_decide)

private theorem checked2 : adaptiveCoverCheck 1 cell2 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell2 (by gerver_kernel_decide)

private theorem checked3 : adaptiveCoverCheck 1 cell3 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell3 (by gerver_kernel_decide)

private theorem checkedRoot : adaptiveCoverCheck 2 cellRoot = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cellRoot
    checked0 checked1 checked2 checked3

end CoverCertificated2a9415b82

theorem e24KC2PhiBelowLeaf33233_c2_c2_c3_c2_c1_c2_c1 :
    adaptiveCoverCheck 2 phiBelowCell332332232121 = true := by
  exact CoverCertificated2a9415b82.checkedRoot

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below
Leaf33233_c2_c2_c3_c2_c1_c2_c2_2_00423
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCells0c5519e954
namespace CoverCertificatef93658a45e

private theorem checked0 : adaptiveCoverCheck 1 cell0 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell0 (by gerver_kernel_decide)

private theorem checked1 : adaptiveCoverCheck 1 cell1 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell1 (by gerver_kernel_decide)

private theorem checked2 : adaptiveCoverCheck 1 cell2 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell2 (by gerver_kernel_decide)

private theorem checked3 : adaptiveCoverCheck 1 cell3 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell3 (by gerver_kernel_decide)

private theorem checkedRoot : adaptiveCoverCheck 2 cellRoot = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cellRoot
    checked0 checked1 checked2 checked3

end CoverCertificatef93658a45e

theorem e24KC2PhiBelowLeaf33233_c2_c2_c3_c2_c1_c2_c2 :
    adaptiveCoverCheck 2 phiBelowCell332332232122 = true := by
  exact CoverCertificatef93658a45e.checkedRoot

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below
Leaf33233_c2_c2_c3_c2_c1_c2_c3_2_00424
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCells06dff71a35
namespace CoverCertificate3d3c2d6223

private theorem checked0 : adaptiveCoverCheck 1 cell0 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell0 (by gerver_kernel_decide)

private theorem checked1 : adaptiveCoverCheck 1 cell1 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell1 (by gerver_kernel_decide)

private theorem checked2 : adaptiveCoverCheck 1 cell2 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell2 (by gerver_kernel_decide)

private theorem checked3 : adaptiveCoverCheck 1 cell3 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell3 (by gerver_kernel_decide)

private theorem checkedRoot : adaptiveCoverCheck 2 cellRoot = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cellRoot
    checked0 checked1 checked2 checked3

end CoverCertificate3d3c2d6223

theorem e24KC2PhiBelowLeaf33233_c2_c2_c3_c2_c1_c2_c3 :
    adaptiveCoverCheck 2 phiBelowCell332332232123 = true := by
  exact CoverCertificate3d3c2d6223.checkedRoot

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below
Leaf33233_c2_c2_c3_c2_c1_c3_3_00426
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCells529c7df50a
namespace CoverCertificatea6d03c9687

private theorem checked00 : adaptiveCoverCheck 1 cell00 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell00 (by gerver_kernel_decide)

private theorem checked01 : adaptiveCoverCheck 1 cell01 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell01 (by gerver_kernel_decide)

private theorem checked02 : adaptiveCoverCheck 1 cell02 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell02 (by gerver_kernel_decide)

private theorem checked03 : adaptiveCoverCheck 1 cell03 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell03 (by gerver_kernel_decide)

private theorem checked10 : adaptiveCoverCheck 1 cell10 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell10 (by gerver_kernel_decide)

private theorem checked11 : adaptiveCoverCheck 1 cell11 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell11 (by gerver_kernel_decide)

private theorem checked12 : adaptiveCoverCheck 1 cell12 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell12 (by gerver_kernel_decide)

private theorem checked13 : adaptiveCoverCheck 1 cell13 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell13 (by gerver_kernel_decide)

private theorem checked20 : adaptiveCoverCheck 1 cell20 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell20 (by gerver_kernel_decide)

private theorem checked21 : adaptiveCoverCheck 1 cell21 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell21 (by gerver_kernel_decide)

private theorem checked22 : adaptiveCoverCheck 1 cell22 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell22 (by gerver_kernel_decide)

private theorem checked23 : adaptiveCoverCheck 1 cell23 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell23 (by gerver_kernel_decide)

private theorem checked30 : adaptiveCoverCheck 1 cell30 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell30 (by gerver_kernel_decide)

private theorem checked31 : adaptiveCoverCheck 1 cell31 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell31 (by gerver_kernel_decide)

private theorem checked32 : adaptiveCoverCheck 1 cell32 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell32 (by gerver_kernel_decide)

private theorem checked33 : adaptiveCoverCheck 1 cell33 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell33 (by gerver_kernel_decide)

private theorem checked0 : adaptiveCoverCheck 2 cell0 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell0
    checked00 checked01 checked02 checked03

private theorem checked1 : adaptiveCoverCheck 2 cell1 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell1
    checked10 checked11 checked12 checked13

private theorem checked2 : adaptiveCoverCheck 2 cell2 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell2
    checked20 checked21 checked22 checked23

private theorem checked3 : adaptiveCoverCheck 2 cell3 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell3
    checked30 checked31 checked32 checked33

private theorem checkedRoot : adaptiveCoverCheck 3 cellRoot = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cellRoot
    checked0 checked1 checked2 checked3

end CoverCertificatea6d03c9687

theorem e24KC2PhiBelowLeaf33233_c2_c2_c3_c2_c1_c3 :
    adaptiveCoverCheck 3 (childHH (childLH (childHL phiBelowCell33233223))) = true := by
  exact CoverCertificatea6d03c9687.checkedRoot

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below Leaf33233_c2_c2_c3_c2_c2_4_00428
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCells25a838feeb
namespace CoverCertificatefce6b2559b

private theorem checked100 : adaptiveCoverCheck 1 cell100 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell100 (by gerver_kernel_decide)

private theorem checked101 : adaptiveCoverCheck 1 cell101 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell101 (by gerver_kernel_decide)

private theorem checked102 : adaptiveCoverCheck 1 cell102 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell102 (by gerver_kernel_decide)

private theorem checked103 : adaptiveCoverCheck 1 cell103 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell103 (by gerver_kernel_decide)

private theorem checked110 : adaptiveCoverCheck 1 cell110 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell110 (by gerver_kernel_decide)

private theorem checked111 : adaptiveCoverCheck 1 cell111 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell111 (by gerver_kernel_decide)

private theorem checked112 : adaptiveCoverCheck 1 cell112 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell112 (by gerver_kernel_decide)

private theorem checked113 : adaptiveCoverCheck 1 cell113 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell113 (by gerver_kernel_decide)

private theorem checked120 : adaptiveCoverCheck 1 cell120 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell120 (by gerver_kernel_decide)

private theorem checked121 : adaptiveCoverCheck 1 cell121 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell121 (by gerver_kernel_decide)

private theorem checked122 : adaptiveCoverCheck 1 cell122 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell122 (by gerver_kernel_decide)

private theorem checked123 : adaptiveCoverCheck 1 cell123 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell123 (by gerver_kernel_decide)

private theorem checked130 : adaptiveCoverCheck 1 cell130 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell130 (by gerver_kernel_decide)

private theorem checked131 : adaptiveCoverCheck 1 cell131 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell131 (by gerver_kernel_decide)

private theorem checked132 : adaptiveCoverCheck 1 cell132 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell132 (by gerver_kernel_decide)

private theorem checked133 : adaptiveCoverCheck 1 cell133 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell133 (by gerver_kernel_decide)

private theorem checked230 : adaptiveCoverCheck 1 cell230 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell230 (by gerver_kernel_decide)

private theorem checked231 : adaptiveCoverCheck 1 cell231 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell231 (by gerver_kernel_decide)

private theorem checked232 : adaptiveCoverCheck 1 cell232 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell232 (by gerver_kernel_decide)

private theorem checked233 : adaptiveCoverCheck 1 cell233 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell233 (by gerver_kernel_decide)

private theorem checked300 : adaptiveCoverCheck 1 cell300 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell300 (by gerver_kernel_decide)

private theorem checked301 : adaptiveCoverCheck 1 cell301 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell301 (by gerver_kernel_decide)

private theorem checked302 : adaptiveCoverCheck 1 cell302 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell302 (by gerver_kernel_decide)

private theorem checked303 : adaptiveCoverCheck 1 cell303 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell303 (by gerver_kernel_decide)

private theorem checked310 : adaptiveCoverCheck 1 cell310 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell310 (by gerver_kernel_decide)

private theorem checked311 : adaptiveCoverCheck 1 cell311 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell311 (by gerver_kernel_decide)

private theorem checked312 : adaptiveCoverCheck 1 cell312 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell312 (by gerver_kernel_decide)

private theorem checked313 : adaptiveCoverCheck 1 cell313 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell313 (by gerver_kernel_decide)

private theorem checked320 : adaptiveCoverCheck 1 cell320 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell320 (by gerver_kernel_decide)

private theorem checked321 : adaptiveCoverCheck 1 cell321 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell321 (by gerver_kernel_decide)

private theorem checked322 : adaptiveCoverCheck 1 cell322 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell322 (by gerver_kernel_decide)

private theorem checked323 : adaptiveCoverCheck 1 cell323 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell323 (by gerver_kernel_decide)

private theorem checked330 : adaptiveCoverCheck 1 cell330 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell330 (by gerver_kernel_decide)

private theorem checked331 : adaptiveCoverCheck 1 cell331 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell331 (by gerver_kernel_decide)

private theorem checked332 : adaptiveCoverCheck 1 cell332 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell332 (by gerver_kernel_decide)

private theorem checked333 : adaptiveCoverCheck 1 cell333 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell333 (by gerver_kernel_decide)

private theorem checked00 : adaptiveCoverCheck 2 cell00 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell00 (by gerver_kernel_decide)

private theorem checked01 : adaptiveCoverCheck 2 cell01 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell01 (by gerver_kernel_decide)

private theorem checked02 : adaptiveCoverCheck 2 cell02 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell02 (by gerver_kernel_decide)

private theorem checked03 : adaptiveCoverCheck 2 cell03 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell03 (by gerver_kernel_decide)

private theorem checked10 : adaptiveCoverCheck 2 cell10 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell10
    checked100 checked101 checked102 checked103

private theorem checked11 : adaptiveCoverCheck 2 cell11 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell11
    checked110 checked111 checked112 checked113

private theorem checked12 : adaptiveCoverCheck 2 cell12 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell12
    checked120 checked121 checked122 checked123

private theorem checked13 : adaptiveCoverCheck 2 cell13 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell13
    checked130 checked131 checked132 checked133

private theorem checked20 : adaptiveCoverCheck 2 cell20 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell20 (by gerver_kernel_decide)

private theorem checked21 : adaptiveCoverCheck 2 cell21 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell21 (by gerver_kernel_decide)

private theorem checked22 : adaptiveCoverCheck 2 cell22 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell22 (by gerver_kernel_decide)

private theorem checked23 : adaptiveCoverCheck 2 cell23 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell23
    checked230 checked231 checked232 checked233

private theorem checked30 : adaptiveCoverCheck 2 cell30 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell30
    checked300 checked301 checked302 checked303

private theorem checked31 : adaptiveCoverCheck 2 cell31 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell31
    checked310 checked311 checked312 checked313

private theorem checked32 : adaptiveCoverCheck 2 cell32 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell32
    checked320 checked321 checked322 checked323

private theorem checked33 : adaptiveCoverCheck 2 cell33 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell33
    checked330 checked331 checked332 checked333

private theorem checked0 : adaptiveCoverCheck 3 cell0 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell0
    checked00 checked01 checked02 checked03

private theorem checked1 : adaptiveCoverCheck 3 cell1 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell1
    checked10 checked11 checked12 checked13

private theorem checked2 : adaptiveCoverCheck 3 cell2 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell2
    checked20 checked21 checked22 checked23

private theorem checked3 : adaptiveCoverCheck 3 cell3 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell3
    checked30 checked31 checked32 checked33

private theorem checkedRoot : adaptiveCoverCheck 4 cellRoot = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cellRoot
    checked0 checked1 checked2 checked3

end CoverCertificatefce6b2559b

theorem e24KC2PhiBelowLeaf33233_c2_c2_c3_c2_c2 :
    adaptiveCoverCheck 4 (childHL (childHL phiBelowCell33233223)) = true := by
  exact CoverCertificatefce6b2559b.checkedRoot

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below
Leaf33233_c2_c2_c3_c2_c3_c0_3_00430
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCellsbc23e0e6af
namespace CoverCertificate0ac0b8c68f

private theorem checked00 : adaptiveCoverCheck 1 cell00 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell00 (by gerver_kernel_decide)

private theorem checked01 : adaptiveCoverCheck 1 cell01 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell01 (by gerver_kernel_decide)

private theorem checked02 : adaptiveCoverCheck 1 cell02 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell02 (by gerver_kernel_decide)

private theorem checked03 : adaptiveCoverCheck 1 cell03 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell03 (by gerver_kernel_decide)

private theorem checked10 : adaptiveCoverCheck 1 cell10 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell10 (by gerver_kernel_decide)

private theorem checked11 : adaptiveCoverCheck 1 cell11 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell11 (by gerver_kernel_decide)

private theorem checked12 : adaptiveCoverCheck 1 cell12 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell12 (by gerver_kernel_decide)

private theorem checked13 : adaptiveCoverCheck 1 cell13 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell13 (by gerver_kernel_decide)

private theorem checked20 : adaptiveCoverCheck 1 cell20 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell20 (by gerver_kernel_decide)

private theorem checked21 : adaptiveCoverCheck 1 cell21 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell21 (by gerver_kernel_decide)

private theorem checked22 : adaptiveCoverCheck 1 cell22 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell22 (by gerver_kernel_decide)

private theorem checked23 : adaptiveCoverCheck 1 cell23 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell23 (by gerver_kernel_decide)

private theorem checked30 : adaptiveCoverCheck 1 cell30 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell30 (by gerver_kernel_decide)

private theorem checked31 : adaptiveCoverCheck 1 cell31 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell31 (by gerver_kernel_decide)

private theorem checked32 : adaptiveCoverCheck 1 cell32 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell32 (by gerver_kernel_decide)

private theorem checked33 : adaptiveCoverCheck 1 cell33 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell33 (by gerver_kernel_decide)

private theorem checked0 : adaptiveCoverCheck 2 cell0 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell0
    checked00 checked01 checked02 checked03

private theorem checked1 : adaptiveCoverCheck 2 cell1 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell1
    checked10 checked11 checked12 checked13

private theorem checked2 : adaptiveCoverCheck 2 cell2 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell2
    checked20 checked21 checked22 checked23

private theorem checked3 : adaptiveCoverCheck 2 cell3 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell3
    checked30 checked31 checked32 checked33

private theorem checkedRoot : adaptiveCoverCheck 3 cellRoot = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cellRoot
    checked0 checked1 checked2 checked3

end CoverCertificate0ac0b8c68f

theorem e24KC2PhiBelowLeaf33233_c2_c2_c3_c2_c3_c0 :
    adaptiveCoverCheck 3 (childLL (childHH (childHL phiBelowCell33233223))) = true := by
  exact CoverCertificate0ac0b8c68f.checkedRoot

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below
Leaf33233_c2_c2_c3_c2_c3_c1_3_00431
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCells13f9420722
namespace CoverCertificate9ea4339e1a

private theorem checked00 : adaptiveCoverCheck 1 cell00 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell00 (by gerver_kernel_decide)

private theorem checked01 : adaptiveCoverCheck 1 cell01 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell01 (by gerver_kernel_decide)

private theorem checked02 : adaptiveCoverCheck 1 cell02 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell02 (by gerver_kernel_decide)

private theorem checked03 : adaptiveCoverCheck 1 cell03 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell03 (by gerver_kernel_decide)

private theorem checked10 : adaptiveCoverCheck 1 cell10 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell10 (by gerver_kernel_decide)

private theorem checked11 : adaptiveCoverCheck 1 cell11 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell11 (by gerver_kernel_decide)

private theorem checked12 : adaptiveCoverCheck 1 cell12 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell12 (by gerver_kernel_decide)

private theorem checked13 : adaptiveCoverCheck 1 cell13 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell13 (by gerver_kernel_decide)

private theorem checked20 : adaptiveCoverCheck 1 cell20 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell20 (by gerver_kernel_decide)

private theorem checked21 : adaptiveCoverCheck 1 cell21 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell21 (by gerver_kernel_decide)

private theorem checked22 : adaptiveCoverCheck 1 cell22 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell22 (by gerver_kernel_decide)

private theorem checked23 : adaptiveCoverCheck 1 cell23 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell23 (by gerver_kernel_decide)

private theorem checked30 : adaptiveCoverCheck 1 cell30 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell30 (by gerver_kernel_decide)

private theorem checked31 : adaptiveCoverCheck 1 cell31 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell31 (by gerver_kernel_decide)

private theorem checked32 : adaptiveCoverCheck 1 cell32 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell32 (by gerver_kernel_decide)

private theorem checked33 : adaptiveCoverCheck 1 cell33 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell33 (by gerver_kernel_decide)

private theorem checked0 : adaptiveCoverCheck 2 cell0 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell0
    checked00 checked01 checked02 checked03

private theorem checked1 : adaptiveCoverCheck 2 cell1 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell1
    checked10 checked11 checked12 checked13

private theorem checked2 : adaptiveCoverCheck 2 cell2 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell2
    checked20 checked21 checked22 checked23

private theorem checked3 : adaptiveCoverCheck 2 cell3 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell3
    checked30 checked31 checked32 checked33

private theorem checkedRoot : adaptiveCoverCheck 3 cellRoot = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cellRoot
    checked0 checked1 checked2 checked3

end CoverCertificate9ea4339e1a

theorem e24KC2PhiBelowLeaf33233_c2_c2_c3_c2_c3_c1 :
    adaptiveCoverCheck 3 (childLH (childHH (childHL phiBelowCell33233223))) = true := by
  exact CoverCertificate9ea4339e1a.checkedRoot

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below
Leaf33233_c2_c2_c3_c2_c3_c2_3_00432
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCells8f726fb04b
namespace CoverCertificatec65ef0b520

private theorem checked00 : adaptiveCoverCheck 1 cell00 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell00 (by gerver_kernel_decide)

private theorem checked01 : adaptiveCoverCheck 1 cell01 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell01 (by gerver_kernel_decide)

private theorem checked02 : adaptiveCoverCheck 1 cell02 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell02 (by gerver_kernel_decide)

private theorem checked03 : adaptiveCoverCheck 1 cell03 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell03 (by gerver_kernel_decide)

private theorem checked10 : adaptiveCoverCheck 1 cell10 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell10 (by gerver_kernel_decide)

private theorem checked11 : adaptiveCoverCheck 1 cell11 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell11 (by gerver_kernel_decide)

private theorem checked12 : adaptiveCoverCheck 1 cell12 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell12 (by gerver_kernel_decide)

private theorem checked13 : adaptiveCoverCheck 1 cell13 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell13 (by gerver_kernel_decide)

private theorem checked20 : adaptiveCoverCheck 1 cell20 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell20 (by gerver_kernel_decide)

private theorem checked21 : adaptiveCoverCheck 1 cell21 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell21 (by gerver_kernel_decide)

private theorem checked22 : adaptiveCoverCheck 1 cell22 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell22 (by gerver_kernel_decide)

private theorem checked23 : adaptiveCoverCheck 1 cell23 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell23 (by gerver_kernel_decide)

private theorem checked30 : adaptiveCoverCheck 1 cell30 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell30 (by gerver_kernel_decide)

private theorem checked31 : adaptiveCoverCheck 1 cell31 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell31 (by gerver_kernel_decide)

private theorem checked32 : adaptiveCoverCheck 1 cell32 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell32 (by gerver_kernel_decide)

private theorem checked33 : adaptiveCoverCheck 1 cell33 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell33 (by gerver_kernel_decide)

private theorem checked0 : adaptiveCoverCheck 2 cell0 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell0
    checked00 checked01 checked02 checked03

private theorem checked1 : adaptiveCoverCheck 2 cell1 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell1
    checked10 checked11 checked12 checked13

private theorem checked2 : adaptiveCoverCheck 2 cell2 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell2
    checked20 checked21 checked22 checked23

private theorem checked3 : adaptiveCoverCheck 2 cell3 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell3
    checked30 checked31 checked32 checked33

private theorem checkedRoot : adaptiveCoverCheck 3 cellRoot = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cellRoot
    checked0 checked1 checked2 checked3

end CoverCertificatec65ef0b520

theorem e24KC2PhiBelowLeaf33233_c2_c2_c3_c2_c3_c2 :
    adaptiveCoverCheck 3 (childHL (childHH (childHL phiBelowCell33233223))) = true := by
  exact CoverCertificatec65ef0b520.checkedRoot

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below
Leaf33233_c2_c2_c3_c2_c3_c3_3_00433
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCells7e3f428846
namespace CoverCertificate64e89cb34c

private theorem checked00 : adaptiveCoverCheck 1 cell00 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell00 (by gerver_kernel_decide)

private theorem checked01 : adaptiveCoverCheck 1 cell01 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell01 (by gerver_kernel_decide)

private theorem checked02 : adaptiveCoverCheck 1 cell02 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell02 (by gerver_kernel_decide)

private theorem checked03 : adaptiveCoverCheck 1 cell03 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell03 (by gerver_kernel_decide)

private theorem checked10 : adaptiveCoverCheck 1 cell10 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell10 (by gerver_kernel_decide)

private theorem checked11 : adaptiveCoverCheck 1 cell11 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell11 (by gerver_kernel_decide)

private theorem checked12 : adaptiveCoverCheck 1 cell12 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell12 (by gerver_kernel_decide)

private theorem checked13 : adaptiveCoverCheck 1 cell13 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell13 (by gerver_kernel_decide)

private theorem checked20 : adaptiveCoverCheck 1 cell20 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell20 (by gerver_kernel_decide)

private theorem checked21 : adaptiveCoverCheck 1 cell21 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell21 (by gerver_kernel_decide)

private theorem checked22 : adaptiveCoverCheck 1 cell22 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell22 (by gerver_kernel_decide)

private theorem checked23 : adaptiveCoverCheck 1 cell23 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell23 (by gerver_kernel_decide)

private theorem checked30 : adaptiveCoverCheck 1 cell30 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell30 (by gerver_kernel_decide)

private theorem checked31 : adaptiveCoverCheck 1 cell31 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell31 (by gerver_kernel_decide)

private theorem checked32 : adaptiveCoverCheck 1 cell32 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell32 (by gerver_kernel_decide)

private theorem checked33 : adaptiveCoverCheck 1 cell33 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell33 (by gerver_kernel_decide)

private theorem checked0 : adaptiveCoverCheck 2 cell0 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell0
    checked00 checked01 checked02 checked03

private theorem checked1 : adaptiveCoverCheck 2 cell1 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell1
    checked10 checked11 checked12 checked13

private theorem checked2 : adaptiveCoverCheck 2 cell2 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell2
    checked20 checked21 checked22 checked23

private theorem checked3 : adaptiveCoverCheck 2 cell3 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell3
    checked30 checked31 checked32 checked33

private theorem checkedRoot : adaptiveCoverCheck 3 cellRoot = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cellRoot
    checked0 checked1 checked2 checked3

end CoverCertificate64e89cb34c

theorem e24KC2PhiBelowLeaf33233_c2_c2_c3_c2_c3_c3 :
    adaptiveCoverCheck 3 (childHH (childHH (childHL phiBelowCell33233223))) = true := by
  exact CoverCertificate64e89cb34c.checkedRoot

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below Leaf33233_c2_c2_c3_c3_c0_4_00437
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCells4caf1a7a91
namespace CoverCertificatef71635c89a

private theorem checked000 : adaptiveCoverCheck 1 cell000 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell000 (by gerver_kernel_decide)

private theorem checked001 : adaptiveCoverCheck 1 cell001 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell001 (by gerver_kernel_decide)

private theorem checked002 : adaptiveCoverCheck 1 cell002 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell002 (by gerver_kernel_decide)

private theorem checked003 : adaptiveCoverCheck 1 cell003 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell003 (by gerver_kernel_decide)

private theorem checked010 : adaptiveCoverCheck 1 cell010 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell010 (by gerver_kernel_decide)

private theorem checked011 : adaptiveCoverCheck 1 cell011 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell011 (by gerver_kernel_decide)

private theorem checked012 : adaptiveCoverCheck 1 cell012 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell012 (by gerver_kernel_decide)

private theorem checked013 : adaptiveCoverCheck 1 cell013 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell013 (by gerver_kernel_decide)

private theorem checked020 : adaptiveCoverCheck 1 cell020 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell020 (by gerver_kernel_decide)

private theorem checked021 : adaptiveCoverCheck 1 cell021 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell021 (by gerver_kernel_decide)

private theorem checked022 : adaptiveCoverCheck 1 cell022 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell022 (by gerver_kernel_decide)

private theorem checked023 : adaptiveCoverCheck 1 cell023 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell023 (by gerver_kernel_decide)

private theorem checked030 : adaptiveCoverCheck 1 cell030 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell030 (by gerver_kernel_decide)

private theorem checked031 : adaptiveCoverCheck 1 cell031 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell031 (by gerver_kernel_decide)

private theorem checked032 : adaptiveCoverCheck 1 cell032 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell032 (by gerver_kernel_decide)

private theorem checked033 : adaptiveCoverCheck 1 cell033 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell033 (by gerver_kernel_decide)

private theorem checked120 : adaptiveCoverCheck 1 cell120 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell120 (by gerver_kernel_decide)

private theorem checked121 : adaptiveCoverCheck 1 cell121 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell121 (by gerver_kernel_decide)

private theorem checked122 : adaptiveCoverCheck 1 cell122 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell122 (by gerver_kernel_decide)

private theorem checked123 : adaptiveCoverCheck 1 cell123 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell123 (by gerver_kernel_decide)

private theorem checked200 : adaptiveCoverCheck 1 cell200 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell200 (by gerver_kernel_decide)

private theorem checked201 : adaptiveCoverCheck 1 cell201 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell201 (by gerver_kernel_decide)

private theorem checked202 : adaptiveCoverCheck 1 cell202 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell202 (by gerver_kernel_decide)

private theorem checked203 : adaptiveCoverCheck 1 cell203 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell203 (by gerver_kernel_decide)

private theorem checked210 : adaptiveCoverCheck 1 cell210 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell210 (by gerver_kernel_decide)

private theorem checked211 : adaptiveCoverCheck 1 cell211 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell211 (by gerver_kernel_decide)

private theorem checked212 : adaptiveCoverCheck 1 cell212 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell212 (by gerver_kernel_decide)

private theorem checked213 : adaptiveCoverCheck 1 cell213 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell213 (by gerver_kernel_decide)

private theorem checked220 : adaptiveCoverCheck 1 cell220 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell220 (by gerver_kernel_decide)

private theorem checked221 : adaptiveCoverCheck 1 cell221 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell221 (by gerver_kernel_decide)

private theorem checked222 : adaptiveCoverCheck 1 cell222 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell222 (by gerver_kernel_decide)

private theorem checked223 : adaptiveCoverCheck 1 cell223 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell223 (by gerver_kernel_decide)

private theorem checked230 : adaptiveCoverCheck 1 cell230 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell230 (by gerver_kernel_decide)

private theorem checked231 : adaptiveCoverCheck 1 cell231 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell231 (by gerver_kernel_decide)

private theorem checked232 : adaptiveCoverCheck 1 cell232 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell232 (by gerver_kernel_decide)

private theorem checked233 : adaptiveCoverCheck 1 cell233 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell233 (by gerver_kernel_decide)

private theorem checked300 : adaptiveCoverCheck 1 cell300 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell300 (by gerver_kernel_decide)

private theorem checked301 : adaptiveCoverCheck 1 cell301 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell301 (by gerver_kernel_decide)

private theorem checked302 : adaptiveCoverCheck 1 cell302 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell302 (by gerver_kernel_decide)

private theorem checked303 : adaptiveCoverCheck 1 cell303 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell303 (by gerver_kernel_decide)

private theorem checked310 : adaptiveCoverCheck 1 cell310 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell310 (by gerver_kernel_decide)

private theorem checked311 : adaptiveCoverCheck 1 cell311 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell311 (by gerver_kernel_decide)

private theorem checked312 : adaptiveCoverCheck 1 cell312 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell312 (by gerver_kernel_decide)

private theorem checked313 : adaptiveCoverCheck 1 cell313 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell313 (by gerver_kernel_decide)

private theorem checked320 : adaptiveCoverCheck 1 cell320 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell320 (by gerver_kernel_decide)

private theorem checked321 : adaptiveCoverCheck 1 cell321 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell321 (by gerver_kernel_decide)

private theorem checked322 : adaptiveCoverCheck 1 cell322 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell322 (by gerver_kernel_decide)

private theorem checked323 : adaptiveCoverCheck 1 cell323 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell323 (by gerver_kernel_decide)

private theorem checked330 : adaptiveCoverCheck 1 cell330 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell330 (by gerver_kernel_decide)

private theorem checked331 : adaptiveCoverCheck 1 cell331 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell331 (by gerver_kernel_decide)

private theorem checked332 : adaptiveCoverCheck 1 cell332 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell332 (by gerver_kernel_decide)

private theorem checked333 : adaptiveCoverCheck 1 cell333 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell333 (by gerver_kernel_decide)

private theorem checked00 : adaptiveCoverCheck 2 cell00 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell00
    checked000 checked001 checked002 checked003

private theorem checked01 : adaptiveCoverCheck 2 cell01 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell01
    checked010 checked011 checked012 checked013

private theorem checked02 : adaptiveCoverCheck 2 cell02 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell02
    checked020 checked021 checked022 checked023

private theorem checked03 : adaptiveCoverCheck 2 cell03 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell03
    checked030 checked031 checked032 checked033

private theorem checked10 : adaptiveCoverCheck 2 cell10 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell10 (by gerver_kernel_decide)

private theorem checked11 : adaptiveCoverCheck 2 cell11 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell11 (by gerver_kernel_decide)

private theorem checked12 : adaptiveCoverCheck 2 cell12 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell12
    checked120 checked121 checked122 checked123

private theorem checked13 : adaptiveCoverCheck 2 cell13 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell13 (by gerver_kernel_decide)

private theorem checked20 : adaptiveCoverCheck 2 cell20 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell20
    checked200 checked201 checked202 checked203

private theorem checked21 : adaptiveCoverCheck 2 cell21 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell21
    checked210 checked211 checked212 checked213

private theorem checked22 : adaptiveCoverCheck 2 cell22 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell22
    checked220 checked221 checked222 checked223

private theorem checked23 : adaptiveCoverCheck 2 cell23 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell23
    checked230 checked231 checked232 checked233

private theorem checked30 : adaptiveCoverCheck 2 cell30 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell30
    checked300 checked301 checked302 checked303

private theorem checked31 : adaptiveCoverCheck 2 cell31 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell31
    checked310 checked311 checked312 checked313

private theorem checked32 : adaptiveCoverCheck 2 cell32 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell32
    checked320 checked321 checked322 checked323

private theorem checked33 : adaptiveCoverCheck 2 cell33 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell33
    checked330 checked331 checked332 checked333

private theorem checked0 : adaptiveCoverCheck 3 cell0 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell0
    checked00 checked01 checked02 checked03

private theorem checked1 : adaptiveCoverCheck 3 cell1 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell1
    checked10 checked11 checked12 checked13

private theorem checked2 : adaptiveCoverCheck 3 cell2 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell2
    checked20 checked21 checked22 checked23

private theorem checked3 : adaptiveCoverCheck 3 cell3 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell3
    checked30 checked31 checked32 checked33

private theorem checkedRoot : adaptiveCoverCheck 4 cellRoot = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cellRoot
    checked0 checked1 checked2 checked3

end CoverCertificatef71635c89a

theorem e24KC2PhiBelowLeaf33233_c2_c2_c3_c3_c0 :
    adaptiveCoverCheck 4 (childLL (childHH phiBelowCell33233223)) = true := by
  exact CoverCertificatef71635c89a.checkedRoot

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below Leaf33233_c2_c2_c3_c3_c1_4_00438
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCells2907beb942
namespace CoverCertificate4d208d4148

private theorem checked220 : adaptiveCoverCheck 1 cell220 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell220 (by gerver_kernel_decide)

private theorem checked221 : adaptiveCoverCheck 1 cell221 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell221 (by gerver_kernel_decide)

private theorem checked222 : adaptiveCoverCheck 1 cell222 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell222 (by gerver_kernel_decide)

private theorem checked223 : adaptiveCoverCheck 1 cell223 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell223 (by gerver_kernel_decide)

private theorem checked00 : adaptiveCoverCheck 2 cell00 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell00 (by gerver_kernel_decide)

private theorem checked01 : adaptiveCoverCheck 2 cell01 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell01 (by gerver_kernel_decide)

private theorem checked02 : adaptiveCoverCheck 2 cell02 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell02 (by gerver_kernel_decide)

private theorem checked03 : adaptiveCoverCheck 2 cell03 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell03 (by gerver_kernel_decide)

private theorem checked10 : adaptiveCoverCheck 2 cell10 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell10 (by gerver_kernel_decide)

private theorem checked11 : adaptiveCoverCheck 2 cell11 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell11 (by gerver_kernel_decide)

private theorem checked12 : adaptiveCoverCheck 2 cell12 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell12 (by gerver_kernel_decide)

private theorem checked13 : adaptiveCoverCheck 2 cell13 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell13 (by gerver_kernel_decide)

private theorem checked20 : adaptiveCoverCheck 2 cell20 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell20 (by gerver_kernel_decide)

private theorem checked21 : adaptiveCoverCheck 2 cell21 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell21 (by gerver_kernel_decide)

private theorem checked22 : adaptiveCoverCheck 2 cell22 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell22
    checked220 checked221 checked222 checked223

private theorem checked23 : adaptiveCoverCheck 2 cell23 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell23 (by gerver_kernel_decide)

private theorem checked30 : adaptiveCoverCheck 2 cell30 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell30 (by gerver_kernel_decide)

private theorem checked31 : adaptiveCoverCheck 2 cell31 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell31 (by gerver_kernel_decide)

private theorem checked32 : adaptiveCoverCheck 2 cell32 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell32 (by gerver_kernel_decide)

private theorem checked33 : adaptiveCoverCheck 2 cell33 = true :=
  adaptiveCoverCheck_true_of_rejected 2 cell33 (by gerver_kernel_decide)

private theorem checked0 : adaptiveCoverCheck 3 cell0 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell0
    checked00 checked01 checked02 checked03

private theorem checked1 : adaptiveCoverCheck 3 cell1 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell1
    checked10 checked11 checked12 checked13

private theorem checked2 : adaptiveCoverCheck 3 cell2 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell2
    checked20 checked21 checked22 checked23

private theorem checked3 : adaptiveCoverCheck 3 cell3 = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cell3
    checked30 checked31 checked32 checked33

private theorem checkedRoot : adaptiveCoverCheck 4 cellRoot = true := by
  exact adaptiveCoverCheck_succ_of_children 3 cellRoot
    checked0 checked1 checked2 checked3

end CoverCertificate4d208d4148

theorem e24KC2PhiBelowLeaf33233_c2_c2_c3_c3_c1 :
    adaptiveCoverCheck 4 (childLH (childHH phiBelowCell33233223)) = true := by
  exact CoverCertificate4d208d4148.checkedRoot

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below
Leaf33233_c2_c2_c3_c3_c2_c0_3_00440
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCellsb81ac6c2c5
namespace CoverCertificatebbc2bd14f5

private theorem checked130 : adaptiveCoverCheck 0 cell130 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell130 (by gerver_kernel_decide)

private theorem checked131 : adaptiveCoverCheck 0 cell131 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell131 (by gerver_kernel_decide)

private theorem checked132 : adaptiveCoverCheck 0 cell132 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell132 (by gerver_kernel_decide)

private theorem checked133 : adaptiveCoverCheck 0 cell133 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell133 (by gerver_kernel_decide)

private theorem checked310 : adaptiveCoverCheck 0 cell310 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell310 (by gerver_kernel_decide)

private theorem checked311 : adaptiveCoverCheck 0 cell311 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell311 (by gerver_kernel_decide)

private theorem checked312 : adaptiveCoverCheck 0 cell312 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell312 (by gerver_kernel_decide)

private theorem checked313 : adaptiveCoverCheck 0 cell313 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell313 (by gerver_kernel_decide)

private theorem checked330 : adaptiveCoverCheck 0 cell330 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell330 (by gerver_kernel_decide)

private theorem checked331 : adaptiveCoverCheck 0 cell331 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell331 (by gerver_kernel_decide)

private theorem checked332 : adaptiveCoverCheck 0 cell332 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell332 (by gerver_kernel_decide)

private theorem checked333 : adaptiveCoverCheck 0 cell333 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell333 (by gerver_kernel_decide)

private theorem checked00 : adaptiveCoverCheck 1 cell00 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell00 (by gerver_kernel_decide)

private theorem checked01 : adaptiveCoverCheck 1 cell01 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell01 (by gerver_kernel_decide)

private theorem checked02 : adaptiveCoverCheck 1 cell02 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell02 (by gerver_kernel_decide)

private theorem checked03 : adaptiveCoverCheck 1 cell03 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell03 (by gerver_kernel_decide)

private theorem checked10 : adaptiveCoverCheck 1 cell10 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell10 (by gerver_kernel_decide)

private theorem checked11 : adaptiveCoverCheck 1 cell11 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell11 (by gerver_kernel_decide)

private theorem checked12 : adaptiveCoverCheck 1 cell12 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell12 (by gerver_kernel_decide)

private theorem checked13 : adaptiveCoverCheck 1 cell13 = true := by
  exact adaptiveCoverCheck_succ_of_children 0 cell13
    checked130 checked131 checked132 checked133

private theorem checked20 : adaptiveCoverCheck 1 cell20 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell20 (by gerver_kernel_decide)

private theorem checked21 : adaptiveCoverCheck 1 cell21 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell21 (by gerver_kernel_decide)

private theorem checked22 : adaptiveCoverCheck 1 cell22 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell22 (by gerver_kernel_decide)

private theorem checked23 : adaptiveCoverCheck 1 cell23 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell23 (by gerver_kernel_decide)

private theorem checked30 : adaptiveCoverCheck 1 cell30 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell30 (by gerver_kernel_decide)

private theorem checked31 : adaptiveCoverCheck 1 cell31 = true := by
  exact adaptiveCoverCheck_succ_of_children 0 cell31
    checked310 checked311 checked312 checked313

private theorem checked32 : adaptiveCoverCheck 1 cell32 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell32 (by gerver_kernel_decide)

private theorem checked33 : adaptiveCoverCheck 1 cell33 = true := by
  exact adaptiveCoverCheck_succ_of_children 0 cell33
    checked330 checked331 checked332 checked333

private theorem checked0 : adaptiveCoverCheck 2 cell0 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell0
    checked00 checked01 checked02 checked03

private theorem checked1 : adaptiveCoverCheck 2 cell1 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell1
    checked10 checked11 checked12 checked13

private theorem checked2 : adaptiveCoverCheck 2 cell2 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell2
    checked20 checked21 checked22 checked23

private theorem checked3 : adaptiveCoverCheck 2 cell3 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell3
    checked30 checked31 checked32 checked33

private theorem checkedRoot : adaptiveCoverCheck 3 cellRoot = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cellRoot
    checked0 checked1 checked2 checked3

end CoverCertificatebbc2bd14f5

theorem e24KC2PhiBelowLeaf33233_c2_c2_c3_c3_c2_c0 :
    adaptiveCoverCheck 3 (childLL (childHL (childHH phiBelowCell33233223))) = true := by
  exact CoverCertificatebbc2bd14f5.checkedRoot

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below
Leaf33233_c2_c2_c3_c3_c2_c1_3_00441
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCells6afa02519f
namespace CoverCertificate0f826c338a

private theorem checked200 : adaptiveCoverCheck 0 cell200 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell200 (by gerver_kernel_decide)

private theorem checked201 : adaptiveCoverCheck 0 cell201 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell201 (by gerver_kernel_decide)

private theorem checked202 : adaptiveCoverCheck 0 cell202 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell202 (by gerver_kernel_decide)

private theorem checked203 : adaptiveCoverCheck 0 cell203 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell203 (by gerver_kernel_decide)

private theorem checked220 : adaptiveCoverCheck 0 cell220 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell220 (by gerver_kernel_decide)

private theorem checked221 : adaptiveCoverCheck 0 cell221 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell221 (by gerver_kernel_decide)

private theorem checked222 : adaptiveCoverCheck 0 cell222 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell222 (by gerver_kernel_decide)

private theorem checked223 : adaptiveCoverCheck 0 cell223 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell223 (by gerver_kernel_decide)

private theorem checked230 : adaptiveCoverCheck 0 cell230 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell230 (by gerver_kernel_decide)

private theorem checked231 : adaptiveCoverCheck 0 cell231 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell231 (by gerver_kernel_decide)

private theorem checked232 : adaptiveCoverCheck 0 cell232 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell232 (by gerver_kernel_decide)

private theorem checked233 : adaptiveCoverCheck 0 cell233 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell233 (by gerver_kernel_decide)

private theorem checked00 : adaptiveCoverCheck 1 cell00 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell00 (by gerver_kernel_decide)

private theorem checked01 : adaptiveCoverCheck 1 cell01 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell01 (by gerver_kernel_decide)

private theorem checked02 : adaptiveCoverCheck 1 cell02 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell02 (by gerver_kernel_decide)

private theorem checked03 : adaptiveCoverCheck 1 cell03 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell03 (by gerver_kernel_decide)

private theorem checked10 : adaptiveCoverCheck 1 cell10 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell10 (by gerver_kernel_decide)

private theorem checked11 : adaptiveCoverCheck 1 cell11 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell11 (by gerver_kernel_decide)

private theorem checked12 : adaptiveCoverCheck 1 cell12 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell12 (by gerver_kernel_decide)

private theorem checked13 : adaptiveCoverCheck 1 cell13 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell13 (by gerver_kernel_decide)

private theorem checked20 : adaptiveCoverCheck 1 cell20 = true := by
  exact adaptiveCoverCheck_succ_of_children 0 cell20
    checked200 checked201 checked202 checked203

private theorem checked21 : adaptiveCoverCheck 1 cell21 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell21 (by gerver_kernel_decide)

private theorem checked22 : adaptiveCoverCheck 1 cell22 = true := by
  exact adaptiveCoverCheck_succ_of_children 0 cell22
    checked220 checked221 checked222 checked223

private theorem checked23 : adaptiveCoverCheck 1 cell23 = true := by
  exact adaptiveCoverCheck_succ_of_children 0 cell23
    checked230 checked231 checked232 checked233

private theorem checked30 : adaptiveCoverCheck 1 cell30 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell30 (by gerver_kernel_decide)

private theorem checked31 : adaptiveCoverCheck 1 cell31 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell31 (by gerver_kernel_decide)

private theorem checked32 : adaptiveCoverCheck 1 cell32 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell32 (by gerver_kernel_decide)

private theorem checked33 : adaptiveCoverCheck 1 cell33 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell33 (by gerver_kernel_decide)

private theorem checked0 : adaptiveCoverCheck 2 cell0 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell0
    checked00 checked01 checked02 checked03

private theorem checked1 : adaptiveCoverCheck 2 cell1 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell1
    checked10 checked11 checked12 checked13

private theorem checked2 : adaptiveCoverCheck 2 cell2 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell2
    checked20 checked21 checked22 checked23

private theorem checked3 : adaptiveCoverCheck 2 cell3 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell3
    checked30 checked31 checked32 checked33

private theorem checkedRoot : adaptiveCoverCheck 3 cellRoot = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cellRoot
    checked0 checked1 checked2 checked3

end CoverCertificate0f826c338a

theorem e24KC2PhiBelowLeaf33233_c2_c2_c3_c3_c2_c1 :
    adaptiveCoverCheck 3 (childLH (childHL (childHH phiBelowCell33233223))) = true := by
  exact CoverCertificate0f826c338a.checkedRoot

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below
Leaf33233_c2_c2_c3_c3_c2_c2_3_00442
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCells27566e6112
namespace CoverCertificate8518e81351

private theorem checked110 : adaptiveCoverCheck 0 cell110 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell110 (by gerver_kernel_decide)

private theorem checked111 : adaptiveCoverCheck 0 cell111 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell111 (by gerver_kernel_decide)

private theorem checked112 : adaptiveCoverCheck 0 cell112 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell112 (by gerver_kernel_decide)

private theorem checked113 : adaptiveCoverCheck 0 cell113 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell113 (by gerver_kernel_decide)

private theorem checked130 : adaptiveCoverCheck 0 cell130 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell130 (by gerver_kernel_decide)

private theorem checked131 : adaptiveCoverCheck 0 cell131 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell131 (by gerver_kernel_decide)

private theorem checked132 : adaptiveCoverCheck 0 cell132 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell132 (by gerver_kernel_decide)

private theorem checked133 : adaptiveCoverCheck 0 cell133 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell133 (by gerver_kernel_decide)

private theorem checked310 : adaptiveCoverCheck 0 cell310 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell310 (by gerver_kernel_decide)

private theorem checked311 : adaptiveCoverCheck 0 cell311 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell311 (by gerver_kernel_decide)

private theorem checked312 : adaptiveCoverCheck 0 cell312 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell312 (by gerver_kernel_decide)

private theorem checked313 : adaptiveCoverCheck 0 cell313 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell313 (by gerver_kernel_decide)

private theorem checked330 : adaptiveCoverCheck 0 cell330 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell330 (by gerver_kernel_decide)

private theorem checked331 : adaptiveCoverCheck 0 cell331 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell331 (by gerver_kernel_decide)

private theorem checked332 : adaptiveCoverCheck 0 cell332 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell332 (by gerver_kernel_decide)

private theorem checked333 : adaptiveCoverCheck 0 cell333 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell333 (by gerver_kernel_decide)

private theorem checked00 : adaptiveCoverCheck 1 cell00 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell00 (by gerver_kernel_decide)

private theorem checked01 : adaptiveCoverCheck 1 cell01 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell01 (by gerver_kernel_decide)

private theorem checked02 : adaptiveCoverCheck 1 cell02 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell02 (by gerver_kernel_decide)

private theorem checked03 : adaptiveCoverCheck 1 cell03 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell03 (by gerver_kernel_decide)

private theorem checked10 : adaptiveCoverCheck 1 cell10 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell10 (by gerver_kernel_decide)

private theorem checked11 : adaptiveCoverCheck 1 cell11 = true := by
  exact adaptiveCoverCheck_succ_of_children 0 cell11
    checked110 checked111 checked112 checked113

private theorem checked12 : adaptiveCoverCheck 1 cell12 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell12 (by gerver_kernel_decide)

private theorem checked13 : adaptiveCoverCheck 1 cell13 = true := by
  exact adaptiveCoverCheck_succ_of_children 0 cell13
    checked130 checked131 checked132 checked133

private theorem checked20 : adaptiveCoverCheck 1 cell20 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell20 (by gerver_kernel_decide)

private theorem checked21 : adaptiveCoverCheck 1 cell21 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell21 (by gerver_kernel_decide)

private theorem checked22 : adaptiveCoverCheck 1 cell22 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell22 (by gerver_kernel_decide)

private theorem checked23 : adaptiveCoverCheck 1 cell23 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell23 (by gerver_kernel_decide)

private theorem checked30 : adaptiveCoverCheck 1 cell30 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell30 (by gerver_kernel_decide)

private theorem checked31 : adaptiveCoverCheck 1 cell31 = true := by
  exact adaptiveCoverCheck_succ_of_children 0 cell31
    checked310 checked311 checked312 checked313

private theorem checked32 : adaptiveCoverCheck 1 cell32 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell32 (by gerver_kernel_decide)

private theorem checked33 : adaptiveCoverCheck 1 cell33 = true := by
  exact adaptiveCoverCheck_succ_of_children 0 cell33
    checked330 checked331 checked332 checked333

private theorem checked0 : adaptiveCoverCheck 2 cell0 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell0
    checked00 checked01 checked02 checked03

private theorem checked1 : adaptiveCoverCheck 2 cell1 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell1
    checked10 checked11 checked12 checked13

private theorem checked2 : adaptiveCoverCheck 2 cell2 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell2
    checked20 checked21 checked22 checked23

private theorem checked3 : adaptiveCoverCheck 2 cell3 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell3
    checked30 checked31 checked32 checked33

private theorem checkedRoot : adaptiveCoverCheck 3 cellRoot = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cellRoot
    checked0 checked1 checked2 checked3

end CoverCertificate8518e81351

theorem e24KC2PhiBelowLeaf33233_c2_c2_c3_c3_c2_c2 :
    adaptiveCoverCheck 3 (childHL (childHL (childHH phiBelowCell33233223))) = true := by
  exact CoverCertificate8518e81351.checkedRoot

end

section

/-!
# Gerver Sofa / Kernel Only / Part E / E24KC5Direct_e24KC2Phi Below
Leaf33233_c2_c2_c3_c3_c2_c3_3_00443
-/

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

open CertificateCellsc20116b798
namespace CoverCertificate4ecdb55cf7

private theorem checked000 : adaptiveCoverCheck 0 cell000 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell000 (by gerver_kernel_decide)

private theorem checked001 : adaptiveCoverCheck 0 cell001 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell001 (by gerver_kernel_decide)

private theorem checked002 : adaptiveCoverCheck 0 cell002 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell002 (by gerver_kernel_decide)

private theorem checked003 : adaptiveCoverCheck 0 cell003 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell003 (by gerver_kernel_decide)

private theorem checked010 : adaptiveCoverCheck 0 cell010 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell010 (by gerver_kernel_decide)

private theorem checked011 : adaptiveCoverCheck 0 cell011 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell011 (by gerver_kernel_decide)

private theorem checked012 : adaptiveCoverCheck 0 cell012 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell012 (by gerver_kernel_decide)

private theorem checked013 : adaptiveCoverCheck 0 cell013 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell013 (by gerver_kernel_decide)

private theorem checked020 : adaptiveCoverCheck 0 cell020 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell020 (by gerver_kernel_decide)

private theorem checked021 : adaptiveCoverCheck 0 cell021 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell021 (by gerver_kernel_decide)

private theorem checked022 : adaptiveCoverCheck 0 cell022 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell022 (by gerver_kernel_decide)

private theorem checked023 : adaptiveCoverCheck 0 cell023 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell023 (by gerver_kernel_decide)

private theorem checked030 : adaptiveCoverCheck 0 cell030 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell030 (by gerver_kernel_decide)

private theorem checked031 : adaptiveCoverCheck 0 cell031 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell031 (by gerver_kernel_decide)

private theorem checked032 : adaptiveCoverCheck 0 cell032 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell032 (by gerver_kernel_decide)

private theorem checked033 : adaptiveCoverCheck 0 cell033 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell033 (by gerver_kernel_decide)

private theorem checked100 : adaptiveCoverCheck 0 cell100 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell100 (by gerver_kernel_decide)

private theorem checked101 : adaptiveCoverCheck 0 cell101 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell101 (by gerver_kernel_decide)

private theorem checked102 : adaptiveCoverCheck 0 cell102 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell102 (by gerver_kernel_decide)

private theorem checked103 : adaptiveCoverCheck 0 cell103 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell103 (by gerver_kernel_decide)

private theorem checked120 : adaptiveCoverCheck 0 cell120 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell120 (by gerver_kernel_decide)

private theorem checked121 : adaptiveCoverCheck 0 cell121 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell121 (by gerver_kernel_decide)

private theorem checked122 : adaptiveCoverCheck 0 cell122 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell122 (by gerver_kernel_decide)

private theorem checked123 : adaptiveCoverCheck 0 cell123 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell123 (by gerver_kernel_decide)

private theorem checked130 : adaptiveCoverCheck 0 cell130 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell130 (by gerver_kernel_decide)

private theorem checked131 : adaptiveCoverCheck 0 cell131 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell131 (by gerver_kernel_decide)

private theorem checked132 : adaptiveCoverCheck 0 cell132 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell132 (by gerver_kernel_decide)

private theorem checked133 : adaptiveCoverCheck 0 cell133 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell133 (by gerver_kernel_decide)

private theorem checked200 : adaptiveCoverCheck 0 cell200 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell200 (by gerver_kernel_decide)

private theorem checked201 : adaptiveCoverCheck 0 cell201 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell201 (by gerver_kernel_decide)

private theorem checked202 : adaptiveCoverCheck 0 cell202 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell202 (by gerver_kernel_decide)

private theorem checked203 : adaptiveCoverCheck 0 cell203 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell203 (by gerver_kernel_decide)

private theorem checked210 : adaptiveCoverCheck 0 cell210 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell210 (by gerver_kernel_decide)

private theorem checked211 : adaptiveCoverCheck 0 cell211 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell211 (by gerver_kernel_decide)

private theorem checked212 : adaptiveCoverCheck 0 cell212 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell212 (by gerver_kernel_decide)

private theorem checked213 : adaptiveCoverCheck 0 cell213 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell213 (by gerver_kernel_decide)

private theorem checked220 : adaptiveCoverCheck 0 cell220 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell220 (by gerver_kernel_decide)

private theorem checked221 : adaptiveCoverCheck 0 cell221 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell221 (by gerver_kernel_decide)

private theorem checked222 : adaptiveCoverCheck 0 cell222 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell222 (by gerver_kernel_decide)

private theorem checked223 : adaptiveCoverCheck 0 cell223 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell223 (by gerver_kernel_decide)

private theorem checked230 : adaptiveCoverCheck 0 cell230 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell230 (by gerver_kernel_decide)

private theorem checked231 : adaptiveCoverCheck 0 cell231 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell231 (by gerver_kernel_decide)

private theorem checked232 : adaptiveCoverCheck 0 cell232 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell232 (by gerver_kernel_decide)

private theorem checked233 : adaptiveCoverCheck 0 cell233 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell233 (by gerver_kernel_decide)

private theorem checked300 : adaptiveCoverCheck 0 cell300 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell300 (by gerver_kernel_decide)

private theorem checked301 : adaptiveCoverCheck 0 cell301 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell301 (by gerver_kernel_decide)

private theorem checked302 : adaptiveCoverCheck 0 cell302 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell302 (by gerver_kernel_decide)

private theorem checked303 : adaptiveCoverCheck 0 cell303 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell303 (by gerver_kernel_decide)

private theorem checked310 : adaptiveCoverCheck 0 cell310 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell310 (by gerver_kernel_decide)

private theorem checked311 : adaptiveCoverCheck 0 cell311 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell311 (by gerver_kernel_decide)

private theorem checked312 : adaptiveCoverCheck 0 cell312 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell312 (by gerver_kernel_decide)

private theorem checked313 : adaptiveCoverCheck 0 cell313 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell313 (by gerver_kernel_decide)

private theorem checked320 : adaptiveCoverCheck 0 cell320 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell320 (by gerver_kernel_decide)

private theorem checked321 : adaptiveCoverCheck 0 cell321 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell321 (by gerver_kernel_decide)

private theorem checked322 : adaptiveCoverCheck 0 cell322 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell322 (by gerver_kernel_decide)

private theorem checked323 : adaptiveCoverCheck 0 cell323 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell323 (by gerver_kernel_decide)

private theorem checked330 : adaptiveCoverCheck 0 cell330 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell330 (by gerver_kernel_decide)

private theorem checked331 : adaptiveCoverCheck 0 cell331 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell331 (by gerver_kernel_decide)

private theorem checked332 : adaptiveCoverCheck 0 cell332 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell332 (by gerver_kernel_decide)

private theorem checked333 : adaptiveCoverCheck 0 cell333 = true :=
  adaptiveCoverCheck_true_of_rejected 0 cell333 (by gerver_kernel_decide)

private theorem checked00 : adaptiveCoverCheck 1 cell00 = true := by
  exact adaptiveCoverCheck_succ_of_children 0 cell00
    checked000 checked001 checked002 checked003

private theorem checked01 : adaptiveCoverCheck 1 cell01 = true := by
  exact adaptiveCoverCheck_succ_of_children 0 cell01
    checked010 checked011 checked012 checked013

private theorem checked02 : adaptiveCoverCheck 1 cell02 = true := by
  exact adaptiveCoverCheck_succ_of_children 0 cell02
    checked020 checked021 checked022 checked023

private theorem checked03 : adaptiveCoverCheck 1 cell03 = true := by
  exact adaptiveCoverCheck_succ_of_children 0 cell03
    checked030 checked031 checked032 checked033

private theorem checked10 : adaptiveCoverCheck 1 cell10 = true := by
  exact adaptiveCoverCheck_succ_of_children 0 cell10
    checked100 checked101 checked102 checked103

private theorem checked11 : adaptiveCoverCheck 1 cell11 = true :=
  adaptiveCoverCheck_true_of_rejected 1 cell11 (by gerver_kernel_decide)

private theorem checked12 : adaptiveCoverCheck 1 cell12 = true := by
  exact adaptiveCoverCheck_succ_of_children 0 cell12
    checked120 checked121 checked122 checked123

private theorem checked13 : adaptiveCoverCheck 1 cell13 = true := by
  exact adaptiveCoverCheck_succ_of_children 0 cell13
    checked130 checked131 checked132 checked133

private theorem checked20 : adaptiveCoverCheck 1 cell20 = true := by
  exact adaptiveCoverCheck_succ_of_children 0 cell20
    checked200 checked201 checked202 checked203

private theorem checked21 : adaptiveCoverCheck 1 cell21 = true := by
  exact adaptiveCoverCheck_succ_of_children 0 cell21
    checked210 checked211 checked212 checked213

private theorem checked22 : adaptiveCoverCheck 1 cell22 = true := by
  exact adaptiveCoverCheck_succ_of_children 0 cell22
    checked220 checked221 checked222 checked223

private theorem checked23 : adaptiveCoverCheck 1 cell23 = true := by
  exact adaptiveCoverCheck_succ_of_children 0 cell23
    checked230 checked231 checked232 checked233

private theorem checked30 : adaptiveCoverCheck 1 cell30 = true := by
  exact adaptiveCoverCheck_succ_of_children 0 cell30
    checked300 checked301 checked302 checked303

private theorem checked31 : adaptiveCoverCheck 1 cell31 = true := by
  exact adaptiveCoverCheck_succ_of_children 0 cell31
    checked310 checked311 checked312 checked313

private theorem checked32 : adaptiveCoverCheck 1 cell32 = true := by
  exact adaptiveCoverCheck_succ_of_children 0 cell32
    checked320 checked321 checked322 checked323

private theorem checked33 : adaptiveCoverCheck 1 cell33 = true := by
  exact adaptiveCoverCheck_succ_of_children 0 cell33
    checked330 checked331 checked332 checked333

private theorem checked0 : adaptiveCoverCheck 2 cell0 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell0
    checked00 checked01 checked02 checked03

private theorem checked1 : adaptiveCoverCheck 2 cell1 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell1
    checked10 checked11 checked12 checked13

private theorem checked2 : adaptiveCoverCheck 2 cell2 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell2
    checked20 checked21 checked22 checked23

private theorem checked3 : adaptiveCoverCheck 2 cell3 = true := by
  exact adaptiveCoverCheck_succ_of_children 1 cell3
    checked30 checked31 checked32 checked33

private theorem checkedRoot : adaptiveCoverCheck 3 cellRoot = true := by
  exact adaptiveCoverCheck_succ_of_children 2 cellRoot
    checked0 checked1 checked2 checked3

end CoverCertificate4ecdb55cf7

theorem e24KC2PhiBelowLeaf33233_c2_c2_c3_c3_c2_c3 :
    adaptiveCoverCheck 3 (childHH (childHL (childHH phiBelowCell33233223))) = true := by
  exact CoverCertificate4ecdb55cf7.checkedRoot

end

end PartE
end GerverSofa

end

end

end

end

end
