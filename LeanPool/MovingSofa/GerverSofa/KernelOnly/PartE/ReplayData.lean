/-
Copyright (c) 2026 Dawid Trela and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dawid Trela, Lean Pool contributors
-/
module

public import LeanPool.MovingSofa.GerverSofa.KernelOnly.PartE.ClosedGrid
import LeanPool.MovingSofa.KernelCertificate -- shake: keep

/-!
# Checked rectangles for the Gerver subdivision

Each index stores covering rectangles for one certificate bundle.
Lean checks the selected residual endpoint for every rectangle. The index proposes a
rectangle, and the original certificate verifies containment before using it.
-/

@[expose] public section

noncomputable section

open GerverSofa.PartE.FixedPointResiduals.BinaryGrid.ShortTaylor.DyadicReplay

namespace GerverSofa.PartE.ReplayData.Bundle001

/-- Verified rectangles indexed by the lower endpoints of the subdivision cells. -/
def cover : RectangleCover :=
  .splitTheta 679934175 (.splitPhi 32799457 (.splitTheta 605655652 (.splitTheta 568516390
    (.splitTheta 510027366 (.splitTheta 456340275 (.splitTheta 429496729 (.splitPhi 26239565
    (.covered .secondPositive ⟨20991652, 27551545⟩ ⟨429496729, 456340276⟩) (.covered
    .secondPositive ⟨27551544, 34111436⟩ ⟨429496729, 456340276⟩)) (.splitPhi 24927587 (.covered
    .secondPositive ⟨20991652, 26239566⟩ ⟨456340275, 483183821⟩) (.splitPhi 28863522 (.covered
    .secondPositive ⟨26239565, 30175501⟩ ⟨456340275, 483183821⟩) (.covered .secondPositive
    ⟨30175500, 34111436⟩ ⟨456340275, 483183821⟩)))) (.splitPhi 24927587 (.splitPhi 22303630
    (.splitTheta 483183820 (.covered .secondPositive ⟨20991652, 23615610⟩ ⟨483183820,
    510027367⟩) .empty) (.splitTheta 483183820 (.covered .secondPositive ⟨23615609, 26239566⟩
    ⟨483183820, 510027367⟩) .empty)) (.splitPhi 27551544 (.covered .secondPositive ⟨26239565,
    28863523⟩ ⟨483183820, 510027367⟩) (.splitPhi 30175500 (.covered .secondPositive ⟨28863522,
    31487479⟩ ⟨483183820, 510027367⟩) .empty)))) (.splitPhi 23488102 (.splitPhi 13421772
    (.splitTheta 554232059 (.splitPhi 0 .empty (.covered .firstPositive ⟨13421772, 20132660⟩
    ⟨548518326, 559945792⟩)) (.splitPhi 0 .empty (.covered .firstPositive ⟨13421772, 20132660⟩
    ⟨559945791, 571373257⟩))) (.splitTheta 559945791 (.splitTheta 554232059 .empty (.covered
    .secondPositive ⟨20132659, 26843546⟩ ⟨559945791, 562802658⟩)) (.splitTheta 562802657
    (.covered .secondPositive ⟨20132659, 26843546⟩ ⟨562802657, 565659525⟩) (.splitTheta
    565659524 (.covered .secondPositive ⟨20132659, 26843546⟩ ⟨565659524, 568516391⟩) (.covered
    .secondPositive ⟨20132659, 26843546⟩ ⟨568516390, 571373257⟩))))) (.splitTheta 557088925
    (.splitTheta 551375192 (.splitTheta 548518326 (.covered .secondPositive ⟨26843545, 33554433⟩
    ⟨548518326, 551375193⟩) (.covered .secondPositive ⟨26843545, 33554433⟩ ⟨551375192,
    554232060⟩)) (.splitTheta 554232059 (.covered .secondPositive ⟨26843545, 33554433⟩
    ⟨554232059, 557088926⟩) (.covered .secondPositive ⟨26843545, 33554433⟩ ⟨557088925,
    559945792⟩))) (.splitTheta 559945791 (.covered .secondPositive ⟨26843545, 33554433⟩
    ⟨559945791, 562802658⟩) (.splitPhi 26843545 (.covered .secondPositive ⟨26843545, 30198989⟩
    ⟨562802657, 574230123⟩) (.covered .secondPositive ⟨30198988, 33554433⟩ ⟨562802657,
    571373257⟩)))))) (.splitPhi 23488102 (.splitPhi 13421772 (.splitTheta 582800721 (.splitPhi 0
    .empty (.covered .firstPositive ⟨13421772, 20132660⟩ ⟨571373256, 588514455⟩)) (.splitPhi 0
    .empty (.covered .firstPositive ⟨13421772, 20132660⟩ ⟨588514454, 611369385⟩))) (.splitTheta
    588514454 (.splitTheta 571373256 (.covered .secondPositive ⟨20132659, 26843546⟩ ⟨571373256,
    574230123⟩) (.splitPhi 20132659 (.covered .firstPositive ⟨20132659, 23488103⟩ ⟨574230122,
    591371321⟩) (.splitTheta 579943855 (.covered .secondPositive ⟨23488102, 26843546⟩
    ⟨574230122, 582800722⟩) (.covered .firstPositive ⟨23488102, 26843546⟩ ⟨582800721,
    591371321⟩)))) (.splitTheta 594228186 (.splitTheta 591371320 (.splitTheta 590558003 .empty
    (.covered .firstPositive ⟨20132659, 26843546⟩ ⟨591371320, 594228187⟩)) (.covered
    .firstPositive ⟨20132659, 26843546⟩ ⟨594228186, 597085054⟩)) (.splitTheta 599941919
    (.splitTheta 597085053 (.covered .firstPositive ⟨20132659, 26843546⟩ ⟨597085053, 599941920⟩)
    (.covered .firstPositive ⟨20132659, 26843546⟩ ⟨599941919, 602798786⟩)) (.splitTheta
    602798785 (.covered .firstPositive ⟨20132659, 26843546⟩ ⟨602798785, 605655653⟩) .empty)))))
    (.splitPhi 26843545 (.splitTheta 588514454 (.splitTheta 579943855 (.splitTheta 571373256
    (.covered .secondPositive ⟨26843545, 30198989⟩ ⟨562802657, 574230123⟩) (.covered
    .secondPositive ⟨26843545, 30198989⟩ ⟨574230122, 582800722⟩)) (.covered .secondPositive
    ⟨26843545, 30198989⟩ ⟨582800721, 591371321⟩)) (.splitTheta 594228186 (.covered
    .secondPositive ⟨26843545, 30198989⟩ ⟨591371320, 597085054⟩) (.splitTheta 599941919
    (.covered .secondPositive ⟨26843545, 30198989⟩ ⟨597085053, 602798786⟩) (.covered
    .secondPositive ⟨26843545, 30198989⟩ ⟨602798785, 608512519⟩)))) (.splitTheta 585657588
    (.splitTheta 577086989 (.covered .secondPositive ⟨30198988, 33554433⟩ ⟨571373256,
    579943856⟩) (.covered .secondPositive ⟨30198988, 33554433⟩ ⟨579943855, 588514455⟩))
    (.splitTheta 597085053 (.splitTheta 591371320 (.covered .secondPositive ⟨30198988, 33554433⟩
    ⟨588514454, 594228187⟩) (.covered .secondPositive ⟨30198988, 33554433⟩ ⟨594228186,
    599941920⟩)) (.splitTheta 602798785 (.covered .secondPositive ⟨30198988, 33554433⟩
    ⟨599941919, 605655653⟩) .empty)))))) (.splitPhi 26843545 (.splitPhi 20132659 (.splitPhi
    13421772 (.splitPhi 0 .empty (.splitTheta 628510582 (.covered .firstPositive ⟨13421772,
    20132660⟩ ⟨611369384, 634224315⟩) (.splitTheta 657079245 (.covered .firstPositive ⟨13421772,
    20132660⟩ ⟨634224314, 662792978⟩) (.covered .firstPositive ⟨13421772, 20132660⟩ ⟨662792977,
    685647909⟩)))) (.splitTheta 639938047 (.splitTheta 622796849 .empty (.splitTheta 628510582
    .empty (.covered .firstPositive ⟨20132659, 26843546⟩ ⟨634224314, 645651781⟩))) (.splitTheta
    662792977 (.splitTheta 651365512 (.covered .firstPositive ⟨20132659, 26843546⟩ ⟨645651780,
    657079246⟩) (.covered .firstPositive ⟨20132659, 26843546⟩ ⟨657079245, 668506711⟩)) (.covered
    .firstPositive ⟨20132659, 26843546⟩ ⟨668506710, 685647909⟩)))) (.splitTheta 639938047
    (.splitTheta 619939983 (.splitPhi 23615609 (.splitPhi 22303630 (.covered .firstPositive
    ⟨20991652, 23615610⟩ ⟨617401548, 644245095⟩) .empty) (.splitTheta 611369384 .empty
    (.splitTheta 614226250 .empty (.covered .firstPositive ⟨26843545, 30198989⟩ ⟨617083117,
    622796850⟩)))) (.splitTheta 631367448 (.splitTheta 625653716 (.covered .firstPositive
    ⟨26843545, 30198989⟩ ⟨622796849, 628510583⟩) (.covered .firstPositive ⟨26843545, 30198989⟩
    ⟨628510582, 634224315⟩)) (.covered .firstPositive ⟨26843545, 30198989⟩ ⟨634224314,
    642794914⟩))) (.splitPhi 26239565 (.splitTheta 644245094 (.splitPhi 22303630 (.covered
    .firstPositive ⟨20991652, 23615610⟩ ⟨644245094, 671088641⟩) .empty) (.splitPhi 23615609
    (.covered .firstPositive ⟨20991652, 24927588⟩ ⟨671088640, 697932186⟩) (.covered
    .firstPositive ⟨24927587, 27551545⟩ ⟨671088640, 697932186⟩))) (.splitTheta 659936111
    (.splitTheta 648508646 (.covered .firstPositive ⟨26843545, 30198989⟩ ⟨642794913, 651365513⟩)
    (.covered .firstPositive ⟨26843545, 30198989⟩ ⟨651365512, 662792978⟩)) (.covered
    .firstPositive ⟨26843545, 30198989⟩ ⟨662792977, 674220443⟩))))) (.splitTheta 634224314
    (.splitTheta 627082149 (.splitTheta 619939983 .empty (.splitTheta 625653716 (.splitTheta
    622796849 .empty (.covered .secondPositive ⟨30198988, 33554433⟩ ⟨625653716, 627082150⟩))
    (.covered .secondPositive ⟨30198988, 33554433⟩ ⟨627082149, 628510583⟩))) (.splitTheta
    629939015 (.splitTheta 628510582 (.covered .secondPositive ⟨30198988, 33554433⟩ ⟨628510582,
    629939016⟩) (.covered .secondPositive ⟨30198988, 33554433⟩ ⟨629939015, 631367449⟩))
    (.splitTheta 631367448 (.covered .secondPositive ⟨30198988, 33554433⟩ ⟨631367448,
    632795882⟩) (.splitTheta 632795881 (.covered .secondPositive ⟨30198988, 33554433⟩
    ⟨632795881, 634224315⟩) (.covered .secondPositive ⟨30198988, 33554433⟩ ⟨634224314,
    635652749⟩))))) (.splitTheta 644223346 (.splitTheta 642794913 (.splitPhi 30198988 (.covered
    .firstPositive ⟨30198988, 31876711⟩ ⟨635652748, 644223347⟩) (.splitTheta 639938047 (.covered
    .secondPositive ⟨31876710, 33554433⟩ ⟨635652748, 641366481⟩) (.covered .firstPositive
    ⟨31876710, 33554433⟩ ⟨641366480, 644223347⟩))) (.covered .firstPositive ⟨30198988, 33554433⟩
    ⟨644223346, 645651781⟩)) (.splitTheta 649937079 (.splitTheta 647080213 (.splitTheta
    645651780 (.covered .firstPositive ⟨30198988, 33554433⟩ ⟨645651780, 647080214⟩) (.covered
    .firstPositive ⟨30198988, 33554433⟩ ⟨647080213, 648508647⟩)) (.splitTheta 648508646
    (.covered .firstPositive ⟨30198988, 33554433⟩ ⟨648508646, 649937080⟩) (.covered
    .firstPositive ⟨30198988, 33554433⟩ ⟨649937079, 651365513⟩))) (.splitTheta 659936111 .empty
    (.splitTheta 662792977 .empty (.splitTheta 668506710 (.covered .firstPositive ⟨30198988,
    33554433⟩ ⟨665649844, 671363577⟩) .empty)))))))) (.splitPhi 38587596 (.splitTheta 627082149
    (.splitTheta 597085053 (.splitPhi 33554432 (.splitTheta 574230122 (.splitTheta 557088925
    (.covered .secondPositive ⟨33554432, 36909876⟩ ⟨548518326, 559945792⟩) (.splitTheta
    565659524 (.covered .secondPositive ⟨33554432, 36909876⟩ ⟨559945791, 568516391⟩) (.covered
    .secondPositive ⟨33554432, 36909876⟩ ⟨568516390, 577086990⟩))) (.splitTheta 585657588
    (.splitTheta 579943855 (.covered .secondPositive ⟨33554432, 36909876⟩ ⟨577086989,
    582800722⟩) (.covered .secondPositive ⟨33554432, 36909876⟩ ⟨582800721, 588514455⟩))
    (.splitTheta 591371320 (.covered .secondPositive ⟨33554432, 36909876⟩ ⟨588514454,
    594228187⟩) (.covered .secondPositive ⟨33554432, 36909876⟩ ⟨594228186, 599941920⟩))))
    (.splitTheta 554232059 (.splitTheta 456340275 (.splitTheta 429496729 (.covered
    .secondPositive ⟨34111435, 39359349⟩ ⟨429496729, 456340276⟩) (.splitPhi 35423413 (.covered
    .secondPositive ⟨34111435, 36735393⟩ ⟨456340275, 483183821⟩) (.covered .firstNegative
    ⟨36735392, 39359349⟩ ⟨456340275, 483183821⟩))) (.splitPhi 36735392 .empty (.covered
    .firstNegative ⟨36909875, 40265319⟩ ⟨548518326, 557088926⟩))) (.splitTheta 577086989
    (.splitTheta 562802657 (.covered .firstNegative ⟨36909875, 40265319⟩ ⟨557088925, 565659525⟩)
    (.splitTheta 571373256 (.covered .secondPositive ⟨36909875, 40265319⟩ ⟨565659524,
    574230123⟩) (.covered .secondPositive ⟨36909875, 40265319⟩ ⟨574230122, 579943856⟩)))
    (.splitTheta 588514454 (.splitTheta 582800721 (.covered .secondPositive ⟨36909875, 40265319⟩
    ⟨579943855, 585657589⟩) (.covered .secondPositive ⟨36909875, 40265319⟩ ⟨585657588,
    591371321⟩)) .empty)))) (.splitTheta 618511550 (.splitTheta 611369384 (.splitPhi 33554432
    .empty (.splitTheta 605655652 .empty (.splitTheta 608512518 .empty (.covered .secondPositive
    ⟨36909875, 40265319⟩ ⟨611369384, 612797818⟩)))) (.splitTheta 614226250 (.splitTheta
    612797817 (.covered .secondPositive ⟨36909875, 40265319⟩ ⟨612797817, 614226251⟩) (.splitPhi
    33554432 .empty (.covered .secondPositive ⟨36909875, 40265319⟩ ⟨614226250, 615654685⟩)))
    (.splitTheta 615654684 (.covered .secondPositive ⟨36909875, 40265319⟩ ⟨615654684,
    617083118⟩) (.splitTheta 617083117 (.splitPhi 33554432 .empty (.covered .secondPositive
    ⟨36909875, 40265319⟩ ⟨617083117, 618511551⟩)) (.covered .secondPositive ⟨36909875, 40265319⟩
    ⟨618511550, 619939984⟩))))) (.splitPhi 35232153 (.splitTheta 622796849 (.splitTheta
    619939983 (.covered .secondPositive ⟨33554432, 36909876⟩ ⟨619939983, 621368417⟩)
    (.splitTheta 621368416 (.covered .secondPositive ⟨33554432, 36909876⟩ ⟨621368416,
    622796850⟩) (.covered .secondPositive ⟨33554432, 36909876⟩ ⟨622796849, 624225283⟩)))
    (.splitTheta 624225282 (.covered .secondPositive ⟨33554432, 36909876⟩ ⟨624225282,
    625653717⟩) (.splitTheta 625653716 (.covered .secondPositive ⟨33554432, 36909876⟩
    ⟨625653716, 627082150⟩) (.covered .secondPositive ⟨33554432, 36909876⟩ ⟨627082149,
    628510583⟩)))) (.splitTheta 621368416 (.splitTheta 619939983 (.covered .secondPositive
    ⟨36909875, 40265319⟩ ⟨619939983, 621368417⟩) (.covered .secondPositive ⟨36909875, 40265319⟩
    ⟨621368416, 622796850⟩)) (.splitPhi 36909875 (.covered .secondPositive ⟨36909875, 38587597⟩
    ⟨622796849, 628510583⟩) (.covered .secondPositive ⟨38587596, 40265319⟩ ⟨622796849,
    628510583⟩)))))) (.splitPhi 35232153 (.splitTheta 642794913 (.splitTheta 634224314
    (.splitTheta 628510582 (.covered .secondPositive ⟨33554432, 36909876⟩ ⟨628510582,
    629939016⟩) (.splitPhi 33554432 (.covered .secondPositive ⟨33554432, 35232154⟩ ⟨629939015,
    635652749⟩) (.covered .secondPositive ⟨35232153, 36909876⟩ ⟨629939015, 635652749⟩)))
    (.splitPhi 33554432 (.splitTheta 638509614 (.covered .secondPositive ⟨33554432, 35232154⟩
    ⟨635652748, 639938048⟩) (.covered .secondPositive ⟨33554432, 35232154⟩ ⟨639938047,
    644223347⟩)) (.splitTheta 638509614 (.covered .secondPositive ⟨35232153, 36909876⟩
    ⟨635652748, 639938048⟩) (.covered .secondPositive ⟨35232153, 36909876⟩ ⟨639938047,
    644223347⟩)))) (.splitPhi 33554432 (.splitTheta 652793945 (.splitTheta 647080213 (.covered
    .secondPositive ⟨33554432, 35232154⟩ ⟨644223346, 648508647⟩) (.splitTheta 649937079
    (.covered .secondPositive ⟨33554432, 35232154⟩ ⟨648508646, 651365513⟩) (.covered
    .secondPositive ⟨33554432, 35232154⟩ ⟨651365512, 654222379⟩))) (.splitTheta 658507678
    (.splitTheta 655650812 (.covered .secondPositive ⟨33554432, 35232154⟩ ⟨654222378,
    657079246⟩) (.covered .firstPositive ⟨33554432, 35232154⟩ ⟨657079245, 659936112⟩))
    (.splitTheta 661364544 (.covered .firstPositive ⟨33554432, 35232154⟩ ⟨659936111, 662792978⟩)
    (.covered .firstPositive ⟨33554432, 35232154⟩ ⟨662792977, 665649845⟩)))) (.splitTheta
    651365512 (.splitTheta 645651780 (.covered .secondPositive ⟨35232153, 36909876⟩ ⟨644223346,
    647080214⟩) (.splitTheta 648508646 (.covered .secondPositive ⟨35232153, 36909876⟩
    ⟨647080213, 649937080⟩) (.covered .secondPositive ⟨35232153, 36909876⟩ ⟨649937079,
    652793946⟩))) (.splitTheta 657079245 (.splitTheta 654222378 (.covered .secondPositive
    ⟨35232153, 36909876⟩ ⟨652793945, 655650813⟩) (.covered .secondPositive ⟨35232153, 36909876⟩
    ⟨655650812, 658507679⟩)) .empty)))) (.splitPhi 36909875 (.splitTheta 642794913 (.splitTheta
    635652748 (.splitTheta 631367448 (.covered .secondPositive ⟨36909875, 38587597⟩ ⟨628510582,
    632795882⟩) (.covered .secondPositive ⟨36909875, 38587597⟩ ⟨632795881, 637081182⟩))
    (.splitTheta 639938047 (.covered .secondPositive ⟨36909875, 38587597⟩ ⟨637081181,
    641366481⟩) (.covered .secondPositive ⟨36909875, 38587597⟩ ⟨641366480, 644223347⟩)))
    (.splitTheta 651365512 (.splitTheta 645651780 (.covered .secondPositive ⟨36909875, 38587597⟩
    ⟨644223346, 647080214⟩) (.splitTheta 648508646 (.covered .secondPositive ⟨36909875,
    38587597⟩ ⟨647080213, 649937080⟩) (.covered .secondPositive ⟨36909875, 38587597⟩ ⟨649937079,
    652793946⟩))) (.splitTheta 655650812 (.splitTheta 654222378 (.covered .secondPositive
    ⟨36909875, 38587597⟩ ⟨652793945, 655650813⟩) .empty) .empty))) (.splitTheta 644223346
    (.splitTheta 635652748 (.splitTheta 631367448 (.covered .secondPositive ⟨38587596, 40265319⟩
    ⟨628510582, 632795882⟩) (.covered .secondPositive ⟨38587596, 40265319⟩ ⟨632795881,
    637081182⟩)) (.splitTheta 638509614 (.covered .secondPositive ⟨38587596, 40265319⟩
    ⟨637081181, 639938048⟩) (.splitTheta 641366480 (.covered .secondPositive ⟨38587596,
    40265319⟩ ⟨639938047, 642794914⟩) (.covered .secondPositive ⟨38587596, 40265319⟩ ⟨642794913,
    645651781⟩)))) (.splitTheta 652793945 (.splitTheta 647080213 (.covered .secondPositive
    ⟨38587596, 40265319⟩ ⟨645651780, 648508647⟩) (.splitTheta 649937079 (.covered
    .secondPositive ⟨38587596, 40265319⟩ ⟨648508646, 651365513⟩) .empty)) .empty)))))
    (.splitTheta 628510582 (.splitPhi 43620761 (.splitTheta 597085053 (.splitTheta 582800721
    (.splitTheta 565659524 (.splitTheta 554232059 (.covered .firstNegative ⟨40265318, 46976205⟩
    ⟨548518326, 559945792⟩) .empty) (.splitTheta 577086989 .empty (.covered .firstNegative
    ⟨40265318, 46976205⟩ ⟨582800721, 585657589⟩))) (.splitTheta 588514454 (.splitTheta 585657588
    (.covered .firstNegative ⟨40265318, 46976205⟩ ⟨585657588, 588514455⟩) (.covered
    .firstNegative ⟨40265318, 46976205⟩ ⟨588514454, 591371321⟩)) (.splitTheta 591371320
    (.covered .firstNegative ⟨40265318, 46976205⟩ ⟨591371320, 594228187⟩) (.splitTheta 594228186
    (.covered .firstNegative ⟨40265318, 46976205⟩ ⟨594228186, 597085054⟩) (.covered
    .firstNegative ⟨40265318, 46976205⟩ ⟨597085053, 599941920⟩))))) (.splitPhi 40265318
    (.splitTheta 611369384 (.splitTheta 605655652 (.covered .firstNegative ⟨40265318, 43620762⟩
    ⟨599941919, 608512519⟩) (.covered .firstNegative ⟨40265318, 43620762⟩ ⟨608512518,
    614226251⟩)) (.splitTheta 617083117 (.covered .firstNegative ⟨40265318, 43620762⟩
    ⟨614226250, 619939984⟩) (.splitTheta 622796849 (.covered .firstNegative ⟨40265318, 43620762⟩
    ⟨619939983, 625653717⟩) .empty))) (.splitTheta 614226250 (.covered .firstNegative ⟨43620761,
    46976205⟩ ⟨599941919, 617083118⟩) (.covered .firstNegative ⟨43620761, 46976205⟩ ⟨617083117,
    631367449⟩)))) (.splitPhi 53687091 (.splitTheta 588514454 (.splitTheta 565659524 (.splitPhi
    46976204 (.covered .firstNegative ⟨46976204, 53687092⟩ ⟨548518326, 571373257⟩) (.covered
    .firstNegative ⟨53687091, 67108865⟩ ⟨548518326, 571373257⟩)) (.splitPhi 46976204 (.covered
    .firstNegative ⟨46976204, 53687092⟩ ⟨571373256, 594228187⟩) (.covered .firstNegative
    ⟨53687091, 67108865⟩ ⟨571373256, 594228187⟩))) (.splitTheta 605655652 (.splitPhi 46976204
    (.covered .firstNegative ⟨46976204, 53687092⟩ ⟨594228186, 611369385⟩) .empty) (.splitTheta
    617083117 (.splitPhi 46976204 (.covered .firstNegative ⟨46976204, 53687092⟩ ⟨611369384,
    622796850⟩) .empty) (.splitPhi 46976204 (.covered .firstNegative ⟨46976204, 53687092⟩
    ⟨622796849, 634224315⟩) .empty)))) (.splitPhi 67108864 (.splitTheta 594228186 (.covered
    .firstNegative ⟨67108864, 80530637⟩ ⟨548518326, 605655653⟩) (.covered .firstNegative
    ⟨67108864, 80530637⟩ ⟨605655652, 639938048⟩)) (.splitPhi 80530636 (.splitTheta 571373256
    (.covered .firstNegative ⟨80530636, 107374183⟩ ⟨548518326, 594228187⟩) (.covered
    .firstNegative ⟨80530636, 107374183⟩ ⟨594228186, 639938048⟩)) (.splitPhi 107374182 .empty
    (.covered .firstNegative ⟨161061273, 214748365⟩ ⟨411388744, 548518327⟩)))))) (.splitPhi
    41943040 (.splitTheta 647080213 (.splitTheta 641366480 (.splitTheta 637081181 .empty
    (.splitTheta 639938047 (.covered .firstNegative ⟨40265318, 43620762⟩ ⟨639938047, 641366481⟩)
    (.covered .firstNegative ⟨40265318, 43620762⟩ ⟨641366480, 642794914⟩))) (.splitTheta
    644223346 (.splitTheta 642794913 (.covered .firstNegative ⟨40265318, 43620762⟩ ⟨642794913,
    644223347⟩) (.covered .firstNegative ⟨40265318, 43620762⟩ ⟨644223346, 645651781⟩))
    (.splitTheta 645651780 (.covered .firstNegative ⟨40265318, 43620762⟩ ⟨645651780, 647080214⟩)
    (.covered .firstNegative ⟨40265318, 43620762⟩ ⟨647080213, 648508647⟩)))) (.splitPhi 40265318
    (.splitTheta 654222378 (.splitTheta 651365512 (.covered .firstNegative ⟨40265318, 41943041⟩
    ⟨648508646, 652793946⟩) (.covered .firstNegative ⟨40265318, 41943041⟩ ⟨652793945,
    655650813⟩)) (.splitTheta 657079245 (.covered .firstNegative ⟨40265318, 41943041⟩
    ⟨655650812, 658507679⟩) (.splitTheta 659936111 (.covered .firstNegative ⟨40265318, 41943041⟩
    ⟨658507678, 661364545⟩) .empty))) (.splitTheta 655650812 (.covered .firstNegative ⟨41943040,
    43620762⟩ ⟨648508646, 657079246⟩) (.covered .firstNegative ⟨41943040, 43620762⟩ ⟨657079245,
    662792978⟩)))) (.splitTheta 639938047 (.splitPhi 43620761 (.covered .firstNegative
    ⟨43620761, 46976205⟩ ⟨631367448, 642794914⟩) (.covered .firstNegative ⟨46976204, 53687092⟩
    ⟨634224314, 645651781⟩)) (.splitTheta 648508646 (.splitPhi 43620761 (.covered .firstNegative
    ⟨43620761, 46976205⟩ ⟨642794913, 651365513⟩) .empty) (.splitPhi 43620761 (.splitTheta
    657079245 (.covered .firstNegative ⟨43620761, 46976205⟩ ⟨651365512, 659936112⟩) .empty)
    .empty))))))) (.splitTheta 765041049 (.splitPhi 39031354 (.splitTheta 751619276 (.splitPhi
    30175500 (.splitTheta 697932185 (.splitPhi 24927587 (.covered .firstPositive ⟨20991652,
    26239566⟩ ⟨697932185, 724775732⟩) (.splitPhi 27551544 (.covered .firstPositive ⟨26239565,
    28863523⟩ ⟨697932185, 724775732⟩) .empty)) (.splitTheta 724775731 (.splitPhi 26239565
    (.covered .firstPositive ⟨20991652, 27551545⟩ ⟨724775731, 751619277⟩) (.splitPhi 28863522
    (.covered .firstPositive ⟨27551544, 30175501⟩ ⟨724775731, 751619277⟩) .empty)) (.splitPhi
    27551544 (.splitPhi 20991652 .empty (.covered .firstPositive ⟨23615609, 28863523⟩
    ⟨751619276, 778462823⟩)) (.covered .firstPositive ⟨28863522, 31487479⟩ ⟨751619276,
    778462823⟩)))) (.covered .firstPositive ⟨38047370, 39359349⟩ ⟨751619276, 758330164⟩))
    (.splitTheta 758330163 (.covered .firstPositive ⟨38047370, 39359349⟩ ⟨758330163, 765041050⟩)
    (.covered .firstPositive ⟨38703359, 39359349⟩ ⟨765041049, 771751937⟩))) (.splitPhi 42543218
    (.splitTheta 721839718 (.splitTheta 718064844 (.splitPhi 42144366 .empty (.covered
    .firstNegative ⟨42144366, 42942071⟩ ⟨718064844, 718484276⟩)) (.splitPhi 42144366
    (.splitTheta 720581427 (.splitTheta 719742566 (.splitTheta 718903705 (.splitTheta 718484275
    (.covered .firstNegative ⟨42144366, 42543219⟩ ⟨718484275, 719323137⟩) .empty) (.splitTheta
    719323136 (.covered .firstNegative ⟨42144366, 42543219⟩ ⟨719323136, 720161997⟩) .empty))
    (.splitTheta 720161996 (.covered .firstNegative ⟨42144366, 42543219⟩ ⟨720161996, 721000858⟩)
    .empty)) (.splitTheta 721420288 (.splitTheta 721000857 (.covered .firstNegative ⟨42144366,
    42543219⟩ ⟨721000857, 721839719⟩) .empty) .empty)) (.splitTheta 720161996 (.covered
    .firstNegative ⟨42543218, 42942071⟩ ⟨718484275, 720581428⟩) (.covered .firstNegative
    ⟨42543218, 42942071⟩ ⟨720581427, 722259149⟩)))) (.splitTheta 723517440 (.splitPhi 42144366
    (.splitTheta 722678579 (.splitTheta 722259148 .empty (.covered .firstNegative ⟨42144366,
    42543219⟩ ⟨722678579, 723098010⟩)) (.splitTheta 723098009 .empty (.covered .firstNegative
    ⟨42144366, 42543219⟩ ⟨723517440, 723936871⟩))) (.covered .firstNegative ⟨42543218, 42942071⟩
    ⟨722259148, 723936871⟩)) (.splitPhi 42343792 (.splitTheta 723936870 .empty (.splitTheta
    724356300 (.splitPhi 42144366 .empty (.covered .firstNegative ⟨42144366, 42543219⟩
    ⟨724356300, 724566017⟩)) (.covered .firstNegative ⟨42144366, 42543219⟩ ⟨724566016,
    724775732⟩))) (.covered .firstNegative ⟨42543218, 42942071⟩ ⟨723936870, 724775732⟩))))
    (.splitPhi 42942070 (.splitTheta 720581427 (.splitTheta 718903705 (.covered .firstNegative
    ⟨42942070, 43739775⟩ ⟨718064844, 719742567⟩) (.covered .firstNegative ⟨42942070, 43739775⟩
    ⟨719742566, 721420289⟩)) (.splitTheta 722259148 (.covered .firstNegative ⟨42942070,
    43739775⟩ ⟨721420288, 723098010⟩) (.covered .firstNegative ⟨42942070, 43739775⟩ ⟨723098009,
    724775732⟩))) (.splitTheta 721420288 (.covered .firstNegative ⟨43739774, 45335184⟩
    ⟨721420288, 723098010⟩) (.covered .firstNegative ⟨43739774, 45335184⟩ ⟨723098009,
    724775732⟩))))) (.splitTheta 805306368 (.splitTheta 778462822 (.splitPhi 30175500 (.splitPhi
    28863522 (.covered .firstPositive ⟨23615609, 30175501⟩ ⟨778462822, 805306369⟩) .empty)
    (.covered .firstPositive ⟨38703359, 39359349⟩ ⟨771751936, 778462823⟩)) (.splitPhi 30175500
    (.splitPhi 23615609 .empty (.covered .firstPositive ⟨26239565, 31487479⟩ ⟨805306368,
    832149914⟩)) (.covered .firstPositive ⟨38047370, 39359349⟩ ⟨805306368, 818728141⟩)))
    (.splitPhi 30175500 (.covered .firstPositive ⟨26239565, 31487479⟩ ⟨832149913, 858993460⟩)
    (.covered .firstPositive ⟨38047370, 39359349⟩ ⟨818728140, 832149914⟩))))

/-- The kernel verifies the selected residual endpoint for every rectangle. -/
theorem coverChecked : cover.check = true := by
  gerver_kernel_decide

end GerverSofa.PartE.ReplayData.Bundle001

namespace GerverSofa.PartE.ReplayData.Bundle002

/-- Verified rectangles indexed by the lower endpoints of the subdivision cells. -/
def cover : RectangleCover :=
  .splitPhi 45298483 (.splitTheta 834666496 (.splitTheta 799434342 (.splitTheta 729808896
    (.splitTheta 728131174 (.splitPhi 42343792 (.splitTheta 725404876 (.splitTheta 724985446
    (.splitTheta 724775731 (.covered .firstNegative ⟨42144366, 42543219⟩ ⟨724775731, 724985447⟩)
    (.covered .firstNegative ⟨42144366, 42543219⟩ ⟨724985446, 725195162⟩)) (.splitTheta
    725195161 (.covered .firstNegative ⟨42144366, 42543219⟩ ⟨725195161, 725404877⟩) (.covered
    .firstNegative ⟨42144366, 42543219⟩ ⟨725404876, 725614593⟩))) (.splitPhi 42144366
    (.splitTheta 726663168 (.splitTheta 725824307 (.covered .firstNegative ⟨42144366, 42343793⟩
    ⟨725614592, 726034023⟩) (.splitTheta 726243737 (.covered .firstNegative ⟨42144366, 42343793⟩
    ⟨726034022, 726453453⟩) (.covered .firstNegative ⟨42144366, 42343793⟩ ⟨726453452,
    726872884⟩))) (.splitTheta 727292313 (.splitTheta 727082598 (.covered .firstNegative
    ⟨42144366, 42343793⟩ ⟨726872883, 727292314⟩) .empty) .empty)) (.splitTheta 726453452
    (.covered .firstNegative ⟨42343792, 42543219⟩ ⟨725614592, 726663169⟩) (.splitTheta 727292313
    (.covered .firstNegative ⟨42343792, 42543219⟩ ⟨726663168, 727502029⟩) (.covered
    .firstNegative ⟨42343792, 42543219⟩ ⟨727502028, 728340890⟩))))) (.splitTheta 726453452
    (.splitPhi 42543218 (.splitTheta 725614592 (.covered .firstNegative ⟨42543218, 42942071⟩
    ⟨724775731, 726034023⟩) (.covered .firstNegative ⟨42543218, 42942071⟩ ⟨726034022,
    726872884⟩)) (.splitPhi 42942070 .empty (.splitTheta 724775731 .empty (.covered
    .firstNegative ⟨43739774, 45335184⟩ ⟨726453452, 727292314⟩)))) (.splitTheta 727292313
    (.splitPhi 42543218 (.covered .firstNegative ⟨42543218, 42942071⟩ ⟨726872883, 727711745⟩)
    (.splitPhi 42942070 .empty (.covered .firstNegative ⟨43739774, 45335184⟩ ⟨727292313,
    728131175⟩))) (.splitPhi 42543218 (.covered .firstNegative ⟨42543218, 42942071⟩ ⟨727711744,
    728550605⟩) (.splitPhi 42942070 .empty (.covered .firstNegative ⟨43739774, 45335184⟩
    ⟨728131174, 728970036⟩)))))) (.splitPhi 42244079 (.splitTheta 729074892 (.splitTheta
    728760320 (.splitTheta 728550604 (.splitTheta 728340889 .empty (.covered .firstNegative
    ⟨42144366, 42343793⟩ ⟨728550604, 728655463⟩)) (.splitTheta 728655462 (.covered
    .firstNegative ⟨42144366, 42343793⟩ ⟨728655462, 728760321⟩) (.covered .firstNegative
    ⟨42144366, 42343793⟩ ⟨728760320, 728865178⟩))) (.splitTheta 728865177 (.covered
    .firstNegative ⟨42144366, 42343793⟩ ⟨728865177, 728970036⟩) (.splitTheta 728970035 (.covered
    .firstNegative ⟨42144366, 42343793⟩ ⟨728970035, 729074893⟩) (.covered .firstNegative
    ⟨42144366, 42343793⟩ ⟨729074892, 729179751⟩)))) (.splitTheta 729179750 (.covered
    .firstNegative ⟨42144366, 42343793⟩ ⟨729179750, 729284609⟩) (.splitPhi 42144366 (.splitTheta
    729389465 (.covered .firstNegative ⟨42144366, 42244080⟩ ⟨729284608, 729494324⟩) (.splitTheta
    729599180 (.covered .firstNegative ⟨42144366, 42244080⟩ ⟨729494323, 729704039⟩) (.covered
    .firstNegative ⟨42144366, 42244080⟩ ⟨729704038, 729913754⟩))) (.splitTheta 729704038
    (.covered .firstNegative ⟨42244079, 42343793⟩ ⟨729284608, 729808897⟩) (.covered
    .firstNegative ⟨42244079, 42343793⟩ ⟨729808896, 730228327⟩))))) (.splitPhi 42343792
    (.splitTheta 728760320 (.covered .firstNegative ⟨42343792, 42543219⟩ ⟨728340889, 728970036⟩)
    (.splitTheta 729389465 (.covered .firstNegative ⟨42343792, 42543219⟩ ⟨728970035, 729599181⟩)
    (.covered .firstNegative ⟨42343792, 42543219⟩ ⟨729599180, 730018612⟩))) (.splitTheta
    728970035 (.splitPhi 42543218 .empty (.splitPhi 42942070 .empty (.covered .firstNegative
    ⟨43739774, 45335184⟩ ⟨728970035, 729808897⟩))) (.splitPhi 42543218 .empty (.splitPhi
    43340922 (.covered .firstNegative ⟨42942070, 43739775⟩ ⟨729808896, 730228327⟩) (.covered
    .firstNegative ⟨43739774, 45335184⟩ ⟨729808896, 730647757⟩))))))) (.splitTheta 730909900
    (.splitPhi 42194223 (.splitTheta 730647756 (.splitTheta 730228326 (.splitTheta 730018611
    (.covered .firstNegative ⟨42144366, 42244080⟩ ⟨729913753, 730123469⟩) .empty) .empty)
    (.splitTheta 730805043 (.splitTheta 730752614 (.covered .firstNegative ⟨42144366, 42244080⟩
    ⟨730752614, 730805044⟩) (.covered .firstNegative ⟨42144366, 42244080⟩ ⟨730805043,
    730857473⟩)) (.splitTheta 730857472 (.covered .firstNegative ⟨42144366, 42244080⟩
    ⟨730857472, 730909901⟩) (.covered .firstNegative ⟨42144366, 42244080⟩ ⟨730909900,
    730962330⟩)))) (.splitPhi 42244079 (.splitTheta 730123468 (.covered .firstNegative
    ⟨42244079, 42343793⟩ ⟨729808896, 730228327⟩) (.splitTheta 730542899 (.covered .firstNegative
    ⟨42244079, 42343793⟩ ⟨730228326, 730647757⟩) (.covered .firstNegative ⟨42244079, 42343793⟩
    ⟨730647756, 730962330⟩))) (.splitPhi 42543218 (.splitTheta 730228326 (.splitPhi 42343792
    (.covered .firstNegative ⟨42343792, 42543219⟩ ⟨730018611, 730438042⟩) .empty) (.splitPhi
    42343792 (.splitTheta 730647756 (.covered .firstNegative ⟨42343792, 42543219⟩ ⟨730438041,
    730857473⟩) .empty) .empty)) (.splitPhi 43340922 (.splitTheta 730228326 (.covered
    .firstNegative ⟨42942070, 43739775⟩ ⟨730228326, 730647757⟩) (.covered .firstNegative
    ⟨42942070, 43739775⟩ ⟨730647756, 731067188⟩)) (.covered .firstNegative ⟨43739774, 45335184⟩
    ⟨730647756, 731486618⟩))))) (.splitTheta 731434188 (.splitPhi 42194223 (.splitTheta
    731067187 (.splitTheta 730962329 (.covered .firstNegative ⟨42144366, 42244080⟩ ⟨730962329,
    731014759⟩) (.splitTheta 731014758 (.covered .firstNegative ⟨42144366, 42244080⟩ ⟨731014758,
    731067188⟩) (.covered .firstNegative ⟨42144366, 42244080⟩ ⟨731067187, 731119617⟩)))
    (.splitPhi 42144366 (.splitTheta 731276902 (.splitTheta 731172044 (.covered .firstNegative
    ⟨42144366, 42194224⟩ ⟨731119616, 731224474⟩) (.covered .firstNegative ⟨42144366, 42194224⟩
    ⟨731224473, 731329332⟩)) (.splitTheta 731381760 (.covered .firstNegative ⟨42144366,
    42194224⟩ ⟨731329331, 731434189⟩) .empty)) (.splitTheta 731329331 (.covered .firstNegative
    ⟨42194223, 42244080⟩ ⟨731119616, 731381761⟩) (.covered .firstNegative ⟨42194223, 42244080⟩
    ⟨731381760, 731486618⟩)))) (.splitPhi 42244079 (.splitTheta 731172044 (.covered
    .firstNegative ⟨42244079, 42343793⟩ ⟨730962329, 731276903⟩) (.covered .firstNegative
    ⟨42244079, 42343793⟩ ⟨731276902, 731486618⟩)) (.splitPhi 42343792 .empty (.splitPhi 42543218
    .empty (.covered .firstNegative ⟨42942070, 43739775⟩ ⟨731067187, 731486618⟩)))))
    (.splitTheta 798595481 (.splitPhi 41901306 (.splitTheta 751619276 (.covered .firstPositive
    ⟨41819308, 41983306⟩ ⟨751619276, 753296999⟩) (.covered .firstPositive ⟨41819308, 41983306⟩
    ⟨753296998, 754974721⟩)) (.covered .firstPositive ⟨42144366, 43739775⟩ ⟨798595481,
    799434343⟩)) (.covered .firstPositive ⟨42144366, 43739775⟩ ⟨799434342, 800273204⟩)))))
    (.splitPhi 42942070 (.splitTheta 802789785 (.splitTheta 801112064 (.splitTheta 800273203
    (.covered .firstPositive ⟨42144366, 43739775⟩ ⟨800273203, 801112065⟩) (.covered
    .firstPositive ⟨42144366, 43739775⟩ ⟨801112064, 801950925⟩)) (.splitTheta 801950924
    (.covered .firstPositive ⟨42144366, 43739775⟩ ⟨801950924, 802789786⟩) (.covered
    .firstPositive ⟨42144366, 43739775⟩ ⟨802789785, 803628647⟩))) (.splitTheta 832149913 .empty
    (.covered .firstPositive ⟨42144366, 43739775⟩ ⟨832149913, 835505357⟩))) (.splitTheta
    832988774 (.splitTheta 832149913 (.splitPhi 43739774 .empty (.covered .secondNegative
    ⟨43739774, 45335184⟩ ⟨832149913, 832988775⟩)) (.covered .secondNegative ⟨43739774, 45335184⟩
    ⟨832988774, 833827636⟩)) (.splitTheta 833827635 (.splitPhi 43739774 .empty (.covered
    .secondNegative ⟨43739774, 45335184⟩ ⟨833827635, 834666497⟩)) (.covered .secondNegative
    ⟨43739774, 45335184⟩ ⟨834666496, 835505357⟩))))) (.splitPhi 43620761 (.splitPhi 40265318
    (.splitPhi 26843545 (.splitPhi 13421772 (.splitPhi 0 .empty (.covered .firstPositive
    ⟨13421772, 26843546⟩ ⟨835112098, 858993460⟩)) (.covered .firstPositive ⟨26843545, 33554433⟩
    ⟨835112098, 855013233⟩)) (.splitPhi 33554432 (.splitTheta 845062665 (.splitTheta 841082438
    (.splitTheta 837102212 (.covered .firstPositive ⟨33554432, 40265319⟩ ⟨835112098, 838097269⟩)
    (.covered .firstPositive ⟨33554432, 40265319⟩ ⟨838097268, 842077496⟩)) (.covered
    .firstPositive ⟨33554432, 40265319⟩ ⟨842077495, 846057723⟩)) (.splitTheta 849042892
    (.covered .firstPositive ⟨33554432, 40265319⟩ ⟨846057722, 850037950⟩) (.covered
    .firstPositive ⟨33554432, 40265319⟩ ⟨850037949, 855013233⟩))) (.splitTheta 844067608
    (.splitTheta 838594797 (.splitTheta 837102212 (.splitTheta 835609627 (.covered
    .firstPositive ⟨40265318, 43620762⟩ ⟨835112098, 836107156⟩) (.covered .firstPositive
    ⟨40265318, 43620762⟩ ⟨836107155, 837599741⟩)) (.covered .firstPositive ⟨40265318, 43620762⟩
    ⟨837599740, 839092326⟩)) (.splitTheta 842077495 (.splitTheta 840087382 (.covered
    .firstPositive ⟨40265318, 43620762⟩ ⟨839092325, 840584911⟩) (.covered .firstPositive
    ⟨40265318, 43620762⟩ ⟨840584910, 842575024⟩)) (.covered .firstPositive ⟨40265318, 43620762⟩
    ⟨842575023, 844565138⟩))) (.splitTheta 848545364 (.splitTheta 846057722 (.covered
    .firstPositive ⟨40265318, 43620762⟩ ⟨844565137, 846555251⟩) (.covered .firstPositive
    ⟨40265318, 43620762⟩ ⟨846555250, 849042893⟩)) (.splitTheta 851033005 (.covered
    .firstPositive ⟨40265318, 43620762⟩ ⟨849042892, 851530535⟩) (.splitTheta 854018175 (.covered
    .firstPositive ⟨40265318, 43620762⟩ ⟨851530534, 854515705⟩) .empty)))))) (.splitTheta
    837183078 (.splitPhi 42144366 (.splitTheta 835505356 .empty (.covered .firstPositive
    ⟨42144366, 43739775⟩ ⟨835505356, 838860801⟩)) (.splitTheta 835609627 (.covered
    .secondNegative ⟨43620761, 45298484⟩ ⟨835112098, 835858392⟩) (.splitTheta 836355919
    (.covered .secondNegative ⟨43620761, 45298484⟩ ⟨835858391, 836604684⟩) (.covered
    .secondNegative ⟨43620761, 45298484⟩ ⟨836604683, 837350977⟩)))) (.splitTheta 845560194
    (.splitTheta 841082438 (.splitTheta 839092325 (.splitTheta 838097268 (.covered
    .secondNegative ⟨43620761, 45298484⟩ ⟨837350976, 838346034⟩) (.covered .secondNegative
    ⟨43620761, 45298484⟩ ⟨838346033, 839341090⟩)) (.splitTheta 840087382 (.covered
    .secondNegative ⟨43620761, 45298484⟩ ⟨839341089, 840336147⟩) (.covered .secondNegative
    ⟨43620761, 45298484⟩ ⟨840336146, 841331204⟩))) (.splitTheta 843072552 (.splitTheta 842077495
    (.covered .firstPositive ⟨43620761, 45298484⟩ ⟨841331203, 842326260⟩) (.covered
    .firstPositive ⟨43620761, 45298484⟩ ⟨842326259, 843321317⟩)) (.splitTheta 844316373
    (.covered .firstPositive ⟨43620761, 45298484⟩ ⟨843321316, 844565138⟩) (.covered
    .firstPositive ⟨43620761, 45298484⟩ ⟨844565137, 845808959⟩)))) (.splitTheta 850286713
    (.splitTheta 848545364 (.splitTheta 847052779 (.covered .firstPositive ⟨43620761, 45298484⟩
    ⟨845808958, 847301544⟩) (.covered .firstPositive ⟨43620761, 45298484⟩ ⟨847301543,
    848794129⟩)) (.covered .firstPositive ⟨43620761, 45298484⟩ ⟨848794128, 850535478⟩))
    (.splitTheta 852276826 (.covered .firstPositive ⟨43620761, 45298484⟩ ⟨850535477, 852525591⟩)
    (.splitTheta 854266939 (.covered .firstPositive ⟨43620761, 45298484⟩ ⟨852525590, 854515705⟩)
    (.covered .firstPositive ⟨43620761, 45298484⟩ ⟨854515704, 855013233⟩))))))) (.splitTheta
    837848504 (.splitTheta 835858391 (.splitPhi 44537479 (.splitPhi 43739774 .empty (.covered
    .secondNegative ⟨43739774, 45335184⟩ ⟨835505356, 836344218⟩)) (.covered .secondNegative
    ⟨45298483, 46976205⟩ ⟨835112098, 836107156⟩)) (.splitTheta 836853448 (.splitPhi 44537479
    (.covered .secondNegative ⟨43739774, 45335184⟩ ⟨836344217, 837183079⟩) (.covered
    .secondNegative ⟨45298483, 46976205⟩ ⟨836107155, 837102213⟩)) (.splitPhi 44537479 (.splitPhi
    43739774 .empty (.covered .secondNegative ⟨43739774, 45335184⟩ ⟨837183078, 838021940⟩))
    (.covered .secondNegative ⟨45298483, 46976205⟩ ⟨837102212, 838097269⟩)))) (.splitTheta
    844813901 (.splitTheta 838843561 (.splitPhi 44537479 (.covered .secondNegative ⟨43739774,
    45335184⟩ ⟨838021939, 838860801⟩) (.covered .secondNegative ⟨45298483, 46976205⟩ ⟨838097268,
    839092326⟩)) (.splitTheta 842326259 (.splitTheta 841082438 (.splitTheta 839838618 (.covered
    .secondNegative ⟨45298483, 46976205⟩ ⟨839092325, 840087383⟩) (.covered .secondNegative
    ⟨45298483, 46976205⟩ ⟨840087382, 841331204⟩)) (.covered .secondNegative ⟨45298483, 46976205⟩
    ⟨841331203, 842575024⟩)) (.splitTheta 843570080 (.covered .secondNegative ⟨45298483,
    46976205⟩ ⟨842575023, 843818845⟩) (.covered .secondNegative ⟨45298483, 46976205⟩ ⟨843818844,
    845062666⟩)))) (.splitTheta 850286713 (.splitTheta 847301543 (.splitTheta 846057722
    (.covered .secondNegative ⟨45298483, 46976205⟩ ⟨845062665, 846306487⟩) (.covered
    .secondNegative ⟨45298483, 46976205⟩ ⟨846306486, 847550308⟩)) (.splitTheta 848794128
    (.covered .secondNegative ⟨45298483, 46976205⟩ ⟨847550307, 849042893⟩) (.covered
    .secondNegative ⟨45298483, 46976205⟩ ⟨849042892, 850535478⟩))) (.splitTheta 851779298
    (.covered .secondNegative ⟨45298483, 46976205⟩ ⟨850535477, 852028063⟩) (.splitTheta
    853271883 (.covered .secondNegative ⟨45298483, 46976205⟩ ⟨852028062, 853520648⟩) (.covered
    .secondNegative ⟨45298483, 46976205⟩ ⟨853520647, 855013233⟩)))))))) (.splitPhi 47728295
    (.splitTheta 835112098 (.splitTheta 832988774 (.splitTheta 832149913 (.splitTheta 729808896
    (.splitTheta 726453452 (.splitTheta 724775731 (.covered .firstNegative ⟨45335183, 48526001⟩
    ⟨724775731, 726453453⟩) (.covered .firstNegative ⟨45335183, 48526001⟩ ⟨726453452,
    728131175⟩)) (.splitTheta 728131174 (.covered .firstNegative ⟨45335183, 48526001⟩
    ⟨728131174, 729808897⟩) (.covered .firstNegative ⟨45335183, 48526001⟩ ⟨729808896,
    731486618⟩))) (.splitPhi 46132887 (.splitPhi 45335183 .empty (.covered .secondNegative
    ⟨45335183, 46930592⟩ ⟨832149913, 832988775⟩)) (.splitPhi 46930591 (.covered .secondNegative
    ⟨46930591, 48526001⟩ ⟨832149913, 832988775⟩) (.covered .secondNegative ⟨46930591, 48526001⟩
    ⟨832149913, 832988775⟩)))) (.splitPhi 46132887 (.covered .secondNegative ⟨45335183,
    46930592⟩ ⟨832988774, 833827636⟩) (.covered .secondNegative ⟨46930591, 48526001⟩ ⟨832988774,
    833827636⟩))) (.splitTheta 833827635 (.splitPhi 46132887 (.splitPhi 45335183 .empty
    (.covered .secondNegative ⟨45335183, 46930592⟩ ⟨833827635, 834666497⟩)) (.splitPhi 46930591
    (.covered .secondNegative ⟨46930591, 48526001⟩ ⟨833827635, 834666497⟩) (.covered
    .secondNegative ⟨46930591, 48526001⟩ ⟨833827635, 834666497⟩))) (.splitPhi 46132887 (.covered
    .secondNegative ⟨45335183, 46930592⟩ ⟨834666496, 835505357⟩) (.splitPhi 46930591 (.covered
    .secondNegative ⟨46930591, 48526001⟩ ⟨834666496, 835505357⟩) (.splitPhi 46976204 (.covered
    .secondNegative ⟨46976204, 48653927⟩ ⟨834365806, 835360864⟩) (.covered .secondNegative
    ⟨46930591, 48526001⟩ ⟨834666496, 835505357⟩)))))) (.splitTheta 836355919 (.splitPhi 46132887
    (.splitTheta 835505356 (.splitPhi 45335183 .empty (.covered .secondNegative ⟨45335183,
    46930592⟩ ⟨835505356, 836344218⟩)) (.covered .secondNegative ⟨45335183, 46930592⟩
    ⟨836344217, 837183079⟩)) (.splitTheta 835505356 (.splitTheta 835360863 (.covered
    .secondNegative ⟨46976204, 48653927⟩ ⟨835360863, 836604684⟩) (.splitPhi 46930591 (.covered
    .secondNegative ⟨46930591, 48526001⟩ ⟨835505356, 836344218⟩) (.covered .secondNegative
    ⟨46930591, 48526001⟩ ⟨835505356, 836344218⟩))) (.splitPhi 46930591 (.covered .secondNegative
    ⟨46930591, 48526001⟩ ⟨836344217, 837183079⟩) (.splitPhi 46976204 (.covered .secondNegative
    ⟨46976204, 48653927⟩ ⟨835360863, 836604684⟩) (.covered .secondNegative ⟨46930591, 48526001⟩
    ⟨836344217, 837183079⟩))))) (.splitTheta 838843561 (.splitTheta 837599740 (.splitPhi
    46132887 (.splitPhi 45335183 (.covered .secondNegative ⟨45335183, 46930592⟩ ⟨837183078,
    838021940⟩) (.covered .secondNegative ⟨45335183, 46930592⟩ ⟨837183078, 838021940⟩))
    (.splitPhi 46930591 (.covered .secondNegative ⟨46930591, 48526001⟩ ⟨837183078, 838021940⟩)
    (.splitPhi 46976204 (.covered .secondNegative ⟨46976204, 48653927⟩ ⟨836604683, 837848505⟩)
    (.covered .secondNegative ⟨46930591, 48526001⟩ ⟨837183078, 838021940⟩)))) (.splitPhi
    46132887 (.covered .secondNegative ⟨45335183, 46930592⟩ ⟨838021939, 838860801⟩) (.splitPhi
    46930591 (.covered .secondNegative ⟨46930591, 48526001⟩ ⟨838021939, 838860801⟩) (.splitPhi
    46976204 (.covered .secondNegative ⟨46976204, 48653927⟩ ⟨837848504, 839092326⟩) (.covered
    .secondNegative ⟨46930591, 48526001⟩ ⟨838021939, 838860801⟩))))) (.splitTheta 847052779
    (.splitTheta 842575023 (.splitTheta 840087382 (.covered .secondNegative ⟨46976204, 48653927⟩
    ⟨839092325, 840336147⟩) (.splitTheta 841331203 (.covered .secondNegative ⟨46976204,
    48653927⟩ ⟨840336146, 841579968⟩) (.covered .secondNegative ⟨46976204, 48653927⟩ ⟨841579967,
    842823789⟩))) (.splitTheta 844067608 (.covered .secondNegative ⟨46976204, 48653927⟩
    ⟨842823788, 844316374⟩) (.splitTheta 845560194 (.covered .secondNegative ⟨46976204,
    48653927⟩ ⟨844316373, 845808959⟩) (.covered .secondNegative ⟨46976204, 48653927⟩ ⟨845808958,
    847301544⟩)))) (.splitTheta 850037949 (.splitTheta 848545364 (.covered .secondNegative
    ⟨46976204, 48653927⟩ ⟨847301543, 848794129⟩) (.covered .secondNegative ⟨46976204, 48653927⟩
    ⟨848794128, 850286714⟩)) (.splitTheta 851779298 (.covered .secondNegative ⟨46976204,
    48653927⟩ ⟨850286713, 852028063⟩) (.splitTheta 853520647 (.covered .secondNegative
    ⟨46976204, 48653927⟩ ⟨852028062, 853769412⟩) (.covered .secondNegative ⟨46976204, 48653927⟩
    ⟨853769411, 854764469⟩)))))))) (.splitPhi 49323704 (.splitTheta 842077495 (.splitTheta
    836355919 (.splitTheta 831311052 (.splitTheta 830472192 (.covered .firstNegative ⟨48526000,
    50121409⟩ ⟨830472192, 831311053⟩) (.covered .firstNegative ⟨48526000, 50121409⟩ ⟨831311052,
    832149914⟩)) (.splitTheta 835112098 (.covered .firstNegative ⟨48653926, 50331649⟩
    ⟨834117042, 835360864⟩) (.covered .firstNegative ⟨48653926, 50331649⟩ ⟨835360863,
    836604684⟩))) (.splitTheta 839092325 (.splitTheta 837599740 (.covered .secondNegative
    ⟨48653926, 50331649⟩ ⟨836604683, 837848505⟩) (.covered .secondNegative ⟨48653926, 50331649⟩
    ⟨837848504, 839341090⟩)) (.splitTheta 840584910 (.covered .secondNegative ⟨48653926,
    50331649⟩ ⟨839341089, 840833675⟩) (.covered .secondNegative ⟨48653926, 50331649⟩ ⟨840833674,
    842326260⟩)))) (.splitTheta 848545364 (.splitTheta 845062665 (.splitTheta 843570080
    (.covered .secondNegative ⟨48653926, 50331649⟩ ⟨842326259, 843818845⟩) (.covered
    .secondNegative ⟨48653926, 50331649⟩ ⟨843818844, 845311430⟩)) (.splitTheta 846804014
    (.covered .secondNegative ⟨48653926, 50331649⟩ ⟨845311429, 847052780⟩) (.covered
    .secondNegative ⟨48653926, 50331649⟩ ⟨847052779, 848794129⟩))) (.splitTheta 852028062
    (.splitTheta 850286713 (.covered .secondNegative ⟨48653926, 50331649⟩ ⟨848794128,
    850535478⟩) (.covered .secondNegative ⟨48653926, 50331649⟩ ⟨850535477, 852276827⟩))
    (.splitTheta 853769411 (.covered .secondNegative ⟨48653926, 50331649⟩ ⟨852276826,
    854018176⟩) (.covered .secondNegative ⟨48653926, 50331649⟩ ⟨854018175, 854515705⟩)))))
    (.splitPhi 50331648 (.splitTheta 843072552 (.splitTheta 837599740 (.splitTheta 835609627
    (.covered .firstNegative ⟨50331648, 53687092⟩ ⟨834117042, 836107156⟩) (.covered
    .firstNegative ⟨50331648, 53687092⟩ ⟨836107155, 838097269⟩)) (.splitTheta 840584910
    (.splitTheta 839092325 (.covered .firstNegative ⟨50331648, 53687092⟩ ⟨838097268, 839589854⟩)
    (.covered .firstNegative ⟨50331648, 53687092⟩ ⟨839589853, 841082439⟩)) (.splitTheta
    842077495 (.covered .firstNegative ⟨50331648, 53687092⟩ ⟨841082438, 842575024⟩) (.covered
    .firstNegative ⟨50331648, 53687092⟩ ⟨842575023, 843570081⟩)))) (.splitTheta 848047835
    (.splitTheta 845062665 (.splitTheta 844067608 (.covered .firstNegative ⟨50331648, 53687092⟩
    ⟨843570080, 844565138⟩) (.covered .firstNegative ⟨50331648, 53687092⟩ ⟨844565137,
    845560195⟩)) (.splitTheta 846057722 (.covered .firstNegative ⟨50331648, 53687092⟩
    ⟨845560194, 846555251⟩) (.splitTheta 847052779 (.covered .firstNegative ⟨50331648, 53687092⟩
    ⟨846555250, 847550308⟩) (.covered .firstNegative ⟨50331648, 53687092⟩ ⟨847550307,
    848545365⟩)))) .empty)) (.splitPhi 53687091 (.splitTheta 834117042 (.splitTheta 830136815
    (.covered .firstNegative ⟨53687091, 60397978⟩ ⟨827151645, 831131873⟩) (.covered
    .firstNegative ⟨53687091, 60397978⟩ ⟨831131872, 835112099⟩)) (.splitTheta 837102212
    (.covered .firstNegative ⟨53687091, 60397978⟩ ⟨835112098, 838097269⟩) (.splitTheta 840087382
    (.covered .firstNegative ⟨53687091, 60397978⟩ ⟨838097268, 841082439⟩) (.covered
    .firstNegative ⟨53687091, 60397978⟩ ⟨841082438, 843072553⟩)))) (.splitPhi 60397977 (.covered
    .firstNegative ⟨60397977, 67108865⟩ ⟨827151645, 843072553⟩) (.splitPhi 67108864 (.covered
    .firstNegative ⟨67108864, 80530637⟩ ⟨827151645, 843072553⟩) (.covered .firstNegative
    ⟨80530636, 107374183⟩ ⟨827151645, 843072553⟩)))))))

/-- The kernel verifies the selected residual endpoint for every rectangle. -/
theorem coverChecked : cover.check = true := by
  gerver_kernel_decide

end GerverSofa.PartE.ReplayData.Bundle002

namespace GerverSofa.PartE.ReplayData.Bundle003

/-- Verified rectangles indexed by the lower endpoints of the subdivision cells. -/
def cover : RectangleCover :=
  .splitTheta 781818265 (.splitPhi 42144366 (.splitTheta 751619276 (.splitTheta 741552947
    (.splitTheta 729808896 (.splitTheta 724775731 (.splitPhi 39277350 (.splitTheta 701287628
    (.splitPhi 38949355 (.splitTheta 697932185 (.covered .firstPositive ⟨38867356, 39031355⟩
    ⟨697932185, 699609908⟩) (.covered .firstPositive ⟨38867356, 39031355⟩ ⟨699609907,
    701287629⟩)) (.covered .firstPositive ⟨39031354, 39195352⟩ ⟨701287628, 702965351⟩))
    (.splitPhi 39113352 (.covered .firstPositive ⟨39031354, 39195352⟩ ⟨702965350, 704643073⟩)
    (.splitTheta 704643072 (.covered .firstPositive ⟨39195351, 39359349⟩ ⟨704643072, 706320794⟩)
    (.covered .firstPositive ⟨39195351, 39359349⟩ ⟨706320793, 707998516⟩)))) (.splitPhi 40425331
    (.splitPhi 40343332 .empty (.covered .firstPositive ⟨40343332, 40671328⟩ ⟨724775731,
    726453453⟩)) (.splitPhi 40507329 .empty (.covered .firstPositive ⟨40343332, 40671328⟩
    ⟨724775731, 726453453⟩)))) (.splitTheta 726453452 (.covered .firstPositive ⟨40343332,
    40671328⟩ ⟨726453452, 728131175⟩) (.splitPhi 40343332 (.covered .firstPositive ⟨40343332,
    40507330⟩ ⟨728131174, 731486618⟩) (.splitTheta 728131174 (.splitPhi 40507329 .empty
    (.covered .firstPositive ⟨40507329, 40671328⟩ ⟨728131174, 729808897⟩)) (.covered
    .firstPositive ⟨40507329, 40671328⟩ ⟨729808896, 731486618⟩))))) (.splitTheta 734842060
    (.splitTheta 731486617 (.covered .firstPositive ⟨40343332, 40671328⟩ ⟨731486617, 734842061⟩)
    (.covered .firstPositive ⟨40343332, 40671328⟩ ⟨734842060, 738197505⟩)) (.splitTheta
    738197504 (.covered .firstPositive ⟨40343332, 40671328⟩ ⟨738197504, 741552948⟩) (.covered
    .firstPositive ⟨40343332, 40671328⟩ ⟨741552947, 744908391⟩)))) (.splitPhi 36735392 (.covered
    .firstPositive ⟨36735392, 37391382⟩ ⟨751619276, 765041050⟩) (.splitPhi 37391381 (.covered
    .firstPositive ⟨37391381, 38047371⟩ ⟨751619276, 765041050⟩) (.splitTheta 744908390 (.covered
    .firstPositive ⟨40343332, 40671328⟩ ⟨744908390, 748263834⟩) (.covered .firstPositive
    ⟨40343332, 40671328⟩ ⟨748263833, 751619277⟩))))) (.splitPhi 37391381 (.covered
    .firstPositive ⟨36735392, 38047371⟩ ⟨765041049, 778462823⟩) (.splitTheta 780140544
    (.splitTheta 778462822 .empty (.splitTheta 779301683 (.covered .firstPositive ⟨42144366,
    42942071⟩ ⟨778462822, 780979405⟩) .empty)) (.splitTheta 780979404 (.covered .firstPositive
    ⟨42144366, 42942071⟩ ⟨780979404, 783495988⟩) .empty)))) (.splitPhi 44537479 (.splitTheta
    780140544 (.splitTheta 779301683 (.splitTheta 778462822 (.splitPhi 43739774 (.splitPhi
    42942070 (.covered .secondNegative ⟨42942070, 43739775⟩ ⟨778462822, 779301684⟩) .empty)
    (.covered .secondNegative ⟨44537479, 45335184⟩ ⟨778462822, 779301684⟩)) (.splitPhi 43739774
    (.splitPhi 42942070 (.covered .secondNegative ⟨42942070, 43739775⟩ ⟨779301683, 780140545⟩)
    (.covered .secondNegative ⟨43739774, 44537480⟩ ⟨779301683, 780140545⟩)) (.covered
    .secondNegative ⟨44537479, 45335184⟩ ⟨779301683, 780140545⟩))) (.splitPhi 43739774
    (.splitPhi 42942070 (.covered .secondNegative ⟨42942070, 43739775⟩ ⟨780140544, 780979405⟩)
    .empty) (.covered .secondNegative ⟨44537479, 45335184⟩ ⟨780140544, 780979405⟩)))
    (.splitTheta 780979404 (.splitPhi 43739774 (.splitPhi 42942070 (.covered .secondNegative
    ⟨42942070, 43739775⟩ ⟨780979404, 781818266⟩) (.covered .secondNegative ⟨43739774, 44537480⟩
    ⟨780979404, 781818266⟩)) (.covered .secondNegative ⟨44537479, 45335184⟩ ⟨780979404,
    781818266⟩)) (.splitPhi 43739774 (.splitPhi 42942070 (.covered .secondNegative ⟨42942070,
    43739775⟩ ⟨781818265, 782657127⟩) .empty) (.covered .secondNegative ⟨44537479, 45335184⟩
    ⟨781818265, 782657127⟩)))) (.splitPhi 45335183 (.splitTheta 779301683 (.splitTheta 778462822
    .empty (.covered .secondNegative ⟨45335183, 46132888⟩ ⟨779301683, 780140545⟩)) (.splitTheta
    780140544 .empty (.splitTheta 780979404 (.covered .secondNegative ⟨45335183, 46132888⟩
    ⟨780979404, 781818266⟩) .empty))) (.splitPhi 46132887 (.splitTheta 780140544 (.covered
    .firstNegative ⟨46132887, 46930592⟩ ⟨778462822, 780979405⟩) (.covered .firstNegative
    ⟨46132887, 46930592⟩ ⟨780979404, 782657127⟩)) (.splitTheta 778462822 (.covered
    .firstNegative ⟨46930591, 48526001⟩ ⟨778462822, 780140545⟩) (.splitTheta 780140544 (.covered
    .firstNegative ⟨46930591, 48526001⟩ ⟨780140544, 781818266⟩) (.covered .firstNegative
    ⟨46930591, 48526001⟩ ⟨781818265, 783495988⟩))))))) (.splitPhi 44537479 (.splitPhi 42144366
    (.splitPhi 33554432 (.splitPhi 13421772 (.splitPhi 0 .empty (.covered .firstPositive
    ⟨13421772, 26843546⟩ ⟨819191191, 835112099⟩)) (.splitPhi 26843545 (.covered .firstPositive
    ⟨26843545, 33554433⟩ ⟨819191191, 835112099⟩) (.splitTheta 826156588 (.splitTheta 822176362
    (.splitTheta 820186248 .empty (.covered .firstPositive ⟨33554432, 40265319⟩ ⟨821181305,
    823171419⟩)) (.splitTheta 824166475 (.covered .firstPositive ⟨33554432, 40265319⟩
    ⟨823171418, 825161533⟩) (.covered .firstPositive ⟨33554432, 40265319⟩ ⟨825161532,
    827151646⟩))) (.splitTheta 831131872 (.splitTheta 828146702 (.covered .firstPositive
    ⟨33554432, 40265319⟩ ⟨827151645, 829141759⟩) (.covered .firstPositive ⟨33554432, 40265319⟩
    ⟨829141758, 832126929⟩)) (.covered .firstPositive ⟨33554432, 40265319⟩ ⟨832126928,
    835112099⟩))))) (.splitPhi 41943040 (.splitTheta 824415239 (.splitPhi 40265318 (.covered
    .firstPositive ⟨40265318, 41943041⟩ ⟨817698606, 824664004⟩) (.splitTheta 820186248 (.covered
    .firstPositive ⟨41943040, 43620762⟩ ⟨817201078, 820435013⟩) (.splitTheta 823917711 (.covered
    .firstPositive ⟨41943040, 43620762⟩ ⟨820435012, 824166476⟩) (.covered .firstPositive
    ⟨41943040, 43620762⟩ ⟨824166475, 824664004⟩)))) (.splitTheta 826654117 (.splitTheta
    825410296 (.splitTheta 824912767 (.splitTheta 824664003 (.covered .firstPositive ⟨40265318,
    43620762⟩ ⟨824664003, 824912768⟩) (.covered .firstPositive ⟨40265318, 43620762⟩ ⟨824912767,
    825161533⟩)) (.splitTheta 825161532 (.covered .firstPositive ⟨40265318, 43620762⟩
    ⟨825161532, 825410297⟩) (.covered .firstPositive ⟨40265318, 43620762⟩ ⟨825410296,
    825659061⟩))) (.splitTheta 825907824 (.splitTheta 825659060 (.covered .firstPositive
    ⟨40265318, 43620762⟩ ⟨825659060, 825907825⟩) (.covered .firstPositive ⟨40265318, 43620762⟩
    ⟨825907824, 826156589⟩)) (.splitTheta 826156588 (.covered .firstPositive ⟨40265318,
    43620762⟩ ⟨826156588, 826405353⟩) (.splitTheta 826405352 (.covered .firstPositive ⟨40265318,
    43620762⟩ ⟨826405352, 826654118⟩) (.covered .firstPositive ⟨40265318, 43620762⟩ ⟨826654117,
    826902882⟩))))) (.splitTheta 830136815 (.splitTheta 827649173 (.splitTheta 826902881
    (.covered .firstPositive ⟨40265318, 43620762⟩ ⟨826902881, 827151646⟩) .empty) .empty)
    (.splitTheta 832126928 (.splitTheta 831131872 .empty (.covered .firstPositive ⟨40265318,
    43620762⟩ ⟨831629400, 832624458⟩)) (.splitTheta 833121985 (.covered .firstPositive
    ⟨40265318, 43620762⟩ ⟨832624457, 833619514⟩) (.splitTheta 834117042 (.covered .firstPositive
    ⟨40265318, 43620762⟩ ⟨833619513, 834614571⟩) .empty)))))) (.splitTheta 782657126 (.covered
    .firstPositive ⟨42144366, 42942071⟩ ⟨780979404, 783495988⟩) (.splitTheta 783495987 .empty
    (.covered .firstPositive ⟨42144366, 42942071⟩ ⟨783495987, 785173709⟩))))) (.splitTheta
    784334848 (.splitPhi 43739774 (.splitPhi 42942070 (.splitTheta 782657126 (.covered
    .secondNegative ⟨42942070, 43739775⟩ ⟨782657126, 783495988⟩) (.splitTheta 783495987
    (.covered .firstPositive ⟨42942070, 43739775⟩ ⟨783495987, 784334849⟩) (.covered
    .firstPositive ⟨42942070, 43739775⟩ ⟨784334848, 785173709⟩))) (.splitTheta 782657126
    (.covered .secondNegative ⟨43739774, 44537480⟩ ⟨782657126, 783495988⟩) (.splitTheta
    783495987 .empty (.covered .secondNegative ⟨43739774, 44537480⟩ ⟨784334848, 785173709⟩))))
    (.splitTheta 782657126 (.covered .secondNegative ⟨44537479, 45335184⟩ ⟨782657126,
    783495988⟩) (.splitTheta 783495987 (.covered .secondNegative ⟨44537479, 45335184⟩
    ⟨783495987, 784334849⟩) (.covered .secondNegative ⟨44537479, 45335184⟩ ⟨784334848,
    785173709⟩)))) (.splitTheta 825410296 (.splitTheta 820683776 (.splitTheta 818444899
    (.splitTheta 817325460 (.splitTheta 817201078 (.covered .secondNegative ⟨43620761, 45298484⟩
    ⟨817201078, 817325461⟩) (.covered .secondNegative ⟨43620761, 45298484⟩ ⟨817325460,
    817449843⟩)) .empty) .empty) (.splitTheta 822922654 .empty (.splitTheta 823917711
    (.splitTheta 823420182 .empty (.covered .secondNegative ⟨43620761, 45298484⟩ ⟨823668947,
    824166476⟩)) (.splitTheta 824415239 (.covered .secondNegative ⟨43620761, 45298484⟩
    ⟨824166475, 824664004⟩) (.splitTheta 824912767 (.covered .secondNegative ⟨43620761,
    45298484⟩ ⟨824664003, 825161533⟩) (.covered .secondNegative ⟨43620761, 45298484⟩ ⟨825161532,
    825659061⟩)))))) (.splitTheta 829888051 (.splitTheta 827400409 (.splitTheta 826405352
    (.splitTheta 825907824 (.covered .secondNegative ⟨43620761, 45298484⟩ ⟨825659060,
    826156589⟩) (.covered .secondNegative ⟨43620761, 45298484⟩ ⟨826156588, 826654118⟩))
    (.splitTheta 826902881 (.covered .secondNegative ⟨43620761, 45298484⟩ ⟨826654117,
    827151646⟩) (.covered .secondNegative ⟨43620761, 45298484⟩ ⟨827151645, 827649174⟩)))
    (.splitTheta 828395466 (.splitTheta 827897937 (.covered .secondNegative ⟨43620761, 45298484⟩
    ⟨827649173, 828146703⟩) (.covered .secondNegative ⟨43620761, 45298484⟩ ⟨828146702,
    828644231⟩)) (.splitTheta 828892994 (.covered .secondNegative ⟨43620761, 45298484⟩
    ⟨828644230, 829141759⟩) (.splitTheta 829390522 (.covered .secondNegative ⟨43620761,
    45298484⟩ ⟨829141758, 829639288⟩) (.covered .secondNegative ⟨43620761, 45298484⟩ ⟨829639287,
    830136816⟩))))) (.splitTheta 832126928 (.splitTheta 830634343 (.covered .secondNegative
    ⟨43620761, 45298484⟩ ⟨830136815, 830883108⟩) (.splitTheta 831380636 (.covered
    .secondNegative ⟨43620761, 45298484⟩ ⟨830883107, 831629401⟩) (.covered .secondNegative
    ⟨43620761, 45298484⟩ ⟨831629400, 832375693⟩))) (.splitTheta 833619513 (.splitTheta 832873221
    (.covered .secondNegative ⟨43620761, 45298484⟩ ⟨832375692, 833121986⟩) (.covered
    .secondNegative ⟨43620761, 45298484⟩ ⟨833121985, 833868279⟩)) (.splitTheta 834365806
    (.covered .secondNegative ⟨43620761, 45298484⟩ ⟨833868278, 834614571⟩) (.covered
    .secondNegative ⟨43620761, 45298484⟩ ⟨834614570, 835112099⟩)))))))) (.splitPhi 46930591
    (.splitTheta 783495987 (.splitPhi 45335183 (.splitTheta 782657126 (.covered .secondNegative
    ⟨45335183, 46132888⟩ ⟨782657126, 783495988⟩) .empty) (.splitPhi 46132887 (.covered
    .firstNegative ⟨46132887, 46930592⟩ ⟨782657126, 784334849⟩) (.covered .firstNegative
    ⟨46930591, 48526001⟩ ⟨783495987, 785173709⟩))) (.splitTheta 823420182 (.splitTheta 817947371
    (.splitPhi 45335183 (.splitPhi 45298483 .empty (.covered .secondNegative ⟨45335183,
    46132888⟩ ⟨784334848, 785173709⟩)) (.covered .firstNegative ⟨46132887, 46930592⟩ ⟨784334848,
    785173709⟩)) (.splitTheta 820435012 (.splitTheta 818942427 .empty (.splitTheta 819439956
    (.covered .secondNegative ⟨45298483, 46976205⟩ ⟨819191191, 819688721⟩) (.splitTheta
    819937484 (.covered .secondNegative ⟨45298483, 46976205⟩ ⟨819688720, 820186249⟩) (.covered
    .secondNegative ⟨45298483, 46976205⟩ ⟨820186248, 820683777⟩)))) (.splitTheta 821927597
    (.splitTheta 820932541 (.covered .secondNegative ⟨45298483, 46976205⟩ ⟨820683776,
    821181306⟩) (.splitTheta 821430069 (.covered .secondNegative ⟨45298483, 46976205⟩
    ⟨821181305, 821678834⟩) (.covered .secondNegative ⟨45298483, 46976205⟩ ⟨821678833,
    822176363⟩))) (.splitTheta 822425126 (.covered .secondNegative ⟨45298483, 46976205⟩
    ⟨822176362, 822673891⟩) (.splitTheta 822922654 (.covered .secondNegative ⟨45298483,
    46976205⟩ ⟨822673890, 823171419⟩) (.covered .secondNegative ⟨45298483, 46976205⟩ ⟨823171418,
    823668948⟩)))))) (.splitTheta 829141758 (.splitTheta 826156588 (.splitTheta 824912767
    (.splitTheta 823917711 (.covered .secondNegative ⟨45298483, 46976205⟩ ⟨823668947,
    824166476⟩) (.splitTheta 824415239 (.covered .secondNegative ⟨45298483, 46976205⟩
    ⟨824166475, 824664004⟩) (.covered .secondNegative ⟨45298483, 46976205⟩ ⟨824664003,
    825161533⟩))) (.splitTheta 825410296 (.covered .secondNegative ⟨45298483, 46976205⟩
    ⟨825161532, 825659061⟩) (.covered .secondNegative ⟨45298483, 46976205⟩ ⟨825659060,
    826405353⟩))) (.splitTheta 827649173 (.splitTheta 826902881 (.covered .secondNegative
    ⟨45298483, 46976205⟩ ⟨826405352, 827151646⟩) (.covered .secondNegative ⟨45298483, 46976205⟩
    ⟨827151645, 827897938⟩)) (.splitTheta 828395466 (.covered .secondNegative ⟨45298483,
    46976205⟩ ⟨827897937, 828644231⟩) (.covered .secondNegative ⟨45298483, 46976205⟩ ⟨828644230,
    829390523⟩)))) (.splitTheta 832126928 (.splitTheta 830634343 (.splitTheta 829888051
    (.covered .secondNegative ⟨45298483, 46976205⟩ ⟨829390522, 830136816⟩) (.covered
    .secondNegative ⟨45298483, 46976205⟩ ⟨830136815, 830883108⟩)) (.splitTheta 831380636
    (.covered .secondNegative ⟨45298483, 46976205⟩ ⟨830883107, 831629401⟩) (.covered
    .secondNegative ⟨45298483, 46976205⟩ ⟨831629400, 832375693⟩))) (.splitTheta 833121985
    (.covered .secondNegative ⟨45298483, 46976205⟩ ⟨832375692, 833370750⟩) (.splitTheta
    834117042 (.covered .secondNegative ⟨45298483, 46976205⟩ ⟨833370749, 834365807⟩) (.covered
    .secondNegative ⟨45298483, 46976205⟩ ⟨834365806, 835112099⟩))))))) (.splitPhi 48653926
    (.splitPhi 46976204 (.splitTheta 825410296 (.splitTheta 820932541 (.splitTheta 818942427
    (.splitTheta 817947371 (.splitTheta 817449842 (.covered .secondNegative ⟨46976204, 48653927⟩
    ⟨817201078, 817698607⟩) (.covered .secondNegative ⟨46976204, 48653927⟩ ⟨817698606,
    818196136⟩)) (.splitTheta 818444899 (.covered .secondNegative ⟨46976204, 48653927⟩
    ⟨818196135, 818693664⟩) (.covered .secondNegative ⟨46976204, 48653927⟩ ⟨818693663,
    819191192⟩))) (.splitTheta 819937484 (.splitTheta 819439956 (.covered .secondNegative
    ⟨46976204, 48653927⟩ ⟨819191191, 819688721⟩) (.covered .secondNegative ⟨46976204, 48653927⟩
    ⟨819688720, 820186249⟩)) (.splitTheta 820435012 (.covered .secondNegative ⟨46976204,
    48653927⟩ ⟨820186248, 820683777⟩) (.covered .secondNegative ⟨46976204, 48653927⟩ ⟨820683776,
    821181306⟩)))) (.splitTheta 823171418 (.splitTheta 821678833 (.covered .secondNegative
    ⟨46976204, 48653927⟩ ⟨821181305, 821927598⟩) (.splitTheta 822425126 (.covered
    .secondNegative ⟨46976204, 48653927⟩ ⟨821927597, 822673891⟩) (.covered .secondNegative
    ⟨46976204, 48653927⟩ ⟨822673890, 823420183⟩))) (.splitTheta 823917711 (.covered
    .secondNegative ⟨46976204, 48653927⟩ ⟨823420182, 824166476⟩) (.splitTheta 824664003
    (.covered .secondNegative ⟨46976204, 48653927⟩ ⟨824166475, 824912768⟩) (.covered
    .secondNegative ⟨46976204, 48653927⟩ ⟨824912767, 825659061⟩))))) (.splitTheta 829639287
    (.splitTheta 827649173 (.splitTheta 826156588 (.covered .secondNegative ⟨46976204, 48653927⟩
    ⟨825659060, 826405353⟩) (.splitTheta 826902881 (.covered .secondNegative ⟨46976204,
    48653927⟩ ⟨826405352, 827151646⟩) (.covered .secondNegative ⟨46976204, 48653927⟩ ⟨827151645,
    827897938⟩))) (.splitTheta 828644230 (.covered .secondNegative ⟨46976204, 48653927⟩
    ⟨827897937, 828892995⟩) (.covered .secondNegative ⟨46976204, 48653927⟩ ⟨828892994,
    829888052⟩))) (.splitTheta 831629400 (.splitTheta 830634343 (.covered .secondNegative
    ⟨46976204, 48653927⟩ ⟨829888051, 830883108⟩) (.covered .secondNegative ⟨46976204, 48653927⟩
    ⟨830883107, 831878165⟩)) (.splitTheta 832624457 (.covered .secondNegative ⟨46976204,
    48653927⟩ ⟨831878164, 832873222⟩) (.splitTheta 833619513 (.covered .secondNegative
    ⟨46976204, 48653927⟩ ⟨832873221, 833868279⟩) (.covered .secondNegative ⟨46976204, 48653927⟩
    ⟨833868278, 834365807⟩)))))) (.splitTheta 825161532 (.splitTheta 819937484 (.covered
    .firstNegative ⟨48653926, 50331649⟩ ⟨817201078, 820186249⟩) (.splitTheta 822673890 (.covered
    .firstNegative ⟨48653926, 50331649⟩ ⟨820186248, 822922655⟩) (.covered .firstNegative
    ⟨48653926, 50331649⟩ ⟨822922654, 825410297⟩))) (.splitTheta 829390522 (.splitTheta 827400409
    (.covered .firstNegative ⟨48653926, 50331649⟩ ⟨825410296, 827649174⟩) (.covered
    .firstNegative ⟨48653926, 50331649⟩ ⟨827649173, 829639288⟩)) (.splitTheta 831131872
    (.covered .firstNegative ⟨48653926, 50331649⟩ ⟨829639287, 831380637⟩) (.splitTheta 832873221
    (.covered .firstNegative ⟨48653926, 50331649⟩ ⟨831380636, 833121986⟩) (.covered
    .firstNegative ⟨48653926, 50331649⟩ ⟨833121985, 834117043⟩)))))) (.splitPhi 53687091
    (.splitTheta 820186248 (.splitPhi 50331648 (.covered .firstNegative ⟨50331648, 53687092⟩
    ⟨817201078, 820683777⟩) (.splitTheta 815210965 (.covered .firstNegative ⟨53687091, 60397978⟩
    ⟨811230738, 816206022⟩) (.covered .firstNegative ⟨53687091, 60397978⟩ ⟨816206021,
    821181306⟩))) (.splitTheta 826654117 (.splitPhi 50331648 (.splitTheta 823668947 (.covered
    .firstNegative ⟨50331648, 53687092⟩ ⟨820683776, 824166476⟩) (.covered .firstNegative
    ⟨50331648, 53687092⟩ ⟨824166475, 827151646⟩)) (.splitTheta 825161532 (.covered
    .firstNegative ⟨53687091, 60397978⟩ ⟨821181305, 826156589⟩) .empty)) (.splitTheta 829141758
    (.covered .firstNegative ⟨50331648, 53687092⟩ ⟨827151645, 829639288⟩) (.splitTheta 831629400
    (.covered .firstNegative ⟨50331648, 53687092⟩ ⟨829639287, 832126929⟩) (.covered
    .firstNegative ⟨50331648, 53687092⟩ ⟨832126928, 834117043⟩))))) (.splitPhi 60397977
    (.covered .firstNegative ⟨60397977, 67108865⟩ ⟨811230738, 827151646⟩) (.splitPhi 67108864
    (.covered .firstNegative ⟨67108864, 80530637⟩ ⟨811230738, 827151646⟩) (.splitPhi 80530636
    (.covered .firstNegative ⟨80530636, 107374183⟩ ⟨811230738, 827151646⟩) (.splitPhi 107374182
    (.splitTheta 803270285 (.covered .firstNegative ⟨107374182, 161061274⟩ ⟨795309831,
    811230739⟩) (.covered .firstNegative ⟨107374182, 161061274⟩ ⟨811230738, 827151646⟩))
    (.covered .firstNegative ⟨161061273, 214748365⟩ ⟨795309831, 827151646⟩)))))))))

/-- The kernel verifies the selected residual endpoint for every rectangle. -/
theorem coverChecked : cover.check = true := by
  gerver_kernel_decide

end GerverSofa.PartE.ReplayData.Bundle003

namespace GerverSofa.PartE.ReplayData.Bundle004

/-- Verified rectangles indexed by the lower endpoints of the subdivision cells. -/
def cover : RectangleCover :=
  .splitPhi 42205184 (.splitPhi 42047897 (.splitPhi 41733324 (.splitPhi 39359348 (.splitPhi
    35423413 (.splitPhi 31487478 (.splitPhi 13421772 (.splitPhi 0 .empty (.covered
    .firstPositive ⟨13421772, 26843546⟩ ⟨731626204, 739586658⟩)) (.splitPhi 26843545 (.covered
    .firstPositive ⟨26843545, 33554433⟩ ⟨731626204, 739586658⟩) .empty)) (.splitTheta 737596544
    (.covered .firstPositive ⟨33554432, 36909876⟩ ⟨731626204, 738094073⟩) .empty)) (.splitPhi
    38047370 (.splitPhi 36909875 (.covered .firstPositive ⟨36909875, 38587597⟩ ⟨731626204,
    737596545⟩) .empty) (.splitTheta 734113845 (.splitTheta 732621260 (.splitPhi 38587596
    (.covered .firstPositive ⟨38587596, 40265319⟩ ⟨731626204, 732870025⟩) .empty) (.covered
    .firstPositive ⟨38587596, 40265319⟩ ⟨732870024, 734362610⟩)) (.splitTheta 735855194
    (.covered .firstPositive ⟨38587596, 40265319⟩ ⟨734362609, 736103960⟩) (.covered
    .firstPositive ⟨38587596, 40265319⟩ ⟨736103959, 737596545⟩))))) (.splitPhi 41104179
    (.splitPhi 40265318 (.splitTheta 733118789 (.splitTheta 732248114 (.covered .firstPositive
    ⟨40265318, 41104180⟩ ⟨731626204, 732372497⟩) (.covered .firstPositive ⟨40265318, 41104180⟩
    ⟨732372496, 733243172⟩)) (.splitTheta 734238227 (.covered .firstPositive ⟨40265318,
    41104180⟩ ⟨733243171, 734362610⟩) (.covered .firstPositive ⟨40265318, 41104180⟩ ⟨734362609,
    735606431⟩))) (.splitTheta 736228341 (.splitPhi 40671327 .empty (.covered .firstPositive
    ⟨41104179, 41523610⟩ ⟨735108902, 736290533⟩)) (.covered .firstPositive ⟨41104179, 41523610⟩
    ⟨736290532, 736601488⟩))) (.splitPhi 41523609 (.splitTheta 735699717 (.covered
    .firstPositive ⟨41523609, 41733325⟩ ⟨735108902, 735730813⟩) .empty) (.splitTheta 735513144
    (.covered .firstPositive ⟨41733324, 41943041⟩ ⟨735108902, 735544240⟩) (.splitTheta 735699717
    (.covered .firstPositive ⟨41733324, 41943041⟩ ⟨735544239, 735730813⟩) .empty))))) (.splitPhi
    41943040 (.splitTheta 735233284 (.splitTheta 734891233 (.covered .firstPositive ⟨41943040,
    42047898⟩ ⟨734611374, 734906782⟩) (.covered .firstPositive ⟨41943040, 42047898⟩ ⟨734906781,
    735248833⟩)) (.splitTheta 735621978 (.covered .firstPositive ⟨41943040, 42047898⟩
    ⟨735248832, 735637527⟩) (.splitTheta 736072863 (.covered .firstPositive ⟨41943040, 42047898⟩
    ⟨735637526, 736088412⟩) .empty))) (.splitTheta 735264380 (.splitTheta 734829042 (.splitTheta
    734751303 (.covered .firstPositive ⟨42047897, 42100327⟩ ⟨734611374, 734759078⟩) .empty)
    (.splitTheta 735031163 (.splitTheta 734922329 .empty (.splitTheta 734968972 .empty
    (.splitTheta 734984520 .empty (.covered .firstPositive ⟨42047897, 42152756⟩ ⟨735000068,
    735046712⟩)))) (.splitTheta 735124450 (.splitTheta 735077806 (.covered .firstPositive
    ⟨42047897, 42152756⟩ ⟨735046711, 735093355⟩) (.covered .firstPositive ⟨42047897, 42152756⟩
    ⟨735093354, 735139998⟩)) (.splitTheta 735186641 (.covered .firstPositive ⟨42047897,
    42152756⟩ ⟨735139997, 735202189⟩) (.covered .firstPositive ⟨42047897, 42152756⟩ ⟨735202188,
    735279928⟩))))) (.splitTheta 735668621 (.splitTheta 735435405 (.splitTheta 735342118
    (.covered .firstPositive ⟨42047897, 42152756⟩ ⟨735279927, 735357667⟩) (.covered
    .firstPositive ⟨42047897, 42152756⟩ ⟨735357666, 735450954⟩)) (.splitTheta 735544239
    (.covered .firstPositive ⟨42047897, 42152756⟩ ⟨735450953, 735559788⟩) (.covered
    .firstPositive ⟨42047897, 42152756⟩ ⟨735559787, 735684170⟩))) (.splitTheta 735824099
    (.covered .firstPositive ⟨42047897, 42152756⟩ ⟨735684169, 735839648⟩) (.splitTheta 735995124
    (.covered .firstPositive ⟨42047897, 42152756⟩ ⟨735839647, 736010673⟩) (.covered
    .firstPositive ⟨42047897, 42152756⟩ ⟨736010672, 736103960⟩))))))) (.splitPhi 42152755
    (.splitTheta 734968972 (.splitPhi 42144366 (.splitTheta 543581798 .empty (.splitTheta
    734712434 (.splitPhi 42100326 (.covered .firstPositive ⟨42100326, 42152756⟩ ⟨734611374,
    734720209⟩) .empty) (.splitTheta 734751303 (.covered .firstPositive ⟨42100326, 42152756⟩
    ⟨734720208, 734759078⟩) .empty))) (.splitTheta 734774625 (.splitTheta 734689112 (.covered
    .secondNegative ⟨42152755, 42205185⟩ ⟨734611374, 734696887⟩) (.covered .secondNegative
    ⟨42152755, 42205185⟩ ⟨734696886, 734782400⟩)) (.splitTheta 734867912 (.covered
    .secondNegative ⟨42152755, 42205185⟩ ⟨734782399, 734875687⟩) (.covered .secondNegative
    ⟨42152755, 42205185⟩ ⟨734875686, 734976747⟩)))) (.splitTheta 735450953 (.splitTheta
    735194415 (.splitTheta 735077806 (.covered .secondNegative ⟨42152755, 42205185⟩ ⟨734976746,
    735085581⟩) (.covered .secondNegative ⟨42152755, 42205185⟩ ⟨735085580, 735202189⟩))
    (.splitTheta 735318797 (.covered .secondNegative ⟨42152755, 42205185⟩ ⟨735202188,
    735326572⟩) (.covered .secondNegative ⟨42152755, 42205185⟩ ⟨735326571, 735458728⟩)))
    (.splitTheta 735676395 (.splitTheta 735598656 (.covered .secondNegative ⟨42152755, 42205185⟩
    ⟨735458727, 735606431⟩) (.splitTheta 735637526 (.splitTheta 735621978 (.covered
    .firstPositive ⟨42152755, 42205185⟩ ⟨735606430, 735629753⟩) .empty) .empty)) .empty)))
    (.splitTheta 735147771 (.splitTheta 734906781 (.splitTheta 734797947 (.splitTheta 734696886
    (.covered .secondNegative ⟨42205184, 42257613⟩ ⟨734611374, 734704661⟩) (.covered
    .secondNegative ⟨42205184, 42257613⟩ ⟨734704660, 734805722⟩)) (.covered .secondNegative
    ⟨42205184, 42257613⟩ ⟨734805721, 734914556⟩)) (.splitTheta 735023389 (.covered
    .secondNegative ⟨42205184, 42257613⟩ ⟨734914555, 735031164⟩) (.covered .secondNegative
    ⟨42205184, 42257613⟩ ⟨735031163, 735155546⟩))) (.splitTheta 735419857 (.splitTheta 735279927
    (.covered .secondNegative ⟨42205184, 42257613⟩ ⟨735155545, 735287702⟩) (.covered
    .secondNegative ⟨42205184, 42257613⟩ ⟨735287701, 735427632⟩)) (.splitTheta 735567561
    (.covered .secondNegative ⟨42205184, 42257613⟩ ⟨735427631, 735575336⟩) (.splitTheta
    735645300 (.splitTheta 735621978 (.covered .secondNegative ⟨42205184, 42257613⟩ ⟨735575335,
    735629753⟩) .empty) .empty)))))) (.splitPhi 42467328 (.splitPhi 42310041 (.splitPhi 42257612
    (.splitTheta 735186641 (.splitTheta 734930103 (.splitTheta 734813494 (.splitTheta 734704660
    (.covered .secondNegative ⟨42257612, 42310042⟩ ⟨734611374, 734712435⟩) (.covered
    .secondNegative ⟨42257612, 42310042⟩ ⟨734712434, 734821269⟩)) (.covered .secondNegative
    ⟨42257612, 42310042⟩ ⟨734821268, 734937878⟩)) (.splitTheta 735054485 (.covered
    .secondNegative ⟨42257612, 42310042⟩ ⟨734937877, 735062260⟩) (.covered .secondNegative
    ⟨42257612, 42310042⟩ ⟨735062259, 735194416⟩))) (.splitTheta 735489822 (.splitTheta 735326571
    (.covered .secondNegative ⟨42257612, 42310042⟩ ⟨735194415, 735334345⟩) (.splitTheta
    735404309 (.splitTheta 735388762 (.covered .secondNegative ⟨42257612, 42310042⟩ ⟨735334344,
    735396536⟩) .empty) .empty)) (.splitTheta 735777456 .empty (.splitTheta 735932933 .empty
    (.splitTheta 736026220 (.splitTheta 735979577 (.covered .secondNegative ⟨42257612, 42362471⟩
    ⟨735948481, 735995125⟩) (.covered .secondNegative ⟨42257612, 42362471⟩ ⟨735995124,
    736041769⟩)) (.splitTheta 736072863 (.covered .secondNegative ⟨42257612, 42362471⟩
    ⟨736041768, 736088412⟩) .empty)))))) (.splitTheta 735085580 (.splitTheta 734829042
    (.splitTheta 734712434 (.covered .secondNegative ⟨42310041, 42362471⟩ ⟨734611374,
    734720209⟩) (.covered .secondNegative ⟨42310041, 42362471⟩ ⟨734720208, 734836817⟩))
    (.splitTheta 734953424 (.covered .secondNegative ⟨42310041, 42362471⟩ ⟨734836816,
    734961199⟩) (.covered .secondNegative ⟨42310041, 42362471⟩ ⟨734961198, 735093355⟩)))
    (.splitTheta 735225510 (.covered .secondNegative ⟨42310041, 42362471⟩ ⟨735093354,
    735233285⟩) (.splitTheta 735380988 (.covered .secondNegative ⟨42310041, 42362471⟩
    ⟨735233284, 735388763⟩) .empty)))) (.splitPhi 42362470 (.splitTheta 735342118 (.splitTheta
    734937877 (.splitTheta 734797947 (.splitTheta 734704660 (.covered .firstNegative ⟨42362470,
    42467329⟩ ⟨734611374, 734720209⟩) (.covered .firstNegative ⟨42362470, 42467329⟩ ⟨734720208,
    734813495⟩)) (.splitTheta 734875686 (.covered .firstNegative ⟨42362470, 42467329⟩
    ⟨734813494, 734891234⟩) (.covered .firstNegative ⟨42362470, 42467329⟩ ⟨734891233,
    734953425⟩))) (.splitTheta 735139997 (.splitTheta 735046711 (.splitTheta 735000068 (.covered
    .firstNegative ⟨42362470, 42467329⟩ ⟨734953424, 735015616⟩) (.covered .firstNegative
    ⟨42362470, 42467329⟩ ⟨735015615, 735062260⟩)) (.splitTheta 735093354 (.covered
    .firstNegative ⟨42362470, 42467329⟩ ⟨735062259, 735108903⟩) .empty)) .empty)) (.splitTheta
    735699717 .empty (.splitTheta 735886290 (.splitTheta 735793003 (.splitTheta 735746360
    (.covered .secondNegative ⟨42362470, 42467329⟩ ⟨735715265, 735761909⟩) (.covered
    .secondNegative ⟨42362470, 42467329⟩ ⟨735761908, 735808552⟩)) (.splitTheta 735839647
    (.covered .secondNegative ⟨42362470, 42467329⟩ ⟨735808551, 735855195⟩) (.covered
    .secondNegative ⟨42362470, 42467329⟩ ⟨735855194, 735901839⟩))) (.splitTheta 735995124
    (.splitTheta 735932933 (.covered .secondNegative ⟨42362470, 42467329⟩ ⟨735901838,
    735948482⟩) (.covered .secondNegative ⟨42362470, 42467329⟩ ⟨735948481, 736010673⟩))
    (.splitTheta 736057315 (.covered .secondNegative ⟨42362470, 42467329⟩ ⟨736010672,
    736072864⟩) .empty))))) (.splitTheta 735295475 (.splitTheta 734968972 (.covered
    .firstNegative ⟨42467328, 42572186⟩ ⟨734611374, 734984521⟩) (.covered .firstNegative
    ⟨42467328, 42572186⟩ ⟨734984520, 735311024⟩)) (.splitTheta 735575335 (.covered
    .firstNegative ⟨42467328, 42572186⟩ ⟨735311023, 735590884⟩) (.splitTheta 735808551 (.covered
    .firstNegative ⟨42467328, 42572186⟩ ⟨735590883, 735824100⟩) (.splitTheta 736010672 (.covered
    .firstNegative ⟨42467328, 42572186⟩ ⟨735824099, 736026221⟩) (.covered .firstNegative
    ⟨42467328, 42572186⟩ ⟨736026220, 736103960⟩))))))) (.splitPhi 50331648 (.splitPhi 43201331
    (.splitPhi 42572185 (.splitTheta 735357666 (.splitTheta 734984520 (.covered .firstNegative
    ⟨42572185, 42781901⟩ ⟨734611374, 735015616⟩) (.covered .firstNegative ⟨42572185, 42781901⟩
    ⟨735015615, 735388763⟩)) (.splitTheta 735668621 (.covered .firstNegative ⟨42572185,
    42781901⟩ ⟨735388762, 735699718⟩) (.splitTheta 735948481 (.covered .firstNegative ⟨42572185,
    42781901⟩ ⟨735699717, 735979578⟩) (.covered .firstNegative ⟨42572185, 42781901⟩ ⟨735979577,
    736103960⟩)))) (.splitPhi 42781900 (.splitTheta 735482048 (.splitTheta 735046711 (.covered
    .firstNegative ⟨42781900, 43201332⟩ ⟨734611374, 735108903⟩) (.covered .firstNegative
    ⟨42781900, 43201332⟩ ⟨735108902, 735544240⟩)) (.splitTheta 735855194 (.covered
    .firstNegative ⟨42781900, 43201332⟩ ⟨735544239, 735917386⟩) (.covered .firstNegative
    ⟨42781900, 43201332⟩ ⟨735917385, 736103960⟩))) (.covered .firstNegative ⟨43201331, 43620762⟩
    ⟨734611374, 736103960⟩))) (.splitPhi 45298483 (.splitPhi 43620761 (.splitTheta 733865081
    .empty (.splitTheta 734113845 .empty (.covered .firstNegative ⟨43620761, 44459623⟩
    ⟨734238227, 735606431⟩))) (.splitPhi 44459622 (.splitTheta 734113845 .empty (.covered
    .firstNegative ⟨44459622, 45298484⟩ ⟨734238227, 735606431⟩)) (.covered .firstNegative
    ⟨45298483, 46976205⟩ ⟨731626204, 735606431⟩))) (.splitTheta 650955980 (.splitTheta 557003571
    (.splitTheta 523449139 .empty (.splitTheta 530160025 .empty (.covered .firstNegative
    ⟨48526000, 54907634⟩ ⟨536870912, 563714458⟩))) (.splitTheta 603979776 (.splitTheta 583847116
    (.covered .firstNegative ⟨48526000, 54907634⟩ ⟨563714457, 590558004⟩) (.covered
    .firstNegative ⟨48526000, 54907634⟩ ⟨590558003, 610690663⟩)) (.splitTheta 624112435
    (.covered .firstNegative ⟨48526000, 54907634⟩ ⟨610690662, 630823322⟩) .empty))) (.splitPhi
    46976204 (.covered .firstNegative ⟨46976204, 50331649⟩ ⟨731626204, 735606431⟩) (.splitPhi
    48526000 .empty (.covered .firstNegative ⟨50331648, 53687092⟩ ⟨731626204, 735606431⟩))))))
    (.splitPhi 67670900 (.splitTheta 691221299 (.splitPhi 54907633 (.splitTheta 496605593
    (.splitTheta 402653184 (.splitTheta 335544320 .empty (.splitTheta 348966092 .empty (.covered
    .firstNegative ⟨54907633, 67670901⟩ ⟨362387865, 416074957⟩))) (.splitTheta 456340275
    (.covered .firstNegative ⟨54907633, 67670901⟩ ⟨416074956, 469762049⟩) (.covered
    .firstNegative ⟨54907633, 67670901⟩ ⟨469762048, 510027367⟩))) .empty) (.splitTheta 402653184
    (.splitTheta 241591910 (.splitTheta 161061273 (.splitTheta 53687091 .empty (.covered
    .firstNegative ⟨67670900, 93197435⟩ ⟨80530636, 187904820⟩)) (.covered .firstNegative
    ⟨67670900, 93197435⟩ ⟨187904819, 268435457⟩)) (.splitTheta 322122547 (.covered
    .firstNegative ⟨67670900, 93197435⟩ ⟨268435456, 348966093⟩) .empty)) .empty)) (.splitTheta
    778462822 (.splitPhi 54907633 .empty (.splitPhi 61289267 (.splitTheta 718064844 .empty
    (.splitTheta 751619276 (.covered .firstNegative ⟨61289267, 67670901⟩ ⟨724775731, 758330164⟩)
    (.covered .firstNegative ⟨61289267, 67670901⟩ ⟨758330163, 785173709⟩))) .empty)) (.splitPhi
    54907633 .empty (.splitTheta 805306368 (.splitPhi 61289267 (.covered .firstNegative
    ⟨61289267, 67670901⟩ ⟨785173708, 812017255⟩) .empty) (.splitTheta 825439027 (.splitPhi
    61289267 (.covered .firstNegative ⟨61289267, 67670901⟩ ⟨812017254, 832149914⟩) .empty)
    (.splitPhi 61289267 (.splitTheta 845571686 (.covered .firstNegative ⟨61289267, 67670901⟩
    ⟨832149913, 852282573⟩) .empty) .empty)))))) (.splitPhi 118723969 (.splitTheta 671088640
    (.splitTheta 510027366 .empty (.splitPhi 93197434 (.splitPhi 80434167 .empty (.splitTheta
    563714457 .empty (.splitTheta 644245094 (.covered .firstNegative ⟨93197434, 118723970⟩
    ⟨590558003, 671088641⟩) .empty))) (.splitTheta 563714457 .empty (.covered .firstNegative
    ⟨118723969, 144250504⟩ ⟨590558003, 697932186⟩)))) (.splitPhi 80434167 (.splitTheta 751619276
    (.splitTheta 684510412 .empty (.covered .firstNegative ⟨80434167, 93197435⟩ ⟨697932185,
    765041050⟩)) (.splitTheta 805306368 (.covered .firstNegative ⟨80434167, 93197435⟩
    ⟨765041049, 818728141⟩) (.covered .firstNegative ⟨80434167, 93197435⟩ ⟨818728140,
    858993460⟩))) (.splitPhi 93197434 .empty (.splitTheta 778462822 (.covered .firstNegative
    ⟨118723969, 144250504⟩ ⟨697932185, 805306369⟩) .empty)))) (.splitPhi 195303571 (.splitPhi
    144250503 (.splitTheta 429496729 (.splitTheta 214748364 .empty (.splitTheta 375809638
    (.covered .firstNegative ⟨144250503, 195303572⟩ ⟨268435456, 429496730⟩) .empty)) .empty)
    (.splitTheta 429496729 (.splitTheta 214748364 .empty (.covered .firstNegative ⟨195303571,
    246356640⟩ ⟨268435456, 483183821⟩)) (.splitTheta 590558003 (.covered .firstNegative
    ⟨195303571, 246356640⟩ ⟨483183820, 644245095⟩) (.splitTheta 751619276 (.covered
    .firstNegative ⟨195303571, 246356640⟩ ⟨644245094, 805306369⟩) .empty)))) (.splitPhi
    348462776 .empty (.splitPhi 450568912 .empty (.splitPhi 552675049 (.covered .firstNegative
    ⟨552675049, 654781187⟩ ⟨536870912, 858993460⟩) .empty))))))))

/-- The kernel verifies the selected residual endpoint for every rectangle. -/
theorem coverChecked : cover.check = true := by
  gerver_kernel_decide

end GerverSofa.PartE.ReplayData.Bundle004

namespace GerverSofa.PartE.ReplayData.Bundle005

/-- Verified rectangles indexed by the lower endpoints of the subdivision cells. -/
def cover : RectangleCover :=
  .splitPhi 41680896 (.splitTheta 726179698 (.splitTheta 722251507 (.splitTheta 718680424
    (.splitPhi 40894464 (.splitPhi 40684748 (.splitTheta 716894883 (.splitTheta 716180666
    (.splitPhi 40265318 .empty (.covered .secondPositive ⟨40684748, 40894465⟩ ⟨715645004,
    716359221⟩)) (.splitPhi 40265318 .empty (.covered .secondPositive ⟨40684748, 40894465⟩
    ⟨716359220, 717073438⟩))) (.splitTheta 717966207 (.splitTheta 717430545 (.splitPhi 40265318
    .empty (.covered .firstPositive ⟨40684748, 40894465⟩ ⟨717073437, 717609100⟩)) (.splitPhi
    40265318 .empty (.covered .firstPositive ⟨40684748, 40894465⟩ ⟨717609099, 718144763⟩)))
    (.splitPhi 40265318 .empty (.covered .firstPositive ⟨40684748, 40894465⟩ ⟨718144762,
    718858979⟩)))) (.splitTheta 717251991 (.splitTheta 716180666 (.covered .secondPositive
    ⟨40894464, 41104180⟩ ⟨715645004, 716359221⟩) (.splitTheta 716716328 (.covered
    .secondPositive ⟨40894464, 41104180⟩ ⟨716359220, 716894884⟩) (.covered .secondPositive
    ⟨40894464, 41104180⟩ ⟨716894883, 717430546⟩))) (.splitTheta 717787653 (.covered
    .secondPositive ⟨40894464, 41104180⟩ ⟨717430545, 717966208⟩) (.splitTheta 718323316
    (.covered .secondPositive ⟨40894464, 41104180⟩ ⟨717966207, 718501871⟩) .empty))))
    (.splitTheta 717073437 (.splitPhi 41104179 (.splitTheta 716002112 (.covered .secondPositive
    ⟨41104179, 41313895⟩ ⟨715645004, 716180667⟩) (.splitTheta 716537774 (.covered
    .secondPositive ⟨41104179, 41313895⟩ ⟨716180666, 716716329⟩) (.covered .secondPositive
    ⟨41104179, 41313895⟩ ⟨716716328, 717251992⟩))) (.splitPhi 41313894 (.splitTheta 716002112
    (.covered .secondPositive ⟨41313894, 41523610⟩ ⟨715645004, 716180667⟩) (.splitTheta
    716537774 (.covered .secondPositive ⟨41313894, 41523610⟩ ⟨716180666, 716716329⟩) (.covered
    .secondPositive ⟨41313894, 41523610⟩ ⟨716716328, 717251992⟩))) (.splitTheta 716002112
    (.covered .secondPositive ⟨41523609, 41733325⟩ ⟨715645004, 716180667⟩) (.splitTheta
    716537774 (.covered .secondPositive ⟨41523609, 41733325⟩ ⟨716180666, 716716329⟩) (.covered
    .secondPositive ⟨41523609, 41733325⟩ ⟨716716328, 717251992⟩))))) (.splitPhi 41104179
    (.splitTheta 717609099 (.covered .secondPositive ⟨41104179, 41313895⟩ ⟨717251991,
    717787654⟩) (.splitTheta 718144762 (.covered .secondPositive ⟨41104179, 41313895⟩
    ⟨717787653, 718323317⟩) .empty)) (.splitPhi 41313894 (.splitTheta 717787653 (.splitTheta
    717609099 (.covered .secondPositive ⟨41313894, 41523610⟩ ⟨717251991, 717787654⟩) .empty)
    .empty) .empty)))) (.splitPhi 40894464 (.splitTheta 720287411 (.splitTheta 719394641
    (.splitPhi 40684748 (.splitPhi 40265318 .empty (.covered .firstPositive ⟨40684748, 40894465⟩
    ⟨718858978, 719573196⟩)) .empty) (.splitPhi 40684748 (.splitPhi 40265318 (.covered
    .firstPositive ⟨40265318, 40684749⟩ ⟨719573195, 720644521⟩) (.covered .firstPositive
    ⟨40684748, 40894465⟩ ⟨719573195, 720465966⟩)) .empty)) (.splitTheta 721358736 (.splitPhi
    40684748 (.splitPhi 40265318 (.covered .firstPositive ⟨40265318, 40684749⟩ ⟨720644520,
    721715845⟩) (.splitTheta 721180182 (.covered .firstPositive ⟨40684748, 40894465⟩ ⟨720465965,
    721358737⟩) .empty)) (.splitTheta 721001628 (.splitTheta 720465965 .empty (.covered
    .firstPositive ⟨40894464, 41104180⟩ ⟨720644520, 721180183⟩)) .empty)) (.splitPhi 40684748
    (.splitPhi 40265318 (.covered .firstPositive ⟨40265318, 40684749⟩ ⟨721715844, 723144279⟩)
    .empty) .empty))) .empty)) (.splitPhi 41418752 (.splitPhi 41104179 (.splitPhi 40684748
    (.splitPhi 40265318 (.splitTheta 724215602 (.splitTheta 722787169 (.covered .firstPositive
    ⟨40265318, 40684749⟩ ⟨721715844, 723144279⟩) (.covered .firstPositive ⟨40265318, 40684749⟩
    ⟨723144278, 724572712⟩)) (.covered .firstPositive ⟨40265318, 40684749⟩ ⟨724572711,
    726358253⟩)) .empty) (.splitTheta 724215602 .empty (.splitTheta 724929819 (.splitTheta
    724394157 .empty (.covered .firstPositive ⟨41104179, 41313895⟩ ⟨724572711, 725108374⟩))
    (.splitTheta 725465481 (.covered .firstPositive ⟨41104179, 41313895⟩ ⟨725108373, 725644037⟩)
    (.covered .firstPositive ⟨41104179, 41313895⟩ ⟨725644036, 726358253⟩))))) (.splitPhi
    41313894 (.splitTheta 724126325 (.splitTheta 723144278 .empty (.splitTheta 723769217
    (.splitTheta 723412109 .empty (.covered .secondPositive ⟨41313894, 41418753⟩ ⟨723501386,
    723858495⟩)) (.covered .firstPositive ⟨41313894, 41418753⟩ ⟨723858494, 724215603⟩)))
    (.splitTheta 725108373 (.splitTheta 724572711 (.covered .firstPositive ⟨41313894, 41418753⟩
    ⟨724215602, 724661989⟩) (.covered .firstPositive ⟨41313894, 41418753⟩ ⟨724661988,
    725197651⟩)) .empty)) (.splitTheta 724037048 (.splitTheta 723144278 .empty (.splitTheta
    723412109 .empty (.splitTheta 723769217 (.covered .secondPositive ⟨41418752, 41523610⟩
    ⟨723501386, 723858495⟩) (.covered .secondPositive ⟨41418752, 41523610⟩ ⟨723858494,
    724126326⟩)))) (.splitTheta 724840542 (.splitTheta 724304879 (.covered .secondPositive
    ⟨41418752, 41523610⟩ ⟨724126325, 724394158⟩) (.splitTheta 724572711 (.covered
    .secondPositive ⟨41418752, 41523610⟩ ⟨724394157, 724661989⟩) (.covered .secondPositive
    ⟨41418752, 41523610⟩ ⟨724661988, 724929820⟩))) (.splitTheta 725376204 (.splitTheta 725108373
    (.covered .firstPositive ⟨41418752, 41523610⟩ ⟨724929819, 725197651⟩) .empty) .empty)))))
    (.splitPhi 41523609 (.splitTheta 724215602 (.splitTheta 723322832 (.splitTheta 722787169
    .empty (.splitTheta 722965723 .empty (.covered .secondPositive ⟨41523609, 41628468⟩
    ⟨723055000, 723412110⟩))) (.splitTheta 723679940 (.covered .secondPositive ⟨41523609,
    41628468⟩ ⟨723412109, 723769218⟩) (.splitTheta 723947771 (.covered .secondPositive
    ⟨41523609, 41628468⟩ ⟨723769217, 724037049⟩) (.covered .secondPositive ⟨41523609, 41628468⟩
    ⟨724037048, 724304880⟩)))) (.splitTheta 725197650 (.splitTheta 724751265 (.splitTheta
    724483434 (.covered .secondPositive ⟨41523609, 41628468⟩ ⟨724304879, 724572712⟩) (.covered
    .secondPositive ⟨41523609, 41628468⟩ ⟨724572711, 724840543⟩)) .empty) .empty)) (.splitTheta
    724126325 (.splitTheta 723322832 (.splitTheta 722787169 .empty (.splitTheta 722965723 .empty
    (.covered .secondPositive ⟨41628467, 41733325⟩ ⟨723055000, 723412110⟩))) (.splitTheta
    723590663 (.covered .secondPositive ⟨41628467, 41733325⟩ ⟨723412109, 723679941⟩)
    (.splitTheta 723858494 (.covered .secondPositive ⟨41628467, 41733325⟩ ⟨723679940,
    723947772⟩) (.covered .secondPositive ⟨41628467, 41733325⟩ ⟨723947771, 724215603⟩))))
    (.splitTheta 725108373 (.splitTheta 724572711 (.splitTheta 724394157 (.covered
    .secondPositive ⟨41628467, 41733325⟩ ⟨724215602, 724483435⟩) .empty) .empty) .empty)))))
    (.splitPhi 40265318 (.splitPhi 38587596 (.splitPhi 33554432 (.splitPhi 26843545 (.splitPhi
    13421772 (.splitPhi 0 .empty (.covered .firstPositive ⟨13421772, 26843546⟩ ⟨747547110,
    763468018⟩)) (.covered .firstPositive ⟨26843545, 33554433⟩ ⟨747547110, 759487792⟩))
    (.splitTheta 757000149 (.covered .firstPositive ⟨33554432, 36909876⟩ ⟨747547110, 757497678⟩)
    (.covered .firstPositive ⟨33554432, 36909876⟩ ⟨757497677, 759487792⟩))) (.splitTheta
    750283516 (.splitPhi 36909875 (.splitTheta 749785988 (.covered .firstPositive ⟨36909875,
    38587597⟩ ⟨747547110, 750034753⟩) .empty) (.splitTheta 749785988 (.covered .firstPositive
    ⟨38587596, 40265319⟩ ⟨747547110, 750034753⟩) .empty)) (.splitTheta 753019922 .empty
    (.splitTheta 756005092 .empty (.splitTheta 757497677 .empty (.covered .firstPositive
    ⟨36909875, 40265319⟩ ⟨757995206, 759487792⟩)))))) (.splitTheta 750781045 (.splitTheta
    728143794 (.covered .firstPositive ⟨40265318, 40684749⟩ ⟨726358252, 728500903⟩) (.covered
    .firstPositive ⟨40265318, 41104180⟩ ⟨747547110, 750905428⟩)) (.splitTheta 754636889
    (.covered .firstPositive ⟨40265318, 41104180⟩ ⟨750905427, 754761272⟩) (.splitTheta 756253856
    (.splitTheta 755631946 (.covered .firstPositive ⟨40265318, 41104180⟩ ⟨754761271, 755756329⟩)
    .empty) .empty)))) (.splitPhi 41104179 (.splitTheta 750407898 (.splitTheta 728322348
    (.splitPhi 40684748 (.splitTheta 727072469 .empty (.covered .firstPositive ⟨40684748,
    41104180⟩ ⟨727429577, 728500903⟩)) (.splitTheta 726893915 (.covered .firstPositive
    ⟨41104179, 41313895⟩ ⟨726358252, 727072470⟩) (.splitTheta 727786685 (.covered .firstPositive
    ⟨41104179, 41313895⟩ ⟨727072469, 727965240⟩) (.covered .firstPositive ⟨41104179, 41313895⟩
    ⟨727965239, 728500903⟩)))) (.splitTheta 749288460 (.splitTheta 748293403 (.covered
    .firstPositive ⟨41104179, 41943041⟩ ⟨747547110, 748417786⟩) (.covered .firstPositive
    ⟨41104179, 41943041⟩ ⟨748417785, 749412843⟩)) (.covered .firstPositive ⟨41104179, 41943041⟩
    ⟨749412842, 750532281⟩))) (.splitTheta 753144304 (.splitTheta 751651719 (.covered
    .firstPositive ⟨41104179, 41943041⟩ ⟨750532280, 751776102⟩) (.covered .firstPositive
    ⟨41104179, 41943041⟩ ⟨751776101, 753268687⟩)) (.splitTheta 754885653 (.covered
    .firstPositive ⟨41104179, 41943041⟩ ⟨753268686, 755010037⟩) (.splitTheta 755756328
    (.splitTheta 755631946 (.covered .firstPositive ⟨41104179, 41943041⟩ ⟨755010036, 755756329⟩)
    .empty) .empty)))) (.splitTheta 727295661 (.splitTheta 726983192 (.splitTheta 726626083
    .empty (.splitPhi 41523609 (.splitPhi 41313894 .empty (.splitTheta 726715360 .empty
    (.covered .firstPositive ⟨41523609, 41628468⟩ ⟨726804637, 727072470⟩))) .empty)) (.splitPhi
    41628467 (.splitPhi 41523609 (.splitPhi 41313894 .empty (.covered .firstPositive ⟨41523609,
    41628468⟩ ⟨727072469, 727340301⟩)) .empty) .empty)) (.splitPhi 41523609 (.splitTheta
    727965239 (.splitTheta 727608131 (.splitPhi 41313894 .empty (.covered .firstPositive
    ⟨41523609, 41628468⟩ ⟨727340300, 727697409⟩)) (.splitPhi 41313894 .empty (.covered
    .firstPositive ⟨41523609, 41628468⟩ ⟨727697408, 728054517⟩))) (.splitPhi 41313894 .empty
    (.covered .firstPositive ⟨41523609, 41628468⟩ ⟨728054516, 728500903⟩))) .empty)))))
    (.splitPhi 41943040 (.splitTheta 726447529 (.splitPhi 41733324 (.splitTheta 722430061
    (.splitTheta 719394641 (.splitTheta 717073437 (.splitTheta 716359220 (.covered
    .firstNegative ⟨41733324, 41943041⟩ ⟨715645004, 716537775⟩) (.covered .firstNegative
    ⟨41733324, 41943041⟩ ⟨716537774, 717251992⟩)) (.splitTheta 718323316 (.splitTheta 717787653
    (.covered .firstNegative ⟨41733324, 41943041⟩ ⟨717251991, 717966208⟩) (.covered
    .firstNegative ⟨41733324, 41943041⟩ ⟨717966207, 718501871⟩)) (.splitTheta 718858978
    (.covered .firstNegative ⟨41733324, 41943041⟩ ⟨718501870, 719037533⟩) .empty))) .empty)
    (.splitTheta 724394157 (.splitTheta 723501386 (.splitTheta 722876446 (.splitTheta 722519338
    .empty (.covered .secondPositive ⟨41733324, 41838183⟩ ⟨722608615, 722965724⟩)) (.splitTheta
    723233555 (.covered .secondPositive ⟨41733324, 41838183⟩ ⟨722965723, 723322833⟩) (.covered
    .secondPositive ⟨41733324, 41838183⟩ ⟨723322832, 723590664⟩))) (.splitTheta 724037048
    (.splitTheta 723769217 (.covered .secondPositive ⟨41733324, 41838183⟩ ⟨723590663,
    723858495⟩) (.covered .secondPositive ⟨41733324, 41838183⟩ ⟨723858494, 724126326⟩))
    (.splitTheta 724304879 (.covered .secondPositive ⟨41733324, 41838183⟩ ⟨724126325,
    724394158⟩) .empty))) .empty)) (.splitPhi 41838182 (.splitTheta 723858494 (.splitTheta
    722519338 .empty (.splitTheta 723322832 (.splitTheta 722965723 (.covered .firstNegative
    ⟨41838182, 41943041⟩ ⟨722608615, 723055001⟩) (.covered .firstNegative ⟨41838182, 41943041⟩
    ⟨723055000, 723412110⟩)) (.splitTheta 723590663 (.covered .firstNegative ⟨41838182,
    41943041⟩ ⟨723412109, 723679941⟩) (.covered .firstNegative ⟨41838182, 41943041⟩ ⟨723679940,
    723947772⟩)))) (.splitTheta 725108373 (.splitTheta 724483434 (.splitTheta 724126325
    (.covered .secondPositive ⟨41838182, 41943041⟩ ⟨723947771, 724215603⟩) .empty) .empty)
    .empty)) (.splitTheta 722430061 (.splitTheta 718858978 (.splitTheta 716359220 (.splitTheta
    714573679 .empty (.splitTheta 715645004 (.covered .firstNegative ⟨41943040, 42362471⟩
    ⟨714930787, 716002113⟩) .empty)) .empty) (.splitTheta 721001628 .empty (.splitTheta
    721715844 .empty (.splitTheta 722251507 (.covered .firstNegative ⟨41943040, 42152756⟩
    ⟨721894399, 722430062⟩) .empty)))) (.splitTheta 725108373 .empty (.splitTheta 725822590
    (.splitTheta 725465481 .empty (.splitTheta 725554758 .empty (.covered .firstNegative
    ⟨41943040, 42047898⟩ ⟨725644036, 725911868⟩))) .empty))))) (.splitPhi 41838182 (.splitPhi
    41785753 (.splitPhi 41733324 (.splitTheta 727518854 (.splitTheta 727072469 .empty
    (.splitTheta 727295661 .empty (.splitTheta 727340300 .empty (.covered .secondPositive
    ⟨41733324, 41785754⟩ ⟨727384938, 727563494⟩)))) (.splitTheta 727965239 (.splitTheta
    727697408 (.covered .secondPositive ⟨41733324, 41785754⟩ ⟨727563493, 727742048⟩)
    (.splitTheta 727831324 (.covered .secondPositive ⟨41733324, 41785754⟩ ⟨727742047,
    727875963⟩) (.covered .secondPositive ⟨41733324, 41785754⟩ ⟨727875962, 728009879⟩)))
    (.splitTheta 728233071 (.splitTheta 728099155 (.covered .secondPositive ⟨41733324, 41785754⟩
    ⟨728009878, 728143795⟩) (.covered .firstPositive ⟨41733324, 41785754⟩ ⟨728143794,
    728277710⟩)) (.splitTheta 728366986 (.covered .firstPositive ⟨41733324, 41785754⟩
    ⟨728277709, 728411626⟩) .empty)))) (.splitTheta 727652770 (.splitTheta 727206384 .empty
    (.splitTheta 727340300 .empty (.splitTheta 727518854 (.covered .secondPositive ⟨41785753,
    41838183⟩ ⟨727384938, 727563494⟩) (.covered .secondPositive ⟨41785753, 41838183⟩ ⟨727563493,
    727697409⟩)))) (.splitTheta 728054516 (.splitTheta 727786685 (.covered .secondPositive
    ⟨41785753, 41838183⟩ ⟨727697408, 727831325⟩) (.splitTheta 727920601 (.covered
    .secondPositive ⟨41785753, 41838183⟩ ⟨727831324, 727965240⟩) (.covered .secondPositive
    ⟨41785753, 41838183⟩ ⟨727965239, 728099156⟩))) .empty))) (.splitTheta 727429577 (.splitTheta
    726938553 .empty (.splitTheta 727251023 (.splitTheta 727072469 .empty (.covered
    .secondPositive ⟨41838182, 41890612⟩ ⟨727117107, 727295662⟩)) (.covered .secondPositive
    ⟨41838182, 41890612⟩ ⟨727295661, 727474216⟩))) (.splitTheta 727965239 (.splitTheta 727697408
    (.splitTheta 727563493 (.covered .secondPositive ⟨41838182, 41890612⟩ ⟨727474215,
    727608132⟩) (.covered .secondPositive ⟨41838182, 41890612⟩ ⟨727608131, 727742048⟩))
    (.splitTheta 727831324 (.covered .secondPositive ⟨41838182, 41890612⟩ ⟨727742047,
    727875963⟩) (.covered .secondPositive ⟨41838182, 41890612⟩ ⟨727875962, 728009879⟩)))
    .empty))) (.splitPhi 41890611 (.splitTheta 727518854 (.splitTheta 726983192 .empty
    (.splitTheta 727251023 (.splitTheta 727072469 .empty (.covered .secondPositive ⟨41890611,
    41943041⟩ ⟨727117107, 727295662⟩)) (.splitTheta 727384938 (.covered .secondPositive
    ⟨41890611, 41943041⟩ ⟨727295661, 727429578⟩) (.covered .secondPositive ⟨41890611, 41943041⟩
    ⟨727429577, 727563494⟩)))) (.splitTheta 727965239 (.splitTheta 727786685 (.splitTheta
    727652770 (.covered .secondPositive ⟨41890611, 41943041⟩ ⟨727563493, 727697409⟩) (.covered
    .secondPositive ⟨41890611, 41943041⟩ ⟨727697408, 727831325⟩)) (.splitTheta 727920601
    (.covered .secondPositive ⟨41890611, 41943041⟩ ⟨727831324, 727965240⟩) .empty)) .empty))
    (.splitTheta 727652770 (.splitTheta 727206384 .empty (.splitTheta 727384938 .empty
    (.splitTheta 727518854 (.covered .firstNegative ⟨41943040, 41995469⟩ ⟨727429577, 727563494⟩)
    (.covered .secondPositive ⟨41943040, 41995469⟩ ⟨727563493, 727697409⟩)))) (.splitTheta
    728099155 (.splitTheta 727875962 (.splitTheta 727786685 (.covered .secondPositive ⟨41943040,
    41995469⟩ ⟨727697408, 727831325⟩) .empty) .empty) .empty))))) (.splitPhi 43620761
    (.splitTheta 725197650 (.splitTheta 721358736 (.splitTheta 718501870 (.splitPhi 42362470
    (.splitTheta 716716328 (.splitTheta 714573679 .empty (.covered .firstNegative ⟨42362470,
    42781901⟩ ⟨714930787, 717073438⟩)) (.covered .firstNegative ⟨42362470, 42781901⟩ ⟨717073437,
    718858979⟩)) (.splitTheta 715645004 (.covered .firstNegative ⟨42781900, 43620762⟩
    ⟨714216570, 716359221⟩) (.splitTheta 717787653 (.covered .firstNegative ⟨42781900, 43620762⟩
    ⟨716359220, 718501871⟩) .empty))) (.splitTheta 719930303 (.splitPhi 42362470 (.covered
    .firstNegative ⟨42362470, 42781901⟩ ⟨718858978, 720287412⟩) .empty) (.splitPhi 42152755
    .empty (.splitPhi 42362470 (.covered .firstNegative ⟨42362470, 42781901⟩ ⟨720287411,
    721715845⟩) .empty)))) (.splitTheta 723679940 (.splitPhi 42152755 (.splitTheta 722787169
    (.splitTheta 721715844 .empty (.covered .firstNegative ⟨42152755, 42362471⟩ ⟨721894399,
    722965724⟩)) (.covered .firstNegative ⟨42152755, 42362471⟩ ⟨722965723, 723858495⟩))
    (.splitTheta 722430061 (.splitPhi 42362470 (.covered .firstNegative ⟨42362470, 42781901⟩
    ⟨721715844, 722787170⟩) .empty) (.splitPhi 42362470 (.covered .firstNegative ⟨42362470,
    42781901⟩ ⟨722787169, 723858495⟩) .empty))) (.splitTheta 724394157 (.splitPhi 42152755
    (.covered .firstNegative ⟨42152755, 42362471⟩ ⟨723858494, 724572712⟩) .empty) (.splitPhi
    42152755 (.splitPhi 42047897 .empty (.covered .firstNegative ⟨42152755, 42362471⟩
    ⟨724572711, 725286928⟩)) .empty)))) (.splitTheta 727295661 (.splitPhi 42047897 (.splitTheta
    726536806 (.splitTheta 726090421 (.splitTheta 725554758 .empty (.covered .firstNegative
    ⟨42047897, 42152756⟩ ⟨725644036, 726179699⟩)) (.covered .firstNegative ⟨42047897, 42152756⟩
    ⟨726179698, 726626084⟩)) (.splitPhi 41995468 .empty (.splitTheta 726893915 (.covered
    .firstNegative ⟨42047897, 42152756⟩ ⟨726626083, 726983193⟩) (.covered .firstNegative
    ⟨42047897, 42152756⟩ ⟨726983192, 727340301⟩)))) (.splitTheta 726179698 (.splitPhi 42152755
    (.splitTheta 725644036 (.covered .firstNegative ⟨42152755, 42362471⟩ ⟨725286927, 725822591⟩)
    (.covered .firstNegative ⟨42152755, 42362471⟩ ⟨725822590, 726358253⟩)) .empty) .empty))
    (.splitTheta 727875962 (.splitPhi 41995468 (.splitTheta 727652770 (.splitTheta 727384938
    .empty (.covered .firstNegative ⟨41995468, 42047898⟩ ⟨727429577, 727697409⟩)) (.covered
    .firstNegative ⟨41995468, 42047898⟩ ⟨727697408, 727920602⟩)) (.splitPhi 42047897
    (.splitTheta 727518854 (.covered .firstNegative ⟨42047897, 42152756⟩ ⟨727340300, 727608132⟩)
    (.splitTheta 727786685 (.covered .firstNegative ⟨42047897, 42152756⟩ ⟨727608131, 727875963⟩)
    .empty)) .empty)) (.splitPhi 41995468 (.splitTheta 728233071 (.splitTheta 728054516
    (.covered .firstNegative ⟨41995468, 42047898⟩ ⟨727920601, 728099156⟩) (.covered
    .firstNegative ⟨41995468, 42047898⟩ ⟨728099155, 728277710⟩)) (.splitTheta 728366986
    (.covered .firstNegative ⟨41995468, 42047898⟩ ⟨728277709, 728411626⟩) .empty)) .empty))))
    (.splitPhi 44459622 (.splitTheta 752398012 (.splitTheta 748666549 (.covered .firstNegative
    ⟨44459622, 45298484⟩ ⟨746552054, 748790932⟩) (.splitTheta 750656663 (.covered .firstNegative
    ⟨44459622, 45298484⟩ ⟨748790931, 750781046⟩) (.covered .firstNegative ⟨44459622, 45298484⟩
    ⟨750781045, 752522395⟩))) (.splitTheta 756378238 (.splitTheta 753890597 (.covered
    .firstNegative ⟨44459622, 45298484⟩ ⟨752522394, 754014980⟩) (.splitTheta 755258800 (.covered
    .firstNegative ⟨44459622, 45298484⟩ ⟨754014979, 755383183⟩) (.covered .firstNegative
    ⟨44459622, 45298484⟩ ⟨755383182, 756502622⟩))) (.splitTheta 758243970 (.splitTheta 757373295
    (.covered .firstNegative ⟨44459622, 45298484⟩ ⟨756502621, 757497678⟩) (.covered
    .firstNegative ⟨44459622, 45298484⟩ ⟨757497677, 758368353⟩)) (.splitTheta 758990262
    (.covered .firstNegative ⟨44459622, 45298484⟩ ⟨758368352, 759114645⟩) (.covered
    .firstNegative ⟨44459622, 45298484⟩ ⟨759114644, 759487792⟩))))) (.splitPhi 46976204
    (.splitPhi 45298483 (.splitTheta 753268686 (.splitTheta 749039695 (.covered .firstNegative
    ⟨45298483, 46976205⟩ ⟨746552054, 749288461⟩) (.splitTheta 751278573 (.covered .firstNegative
    ⟨45298483, 46976205⟩ ⟨749288460, 751527338⟩) (.covered .firstNegative ⟨45298483, 46976205⟩
    ⟨751527337, 753517452⟩))) (.splitTheta 756502621 (.splitTheta 755010036 (.covered
    .firstNegative ⟨45298483, 46976205⟩ ⟨753517451, 755258801⟩) (.covered .firstNegative
    ⟨45298483, 46976205⟩ ⟨755258800, 756751386⟩)) (.splitTheta 757746441 (.covered
    .firstNegative ⟨45298483, 46976205⟩ ⟨756751385, 757995207⟩) (.covered .firstNegative
    ⟨45298483, 46976205⟩ ⟨757995206, 759239027⟩)))) (.splitTheta 751527337 (.splitTheta
    748542167 (.covered .firstNegative ⟨46976204, 50331649⟩ ⟨745556997, 749039696⟩) (.covered
    .firstNegative ⟨46976204, 50331649⟩ ⟨749039695, 752024866⟩)) (.splitTheta 754014979
    (.covered .firstNegative ⟨46976204, 50331649⟩ ⟨752024865, 754512508⟩) (.splitTheta 756005092
    (.covered .firstNegative ⟨46976204, 50331649⟩ ⟨754512507, 756502622⟩) .empty)))) (.splitPhi
    53687091 (.splitPhi 50331648 (.covered .firstNegative ⟨50331648, 53687092⟩ ⟨745556997,
    757497678⟩) (.splitTheta 745556997 (.covered .firstNegative ⟨53687091, 60397978⟩ ⟨731626204,
    746552055⟩) .empty)) (.splitPhi 60397977 (.covered .firstNegative ⟨60397977, 67108865⟩
    ⟨731626204, 747547111⟩) (.splitPhi 67108864 (.covered .firstNegative ⟨67108864, 80530637⟩
    ⟨731626204, 747547111⟩) (.covered .firstNegative ⟨80530636, 107374183⟩ ⟨731626204,
    747547111⟩))))))))

/-- The kernel verifies the selected residual endpoint for every rectangle. -/
theorem coverChecked : cover.check = true := by
  gerver_kernel_decide

end GerverSofa.PartE.ReplayData.Bundle005

namespace GerverSofa.PartE.ReplayData.Bundle006

/-- Verified rectangles indexed by the lower endpoints of the subdivision cells. -/
def cover : RectangleCover :=
  .splitPhi 42205184 (.splitPhi 42047897 (.splitTheta 735077806 (.splitPhi 41943040 (.splitPhi
    41733324 (.splitPhi 41523609 (.splitPhi 41104179 (.covered .firstPositive ⟨41104179,
    41523610⟩ ⟨734113845, 735108903⟩) (.splitTheta 734984520 (.covered .firstPositive ⟨41523609,
    41733325⟩ ⟨734113845, 735015616⟩) (.covered .firstPositive ⟨41523609, 41733325⟩ ⟨735015615,
    735108903⟩))) (.splitTheta 734642469 (.splitTheta 734331514 (.covered .firstPositive
    ⟨41733324, 41943041⟩ ⟨734113845, 734362610⟩) (.covered .firstPositive ⟨41733324, 41943041⟩
    ⟨734362609, 734673566⟩)) (.splitTheta 734984520 (.covered .firstPositive ⟨41733324,
    41943041⟩ ⟨734673565, 735015616⟩) (.covered .firstPositive ⟨41733324, 41943041⟩ ⟨735015615,
    735108903⟩)))) (.splitTheta 734051654 (.splitTheta 733880629 (.splitTheta 733725151
    (.covered .firstPositive ⟨41943040, 42047898⟩ ⟨733616317, 733740700⟩) (.covered
    .firstPositive ⟨41943040, 42047898⟩ ⟨733740699, 733896178⟩)) (.covered .firstPositive
    ⟨41943040, 42047898⟩ ⟨733896177, 734067203⟩)) (.splitTheta 734253775 (.covered
    .firstPositive ⟨41943040, 42047898⟩ ⟨734067202, 734269324⟩) (.splitTheta 734486991 (.covered
    .firstPositive ⟨41943040, 42047898⟩ ⟨734269323, 734502540⟩) (.covered .firstPositive
    ⟨41943040, 42047898⟩ ⟨734502539, 734611375⟩))))) (.splitTheta 734129393 (.splitTheta
    733826212 (.splitTheta 733709603 (.covered .firstPositive ⟨42047897, 42100327⟩ ⟨733616317,
    733717378⟩) (.covered .firstPositive ⟨42047897, 42100327⟩ ⟨733717377, 733833987⟩))
    (.splitTheta 733966142 (.covered .firstPositive ⟨42047897, 42100327⟩ ⟨733833986, 733973916⟩)
    (.covered .firstPositive ⟨42047897, 42100327⟩ ⟨733973915, 734137168⟩))) (.splitTheta
    734315966 (.covered .firstPositive ⟨42047897, 42100327⟩ ⟨734137167, 734323741⟩) (.splitTheta
    734533635 (.covered .firstPositive ⟨42047897, 42100327⟩ ⟨734323740, 734541410⟩) (.covered
    .firstPositive ⟨42047897, 42100327⟩ ⟨734541409, 734611375⟩))))) (.splitPhi 40265318
    (.splitPhi 33554432 (.splitPhi 26843545 (.splitPhi 13421772 (.splitPhi 0 .empty (.covered
    .firstPositive ⟨13421772, 26843546⟩ ⟨763468017, 771428472⟩)) (.covered .firstPositive
    ⟨26843545, 33554433⟩ ⟨759487791, 771428472⟩)) (.covered .firstPositive ⟨33554432, 36909876⟩
    ⟨759487791, 771428472⟩)) (.splitTheta 764214310 (.splitTheta 761975432 (.splitTheta
    760482847 (.splitPhi 36909875 (.covered .firstPositive ⟨36909875, 40265319⟩ ⟨759487791,
    760980377⟩) (.splitTheta 759736555 .empty (.covered .firstPositive ⟨40265318, 41943041⟩
    ⟨759985319, 760731612⟩))) (.splitPhi 36909875 (.covered .firstPositive ⟨36909875, 40265319⟩
    ⟨760980376, 762472962⟩) (.splitTheta 761229140 (.covered .firstPositive ⟨40265318, 41943041⟩
    ⟨760731611, 761477905⟩) (.covered .firstPositive ⟨40265318, 41943041⟩ ⟨761477904,
    762224197⟩)))) (.splitPhi 36909875 (.covered .firstPositive ⟨36909875, 40265319⟩ ⟨762472961,
    764463075⟩) (.splitTheta 762970489 (.covered .firstPositive ⟨40265318, 41943041⟩ ⟨762224196,
    763219254⟩) (.covered .firstPositive ⟨40265318, 41943041⟩ ⟨763219253, 764463075⟩))))
    (.splitPhi 36909875 (.splitTheta 768443301 (.splitTheta 765955659 (.covered .firstPositive
    ⟨36909875, 40265319⟩ ⟨764463074, 766453188⟩) (.covered .firstPositive ⟨36909875, 40265319⟩
    ⟨766453187, 768940830⟩)) (.covered .firstPositive ⟨36909875, 40265319⟩ ⟨768940829,
    771428472⟩)) (.splitTheta 766950716 (.splitTheta 765458131 (.covered .firstPositive
    ⟨40265318, 41943041⟩ ⟨764463074, 765706896⟩) (.covered .firstPositive ⟨40265318, 41943041⟩
    ⟨765706895, 767199481⟩)) (.splitTheta 768692065 (.covered .firstPositive ⟨40265318,
    41943041⟩ ⟨767199480, 768940830⟩) (.covered .firstPositive ⟨40265318, 41943041⟩ ⟨768940829,
    770433415⟩)))))) (.splitTheta 764960602 (.splitTheta 762224196 (.splitTheta 760607229 .empty
    (.splitTheta 761353522 (.splitTheta 760980376 (.covered .firstPositive ⟨41943040, 42781901⟩
    ⟨760731611, 761104759⟩) (.covered .firstPositive ⟨41943040, 42781901⟩ ⟨761104758,
    761477905⟩)) (.splitTheta 761726668 (.covered .firstPositive ⟨41943040, 42781901⟩
    ⟨761477904, 761851051⟩) (.covered .firstPositive ⟨41943040, 42781901⟩ ⟨761851050,
    762348580⟩)))) (.splitTheta 763343635 (.splitTheta 762721725 (.covered .firstPositive
    ⟨41943040, 42781901⟩ ⟨762348579, 762846108⟩) (.covered .firstPositive ⟨41943040, 42781901⟩
    ⟨762846107, 763468018⟩)) (.splitTheta 764089928 (.covered .firstPositive ⟨41943040,
    42781901⟩ ⟨763468017, 764214311⟩) (.covered .firstPositive ⟨41943040, 42781901⟩ ⟨764214310,
    765084985⟩)))) (.splitTheta 767075098 (.splitTheta 765955659 (.covered .firstPositive
    ⟨41943040, 42781901⟩ ⟨765084984, 766080042⟩) (.covered .firstPositive ⟨41943040, 42781901⟩
    ⟨766080041, 767199481⟩)) (.splitTheta 768318919 (.covered .firstPositive ⟨41943040,
    42781901⟩ ⟨767199480, 768443302⟩) (.splitTheta 769811504 (.covered .firstPositive ⟨41943040,
    42781901⟩ ⟨768443301, 769935887⟩) (.covered .firstPositive ⟨41943040, 42781901⟩ ⟨769935886,
    770433415⟩))))))) (.splitTheta 734121619 (.splitTheta 733857307 (.splitTheta 733732925
    (.splitTheta 733662960 (.splitPhi 42126540 .empty (.splitPhi 42152755 .empty (.splitTheta
    733631865 .empty (.splitTheta 733639639 .empty (.covered .secondNegative ⟨42205184,
    42257613⟩ ⟨733647412, 733670735⟩))))) (.splitPhi 42100326 .empty (.splitPhi 42152755 .empty
    (.splitTheta 733686282 (.covered .secondNegative ⟨42205184, 42257613⟩ ⟨733670734,
    733694057⟩) (.splitTheta 733709603 (.covered .secondNegative ⟨42205184, 42257613⟩
    ⟨733694056, 733717378⟩) (.covered .secondNegative ⟨42205184, 42257613⟩ ⟨733717377,
    733740700⟩)))))) (.splitTheta 733795116 (.splitPhi 42100326 .empty (.splitPhi 42152755
    (.splitTheta 733771795 (.splitTheta 733748473 .empty (.covered .secondNegative ⟨42152755,
    42205185⟩ ⟨733756247, 733779569⟩)) (.covered .secondNegative ⟨42152755, 42205185⟩
    ⟨733779568, 733802891⟩)) (.splitTheta 733764021 (.covered .secondNegative ⟨42205184,
    42257613⟩ ⟨733740699, 733771796⟩) (.covered .secondNegative ⟨42205184, 42257613⟩ ⟨733771795,
    733802891⟩)))) (.splitPhi 42100326 .empty (.splitPhi 42152755 (.splitTheta 733818438
    (.covered .secondNegative ⟨42152755, 42205185⟩ ⟨733802890, 733826213⟩) (.splitTheta
    733841759 (.covered .secondNegative ⟨42152755, 42205185⟩ ⟨733826212, 733849534⟩) (.covered
    .secondNegative ⟨42152755, 42205185⟩ ⟨733849533, 733872856⟩))) (.splitTheta 733826212
    (.covered .secondNegative ⟨42205184, 42257613⟩ ⟨733802890, 733833987⟩) (.covered
    .secondNegative ⟨42205184, 42257613⟩ ⟨733833986, 733865082⟩)))))) (.splitPhi 42100326
    (.splitTheta 733981689 (.splitTheta 733911724 (.splitTheta 733888403 (.splitTheta 733865081
    .empty (.covered .secondNegative ⟨42100326, 42152756⟩ ⟨733872855, 733896178⟩)) (.covered
    .secondNegative ⟨42100326, 42152756⟩ ⟨733896177, 733919499⟩)) (.splitTheta 733935046
    (.covered .secondNegative ⟨42100326, 42152756⟩ ⟨733919498, 733942821⟩) (.splitTheta
    733958368 (.covered .secondNegative ⟨42100326, 42152756⟩ ⟨733942820, 733966143⟩) (.covered
    .secondNegative ⟨42100326, 42152756⟩ ⟨733966142, 733989464⟩)))) (.splitTheta 734043880
    (.splitTheta 734012785 (.covered .secondNegative ⟨42100326, 42152756⟩ ⟨733989463,
    734020560⟩) (.covered .secondNegative ⟨42100326, 42152756⟩ ⟨734020559, 734051655⟩))
    (.splitTheta 734074976 (.covered .secondNegative ⟨42100326, 42152756⟩ ⟨734051654,
    734082751⟩) (.splitTheta 734113845 (.covered .secondNegative ⟨42100326, 42152756⟩
    ⟨734082750, 734121620⟩) (.covered .secondNegative ⟨42100326, 42152756⟩ ⟨734121619,
    734160490⟩))))) (.splitPhi 42152755 (.splitTheta 733997237 (.splitTheta 733927272
    (.splitTheta 733896177 (.splitTheta 733865081 (.covered .secondNegative ⟨42152755, 42205185⟩
    ⟨733849533, 733872856⟩) (.covered .secondNegative ⟨42152755, 42205185⟩ ⟨733872855,
    733903951⟩)) (.covered .secondNegative ⟨42152755, 42205185⟩ ⟨733903950, 733935047⟩))
    (.splitTheta 733958368 (.covered .secondNegative ⟨42152755, 42205185⟩ ⟨733935046,
    733966143⟩) (.covered .secondNegative ⟨42152755, 42205185⟩ ⟨733966142, 734005012⟩)))
    (.splitTheta 734074976 (.splitTheta 734036106 (.covered .secondNegative ⟨42152755, 42205185⟩
    ⟨734005011, 734043881⟩) (.covered .secondNegative ⟨42152755, 42205185⟩ ⟨734043880,
    734082751⟩)) (.covered .secondNegative ⟨42152755, 42205185⟩ ⟨734082750, 734129394⟩)))
    (.splitTheta 733973915 (.splitTheta 733896177 (.covered .secondNegative ⟨42205184, 42257613⟩
    ⟨733865081, 733903951⟩) (.splitTheta 733935046 (.covered .secondNegative ⟨42205184,
    42257613⟩ ⟨733903950, 733942821⟩) (.covered .secondNegative ⟨42205184, 42257613⟩ ⟨733942820,
    733981690⟩))) (.splitTheta 734067202 (.splitTheta 734020559 (.covered .secondNegative
    ⟨42205184, 42257613⟩ ⟨733981689, 734028334⟩) (.covered .secondNegative ⟨42205184, 42257613⟩
    ⟨734028333, 734074977⟩)) (.covered .secondNegative ⟨42205184, 42257613⟩ ⟨734074976,
    734129394⟩)))))) (.splitPhi 42100326 (.splitTheta 734339288 (.splitTheta 734238227
    (.splitTheta 734191584 (.splitTheta 734152715 (.covered .secondNegative ⟨42100326, 42152756⟩
    ⟨734121619, 734160490⟩) (.covered .secondNegative ⟨42100326, 42152756⟩ ⟨734160489,
    734199359⟩)) (.covered .secondNegative ⟨42100326, 42152756⟩ ⟨734199358, 734246002⟩))
    (.splitTheta 734284871 (.covered .firstPositive ⟨42100326, 42152756⟩ ⟨734246001, 734292645⟩)
    (.covered .firstPositive ⟨42100326, 42152756⟩ ⟨734292644, 734347063⟩))) (.splitTheta
    734479218 (.splitTheta 734401479 (.covered .firstPositive ⟨42100326, 42152756⟩ ⟨734347062,
    734409254⟩) (.covered .firstPositive ⟨42100326, 42152756⟩ ⟨734409253, 734486992⟩))
    (.splitTheta 734564730 (.covered .firstPositive ⟨42100326, 42152756⟩ ⟨734486991, 734572505⟩)
    (.covered .firstPositive ⟨42100326, 42152756⟩ ⟨734572504, 734611375⟩)))) (.splitPhi 42152755
    (.splitTheta 734339288 (.splitTheta 734222680 (.splitTheta 734168262 (.covered
    .secondNegative ⟨42152755, 42205185⟩ ⟨734129393, 734176037⟩) (.covered .secondNegative
    ⟨42152755, 42205185⟩ ⟨734176036, 734230454⟩)) (.splitTheta 734277097 (.covered
    .secondNegative ⟨42152755, 42205185⟩ ⟨734230453, 734284872⟩) (.covered .secondNegative
    ⟨42152755, 42205185⟩ ⟨734284871, 734347063⟩))) (.splitTheta 734471444 (.splitTheta 734401479
    (.covered .secondNegative ⟨42152755, 42205185⟩ ⟨734347062, 734409254⟩) (.covered
    .secondNegative ⟨42152755, 42205185⟩ ⟨734409253, 734479219⟩)) (.splitTheta 734541409
    (.covered .secondNegative ⟨42152755, 42205185⟩ ⟨734479218, 734549184⟩) (.covered
    .secondNegative ⟨42152755, 42205185⟩ ⟨734549183, 734611375⟩)))) (.splitTheta 734370383
    (.splitTheta 734238227 (.splitTheta 734176036 (.covered .secondNegative ⟨42205184, 42257613⟩
    ⟨734129393, 734183811⟩) (.covered .secondNegative ⟨42205184, 42257613⟩ ⟨734183810,
    734246002⟩)) (.splitTheta 734300418 (.covered .secondNegative ⟨42205184, 42257613⟩
    ⟨734246001, 734308193⟩) (.covered .secondNegative ⟨42205184, 42257613⟩ ⟨734308192,
    734378158⟩))) (.splitTheta 734448122 (.covered .secondNegative ⟨42205184, 42257613⟩
    ⟨734378157, 734455897⟩) (.splitTheta 734525861 (.covered .secondNegative ⟨42205184,
    42257613⟩ ⟨734455896, 734533636⟩) (.covered .secondNegative ⟨42205184, 42257613⟩ ⟨734533635,
    734611375⟩)))))))) (.splitPhi 42467328 (.splitPhi 42257612 (.splitTheta 734106071
    (.splitTheta 733833986 (.splitTheta 733694056 (.covered .firstNegative ⟨42257612, 42310042⟩
    ⟨733616317, 733701831⟩) (.splitTheta 733771795 (.covered .firstNegative ⟨42257612, 42310042⟩
    ⟨733701830, 733779569⟩) (.covered .firstNegative ⟨42257612, 42310042⟩ ⟨733779568,
    733841760⟩))) (.splitTheta 733989463 (.splitTheta 733888403 (.covered .firstNegative
    ⟨42257612, 42310042⟩ ⟨733841759, 733896178⟩) (.splitTheta 733935046 (.covered .firstNegative
    ⟨42257612, 42310042⟩ ⟨733896177, 733942821⟩) (.covered .secondNegative ⟨42257612, 42310042⟩
    ⟨733942820, 733997238⟩))) (.splitTheta 734043880 (.covered .secondNegative ⟨42257612,
    42310042⟩ ⟨733997237, 734051655⟩) (.covered .secondNegative ⟨42257612, 42310042⟩ ⟨734051654,
    734113846⟩)))) (.splitTheta 734385931 (.splitTheta 734238227 (.splitTheta 734168262
    (.covered .secondNegative ⟨42257612, 42310042⟩ ⟨734113845, 734176037⟩) (.covered
    .secondNegative ⟨42257612, 42310042⟩ ⟨734176036, 734246002⟩)) (.splitTheta 734308192
    (.covered .secondNegative ⟨42257612, 42310042⟩ ⟨734246001, 734315967⟩) (.covered
    .secondNegative ⟨42257612, 42310042⟩ ⟨734315966, 734393706⟩))) (.splitTheta 734471444
    (.covered .secondNegative ⟨42257612, 42310042⟩ ⟨734393705, 734479219⟩) (.splitTheta
    734564730 (.covered .secondNegative ⟨42257612, 42310042⟩ ⟨734479218, 734572505⟩) (.covered
    .secondNegative ⟨42257612, 42310042⟩ ⟨734572504, 734611375⟩))))) (.splitPhi 42310041
    (.splitTheta 734028333 (.splitTheta 733833986 (.covered .firstNegative ⟨42310041, 42362471⟩
    ⟨733616317, 733841760⟩) (.covered .firstNegative ⟨42310041, 42362471⟩ ⟨733841759,
    734036107⟩)) (.splitTheta 734331514 (.splitTheta 734191584 (.covered .firstNegative
    ⟨42310041, 42362471⟩ ⟨734036106, 734199359⟩) (.covered .firstNegative ⟨42310041, 42362471⟩
    ⟨734199358, 734339289⟩)) (.splitTheta 734455896 (.covered .firstNegative ⟨42310041,
    42362471⟩ ⟨734339288, 734463671⟩) (.splitTheta 734564730 (.covered .firstNegative ⟨42310041,
    42362471⟩ ⟨734463670, 734572505⟩) (.covered .firstNegative ⟨42310041, 42362471⟩ ⟨734572504,
    734611375⟩))))) (.splitPhi 42362470 (.splitTheta 734160489 (.splitTheta 733958368
    (.splitTheta 733740699 .empty (.covered .firstNegative ⟨42362470, 42467329⟩ ⟨733756247,
    733973916⟩)) (.covered .firstNegative ⟨42362470, 42467329⟩ ⟨733973915, 734176037⟩))
    (.splitTheta 734331514 (.covered .firstNegative ⟨42362470, 42467329⟩ ⟨734176036, 734347063⟩)
    (.splitTheta 734471444 (.covered .firstNegative ⟨42362470, 42467329⟩ ⟨734347062, 734486992⟩)
    (.covered .firstNegative ⟨42362470, 42467329⟩ ⟨734486991, 734611375⟩)))) (.splitTheta
    734238227 (.splitTheta 733740699 .empty (.covered .firstNegative ⟨42467328, 42572186⟩
    ⟨733756247, 734253776⟩)) (.covered .firstNegative ⟨42467328, 42572186⟩ ⟨734253775,
    734611375⟩))))) (.splitPhi 44459622 (.splitTheta 762846107 (.splitPhi 42781900 (.splitPhi
    42572185 (.splitTheta 734144941 (.covered .firstNegative ⟨42572185, 42781901⟩ ⟨733616317,
    734176037⟩) (.covered .firstNegative ⟨42572185, 42781901⟩ ⟨734176036, 734611375⟩))
    (.splitTheta 734176036 (.covered .firstNegative ⟨42781900, 43201332⟩ ⟨733616317, 734238228⟩)
    (.covered .firstNegative ⟨42781900, 43201332⟩ ⟨734238227, 734611375⟩))) (.splitTheta
    759985319 (.splitPhi 43201331 (.covered .firstNegative ⟨43201331, 43620762⟩ ⟨733616317,
    734611375⟩) (.covered .firstNegative ⟨44459622, 45298484⟩ ⟨759487791, 760109702⟩))
    (.splitTheta 761353522 (.splitTheta 760482847 (.covered .firstNegative ⟨44459622, 45298484⟩
    ⟨760109701, 760607230⟩) (.splitTheta 760980376 (.covered .firstNegative ⟨44459622, 45298484⟩
    ⟨760607229, 761104759⟩) (.covered .firstNegative ⟨44459622, 45298484⟩ ⟨761104758,
    761477905⟩))) (.splitTheta 762099814 (.splitTheta 761726668 (.covered .firstNegative
    ⟨44459622, 45298484⟩ ⟨761477904, 761851051⟩) .empty) .empty)))) (.splitTheta 767945772
    .empty (.splitTheta 769189593 (.splitTheta 768567683 .empty (.splitTheta 768816447 .empty
    (.splitPhi 42781900 .empty (.splitPhi 43620761 .empty (.covered .secondNegative ⟨44459622,
    45298484⟩ ⟨768940829, 769313976⟩))))) (.splitPhi 42781900 .empty (.splitPhi 43620761 .empty
    (.splitTheta 769562739 (.covered .secondNegative ⟨44459622, 45298484⟩ ⟨769313975,
    769687123⟩) .empty)))))) (.splitPhi 46137344 (.splitTheta 766826334 (.splitTheta 764214310
    (.splitTheta 761477904 (.splitTheta 759985319 (.covered .firstNegative ⟨45298483, 46976205⟩
    ⟨759239026, 760234084⟩) (.splitTheta 760731611 (.covered .firstNegative ⟨45298483, 46976205⟩
    ⟨760234083, 760980377⟩) (.covered .firstNegative ⟨45298483, 46976205⟩ ⟨760980376,
    761726669⟩))) (.splitTheta 762721725 (.splitTheta 762224196 (.covered .firstNegative
    ⟨45298483, 46976205⟩ ⟨761726668, 762472962⟩) .empty) .empty)) .empty) (.splitPhi 45298483
    (.splitTheta 768692065 (.covered .firstNegative ⟨45298483, 46137345⟩ ⟨766950716, 768816448⟩)
    (.covered .firstNegative ⟨45298483, 46137345⟩ ⟨768816447, 769935887⟩)) (.covered
    .firstNegative ⟨46137344, 46976205⟩ ⟨766950716, 769935887⟩))) (.splitPhi 50331648 (.splitPhi
    46976204 (.splitTheta 762970489 (.splitTheta 760482847 (.splitTheta 758990262 (.covered
    .firstNegative ⟨46976204, 50331649⟩ ⟨757497677, 759487792⟩) (.covered .firstNegative
    ⟨46976204, 50331649⟩ ⟨759487791, 760980377⟩)) (.splitTheta 761975432 (.covered
    .firstNegative ⟨46976204, 50331649⟩ ⟨760980376, 762472962⟩) .empty)) .empty) (.splitTheta
    767448244 (.covered .firstNegative ⟨50331648, 53687092⟩ ⟨757497677, 767945773⟩) (.covered
    .firstNegative ⟨50331648, 53687092⟩ ⟨767945772, 769438358⟩))) (.splitPhi 60397977 (.splitPhi
    53687091 (.splitTheta 759487791 (.covered .firstNegative ⟨53687091, 60397978⟩ ⟨747547110,
    760482848⟩) (.covered .firstNegative ⟨53687091, 60397978⟩ ⟨760482847, 763468018⟩)) (.covered
    .firstNegative ⟨60397977, 67108865⟩ ⟨747547110, 763468018⟩)) (.splitPhi 67108864 (.covered
    .firstNegative ⟨67108864, 80530637⟩ ⟨747547110, 763468018⟩) (.splitPhi 80530636 (.covered
    .firstNegative ⟨80530636, 107374183⟩ ⟨747547110, 763468018⟩) (.splitPhi 107374182
    (.splitTheta 747547110 (.covered .firstNegative ⟨107374182, 161061274⟩ ⟨731626204,
    755507565⟩) .empty) (.covered .firstNegative ⟨161061273, 214748365⟩ ⟨731626204,
    763468018⟩)))))))))

/-- The kernel verifies the selected residual endpoint for every rectangle. -/
theorem coverChecked : cover.check = true := by
  gerver_kernel_decide

end GerverSofa.PartE.ReplayData.Bundle006

namespace GerverSofa.PartE.ReplayData.Bundle007

/-- Verified rectangles indexed by the lower endpoints of the subdivision cells. -/
def cover : RectangleCover :=
  .splitPhi 42047897 (.splitTheta 730040931 (.splitPhi 41890611 (.splitTheta 729237438
    (.splitPhi 41733324 (.splitPhi 41523609 (.splitPhi 41104179 (.splitPhi 40684748 .empty
    (.splitTheta 728858010 (.covered .firstPositive ⟨41104179, 41313895⟩ ⟨728500902, 729036565⟩)
    .empty)) (.splitPhi 41313894 (.splitTheta 728858010 (.covered .firstPositive ⟨41313894,
    41523610⟩ ⟨728500902, 729036565⟩) .empty) (.splitTheta 728947287 (.covered .firstPositive
    ⟨41523609, 41628468⟩ ⟨728500902, 729036565⟩) .empty))) (.splitTheta 728858010 (.splitTheta
    728634817 (.splitPhi 41628467 .empty (.covered .firstPositive ⟨41733324, 41785754⟩
    ⟨728500902, 728679457⟩)) (.splitPhi 41628467 (.covered .firstPositive ⟨41628467, 41733325⟩
    ⟨728679456, 728947288⟩) (.covered .firstPositive ⟨41733324, 41785754⟩ ⟨728679456,
    728902650⟩))) (.splitPhi 41628467 .empty (.splitTheta 729125841 (.covered .firstPositive
    ⟨41733324, 41785754⟩ ⟨728902649, 729170481⟩) .empty)))) (.splitTheta 728813372 .empty
    (.splitTheta 728991926 .empty (.splitTheta 729125841 (.splitPhi 41785753 (.covered
    .firstPositive ⟨41785753, 41838183⟩ ⟨729036564, 729170481⟩) .empty) .empty)))) (.splitTheta
    729527588 (.splitTheta 729349034 .empty (.splitTheta 729415992 .empty (.splitPhi 41785753
    .empty (.splitPhi 41838182 .empty (.splitTheta 729438311 .empty (.covered .secondPositive
    ⟨41890611, 41916826⟩ ⟨729460630, 729549908⟩)))))) (.splitTheta 729750781 (.splitPhi 41733324
    .empty (.splitTheta 729616865 (.splitPhi 41838182 .empty (.covered .secondPositive
    ⟨41890611, 41916826⟩ ⟨729549907, 729639185⟩)) (.splitTheta 729683823 (.splitPhi 41838182
    .empty (.covered .firstPositive ⟨41890611, 41916826⟩ ⟨729639184, 729706143⟩)) (.splitPhi
    41838182 .empty (.covered .firstPositive ⟨41890611, 41916826⟩ ⟨729706142, 729773101⟩)))))
    (.splitPhi 41838182 (.splitPhi 41733324 .empty (.splitTheta 729884696 .empty (.covered
    .firstPositive ⟨41838182, 41890612⟩ ⟨729929335, 730063252⟩))) (.splitTheta 729929335
    (.splitTheta 729840058 (.covered .firstPositive ⟨41890611, 41916826⟩ ⟨729773100, 729862378⟩)
    (.covered .firstPositive ⟨41890611, 41916826⟩ ⟨729862377, 729951655⟩)) (.covered
    .firstPositive ⟨41890611, 41916826⟩ ⟨729951654, 730063252⟩)))))) (.splitPhi 41969254
    (.splitTheta 729393673 (.splitTheta 729192799 .empty (.splitTheta 729282076 .empty
    (.splitPhi 41916825 .empty (.splitPhi 41943040 (.splitTheta 729304395 .empty (.covered
    .secondPositive ⟨41943040, 41969255⟩ ⟨729326715, 729415993⟩)) (.splitTheta 729304395 .empty
    (.covered .secondPositive ⟨41969254, 41995469⟩ ⟨729326715, 729415993⟩)))))) (.splitPhi
    41916825 (.splitTheta 729728462 (.splitTheta 729527588 (.splitTheta 729438311 .empty
    (.covered .secondPositive ⟨41916825, 41943041⟩ ⟨729460630, 729549908⟩)) (.splitTheta
    729594546 (.covered .secondPositive ⟨41916825, 41943041⟩ ⟨729549907, 729616866⟩)
    (.splitTheta 729661504 (.covered .secondPositive ⟨41916825, 41943041⟩ ⟨729616865,
    729683824⟩) (.covered .secondPositive ⟨41916825, 41943041⟩ ⟨729683823, 729750782⟩))))
    (.splitTheta 729884696 (.splitTheta 729795419 (.covered .secondPositive ⟨41916825, 41943041⟩
    ⟨729750781, 729817740⟩) (.splitTheta 729862377 (.covered .secondPositive ⟨41916825,
    41943041⟩ ⟨729817739, 729884697⟩) .empty)) .empty)) (.splitPhi 41943040 (.splitTheta
    729616865 (.splitTheta 729482950 (.covered .secondPositive ⟨41943040, 41969255⟩ ⟨729415992,
    729505270⟩) (.splitTheta 729549907 (.covered .secondPositive ⟨41943040, 41969255⟩
    ⟨729505269, 729572228⟩) (.covered .secondPositive ⟨41943040, 41969255⟩ ⟨729572227,
    729639185⟩))) (.splitTheta 729750781 (.splitTheta 729683823 (.covered .secondPositive
    ⟨41943040, 41969255⟩ ⟨729639184, 729706143⟩) (.covered .secondPositive ⟨41943040, 41969255⟩
    ⟨729706142, 729773101⟩)) .empty)) (.splitTheta 729661504 (.splitTheta 729527588 (.splitTheta
    729460630 (.covered .secondPositive ⟨41969254, 41995469⟩ ⟨729415992, 729482951⟩) (.covered
    .secondPositive ⟨41969254, 41995469⟩ ⟨729482950, 729549908⟩)) (.splitTheta 729594546
    (.covered .secondPositive ⟨41969254, 41995469⟩ ⟨729549907, 729616866⟩) (.covered
    .secondPositive ⟨41969254, 41995469⟩ ⟨729616865, 729683824⟩))) (.splitTheta 729773100
    (.splitTheta 729728462 (.covered .secondPositive ⟨41969254, 41995469⟩ ⟨729683823,
    729750782⟩) .empty) .empty))))) (.splitPhi 41995468 (.splitTheta 729371353 (.splitTheta
    728991926 (.splitTheta 728724094 (.splitTheta 728590179 (.covered .firstNegative ⟨41995468,
    42047898⟩ ⟨728500902, 728634818⟩) .empty) .empty) (.splitTheta 729215118 .empty (.splitTheta
    729282076 .empty (.covered .secondPositive ⟨41995468, 42021684⟩ ⟨729304395, 729393674⟩))))
    (.splitTheta 729639184 (.splitTheta 729505269 (.splitTheta 729438311 (.covered
    .secondPositive ⟨41995468, 42021684⟩ ⟨729393673, 729460631⟩) (.covered .secondPositive
    ⟨41995468, 42021684⟩ ⟨729460630, 729527589⟩)) (.splitTheta 729572227 (.covered
    .secondPositive ⟨41995468, 42021684⟩ ⟨729527588, 729594547⟩) (.covered .secondPositive
    ⟨41995468, 42021684⟩ ⟨729594546, 729661505⟩))) .empty)) (.splitPhi 42021683 (.splitTheta
    729527588 (.splitTheta 729282076 .empty (.splitTheta 729415992 (.covered .firstNegative
    ⟨42021683, 42047898⟩ ⟨729304395, 729438312⟩) (.covered .firstNegative ⟨42021683, 42047898⟩
    ⟨729438311, 729549908⟩))) (.splitTheta 729706142 (.splitTheta 729616865 (.covered
    .firstNegative ⟨42021683, 42047898⟩ ⟨729549907, 729639185⟩) (.covered .firstNegative
    ⟨42021683, 42047898⟩ ⟨729639184, 729728463⟩)) (.splitTheta 729773100 (.covered
    .firstNegative ⟨42021683, 42047898⟩ ⟨729728462, 729795420⟩) (.splitTheta 729840058 (.covered
    .firstNegative ⟨42021683, 42047898⟩ ⟨729795419, 729862378⟩) .empty)))) (.splitTheta
    729304395 .empty (.splitTheta 729572227 (.splitTheta 729438311 (.covered .firstNegative
    ⟨42047897, 42100327⟩ ⟨729349034, 729482951⟩) .empty) .empty)))))) (.splitPhi 41733324
    (.splitPhi 36909875 (.splitPhi 26843545 (.splitPhi 13421772 (.splitPhi 0 .empty (.covered
    .firstPositive ⟨13421772, 26843546⟩ ⟨771428471, 787349379⟩)) (.covered .firstPositive
    ⟨26843545, 33554433⟩ ⟨771428471, 787349379⟩)) (.splitPhi 33554432 (.splitTheta 784364208
    (.covered .firstPositive ⟨33554432, 36909876⟩ ⟨771428471, 784861737⟩) (.covered
    .firstPositive ⟨33554432, 36909876⟩ ⟨784861736, 787349379⟩)) (.splitTheta 778393868
    (.splitTheta 774413641 (.covered .firstPositive ⟨36909875, 40265319⟩ ⟨771428471, 774911170⟩)
    (.covered .firstPositive ⟨36909875, 40265319⟩ ⟨774911169, 778891397⟩)) (.splitTheta
    782871623 (.covered .firstPositive ⟨36909875, 40265319⟩ ⟨778891396, 783369152⟩) (.covered
    .firstPositive ⟨36909875, 40265319⟩ ⟨783369151, 787349379⟩))))) (.splitTheta 772423527
    (.splitPhi 41313894 (.splitTheta 731000660 .empty (.covered .firstPositive ⟨40265318,
    41943041⟩ ⟨770433414, 772672293⟩)) (.splitTheta 730554274 .empty (.splitTheta 730822106
    (.splitPhi 41523609 .empty (.covered .firstPositive ⟨41733324, 41838183⟩ ⟨730643552,
    730911384⟩)) (.splitTheta 731089937 (.splitPhi 41523609 .empty (.covered .firstPositive
    ⟨41733324, 41838183⟩ ⟨730911383, 731179215⟩)) .empty)))) (.splitTheta 777647575 (.splitTheta
    774911169 (.covered .firstPositive ⟨40265318, 41943041⟩ ⟨772672292, 775159934⟩) (.covered
    .firstPositive ⟨40265318, 41943041⟩ ⟨775159933, 777896340⟩)) (.splitTheta 780881509
    (.covered .firstPositive ⟨40265318, 41943041⟩ ⟨777896339, 781130274⟩) (.covered
    .firstPositive ⟨40265318, 41943041⟩ ⟨781130273, 784861737⟩))))) (.splitTheta 772050381
    (.splitTheta 730688190 (.splitTheta 730286443 (.splitTheta 730174847 (.splitPhi 41890611
    (.splitPhi 41838182 (.covered .firstPositive ⟨41838182, 41890612⟩ ⟨730063251, 730197167⟩)
    (.covered .firstPositive ⟨41890611, 41916826⟩ ⟨730063251, 730197167⟩)) (.splitTheta
    730085570 .empty (.splitTheta 730152528 (.covered .firstPositive ⟨41916825, 41943041⟩
    ⟨730107889, 730174848⟩) .empty))) (.splitPhi 41890611 (.splitPhi 41838182 (.covered
    .firstPositive ⟨41838182, 41890612⟩ ⟨730197166, 730331083⟩) .empty) .empty)) (.splitTheta
    730464997 (.splitPhi 41838182 (.covered .firstPositive ⟨41838182, 41890612⟩ ⟨730331082,
    730509637⟩) .empty) (.splitPhi 41838182 (.covered .firstPositive ⟨41838182, 41890612⟩
    ⟨730509636, 730732830⟩) .empty))) (.splitTheta 731134575 (.splitPhi 41838182 (.splitTheta
    730911383 (.covered .firstPositive ⟨41838182, 41890612⟩ ⟨730732829, 730956022⟩) (.splitTheta
    731089937 (.covered .firstPositive ⟨41838182, 41890612⟩ ⟨730956021, 731134576⟩) .empty))
    (.splitTheta 730866744 .empty (.splitTheta 731000660 (.covered .firstPositive ⟨41890611,
    41943041⟩ ⟨730911383, 731045299⟩) .empty))) (.splitPhi 41890611 .empty (.covered
    .firstPositive ⟨41943040, 42781901⟩ ⟨770433414, 772174764⟩)))) (.splitTheta 778891396
    (.splitTheta 776279372 (.splitTheta 774040495 (.covered .firstPositive ⟨41943040, 42781901⟩
    ⟨772174763, 774164878⟩) (.covered .firstPositive ⟨41943040, 42781901⟩ ⟨774164877,
    776403755⟩)) (.covered .firstPositive ⟨41943040, 42781901⟩ ⟨776403754, 779015779⟩))
    (.splitTheta 781876566 (.covered .firstPositive ⟨41943040, 42781901⟩ ⟨779015778, 782000949⟩)
    (.covered .firstPositive ⟨41943040, 42781901⟩ ⟨782000948, 784612973⟩)))))) (.splitPhi
    44459622 (.splitPhi 43201331 (.splitTheta 773045438 (.splitPhi 42257612 (.splitTheta
    729304395 .empty (.splitPhi 42100326 (.splitTheta 729572227 (.covered .firstNegative
    ⟨42100326, 42152756⟩ ⟨729349034, 729616866⟩) (.splitTheta 729795419 (.covered .firstNegative
    ⟨42100326, 42152756⟩ ⟨729616865, 729840059⟩) .empty)) (.splitPhi 42152755 (.splitTheta
    729572227 (.covered .firstNegative ⟨42152755, 42257613⟩ ⟨729393673, 729661505⟩) .empty)
    (.covered .firstNegative ⟨42257612, 42362471⟩ ⟨729393673, 729929336⟩)))) (.splitTheta
    729572227 .empty (.splitTheta 771552853 .empty (.splitTheta 772299145 .empty (.splitTheta
    772672292 .empty (.covered .secondNegative ⟨42781900, 43620762⟩ ⟨772796674, 773169821⟩))))))
    (.splitTheta 778642632 (.splitTheta 775906226 (.splitTheta 774538023 (.splitTheta 773791730
    (.splitTheta 773418584 (.covered .secondNegative ⟨42781900, 43620762⟩ ⟨773169820,
    773542967⟩) (.covered .secondNegative ⟨42781900, 43620762⟩ ⟨773542966, 773916113⟩))
    (.splitTheta 774164877 (.covered .secondNegative ⟨42781900, 43620762⟩ ⟨773916112,
    774289260⟩) (.covered .secondNegative ⟨42781900, 43620762⟩ ⟨774289259, 774662406⟩)))
    (.splitTheta 775408697 (.splitTheta 774911169 (.covered .secondNegative ⟨42781900, 43620762⟩
    ⟨774662405, 775035552⟩) (.covered .secondNegative ⟨42781900, 43620762⟩ ⟨775035551,
    775533081⟩)) (.covered .secondNegative ⟨42781900, 43620762⟩ ⟨775533080, 776030609⟩)))
    (.splitTheta 777398811 (.splitTheta 776403754 (.covered .secondNegative ⟨42781900, 43620762⟩
    ⟨776030608, 776528137⟩) (.splitTheta 776901283 (.covered .secondNegative ⟨42781900,
    43620762⟩ ⟨776528136, 777025666⟩) (.covered .secondNegative ⟨42781900, 43620762⟩ ⟨777025665,
    777523194⟩))) (.splitTheta 778020721 (.covered .secondNegative ⟨42781900, 43620762⟩
    ⟨777523193, 778145104⟩) (.covered .secondNegative ⟨42781900, 43620762⟩ ⟨778145103,
    778767015⟩)))) (.splitTheta 781503420 (.splitTheta 780010835 (.splitTheta 779264542
    (.covered .secondNegative ⟨42781900, 43620762⟩ ⟨778767014, 779388925⟩) (.covered
    .secondNegative ⟨42781900, 43620762⟩ ⟨779388924, 780135218⟩)) (.splitTheta 780757127
    (.covered .secondNegative ⟨42781900, 43620762⟩ ⟨780135217, 780881510⟩) (.covered
    .firstPositive ⟨42781900, 43620762⟩ ⟨780881509, 781627803⟩))) (.splitTheta 783244769
    (.splitTheta 782374094 (.covered .secondNegative ⟨42781900, 43620762⟩ ⟨781627802,
    782498477⟩) (.covered .firstPositive ⟨42781900, 43620762⟩ ⟨782498476, 783369152⟩))
    (.splitTheta 784239826 (.covered .firstPositive ⟨42781900, 43620762⟩ ⟨783369151, 784364209⟩)
    .empty))))) (.splitPhi 43620761 (.splitTheta 776901283 (.splitTheta 773542966 (.splitTheta
    771552853 (.splitTheta 770682178 .empty (.splitTheta 771179707 (.splitTheta 770806560 .empty
    (.covered .secondNegative ⟨43620761, 44459623⟩ ⟨770930942, 771304090⟩)) (.covered
    .secondNegative ⟨43620761, 44459623⟩ ⟨771304089, 771677236⟩))) (.splitTheta 772672292
    (.splitTheta 771925999 (.covered .secondNegative ⟨43620761, 44459623⟩ ⟨771677235,
    772050382⟩) (.splitTheta 772299145 (.covered .secondNegative ⟨43620761, 44459623⟩
    ⟨772050381, 772423528⟩) (.covered .secondNegative ⟨43620761, 44459623⟩ ⟨772423527,
    772796675⟩))) (.splitTheta 773045438 (.covered .secondNegative ⟨43620761, 44459623⟩
    ⟨772796674, 773169821⟩) (.covered .secondNegative ⟨43620761, 44459623⟩ ⟨773169820,
    773667349⟩)))) (.splitTheta 775035551 (.splitTheta 774040495 (.covered .secondNegative
    ⟨43620761, 44459623⟩ ⟨773667348, 774164878⟩) (.splitTheta 774538023 (.covered
    .secondNegative ⟨43620761, 44459623⟩ ⟨774164877, 774662406⟩) (.covered .secondNegative
    ⟨43620761, 44459623⟩ ⟨774662405, 775159934⟩))) (.splitTheta 775657462 (.covered
    .secondNegative ⟨43620761, 44459623⟩ ⟨775159933, 775781845⟩) (.splitTheta 776279372
    (.covered .secondNegative ⟨43620761, 44459623⟩ ⟨775781844, 776403755⟩) (.covered
    .secondNegative ⟨43620761, 44459623⟩ ⟨776403754, 777025666⟩))))) (.splitTheta 780632745
    (.splitTheta 779015778 (.splitTheta 778269485 (.splitTheta 777523193 (.covered
    .secondNegative ⟨43620761, 44459623⟩ ⟨777025665, 777647576⟩) (.covered .secondNegative
    ⟨43620761, 44459623⟩ ⟨777647575, 778393869⟩)) (.covered .secondNegative ⟨43620761, 44459623⟩
    ⟨778393868, 779140161⟩)) (.splitTheta 779762070 (.covered .secondNegative ⟨43620761,
    44459623⟩ ⟨779140160, 779886454⟩) (.covered .secondNegative ⟨43620761, 44459623⟩ ⟨779886453,
    780757128⟩))) (.splitTheta 782374094 (.splitTheta 781503420 (.covered .secondNegative
    ⟨43620761, 44459623⟩ ⟨780757127, 781627803⟩) (.covered .secondNegative ⟨43620761, 44459623⟩
    ⟨781627802, 782498477⟩)) (.splitTheta 783369151 (.covered .secondNegative ⟨43620761,
    44459623⟩ ⟨782498476, 783493534⟩) (.covered .secondNegative ⟨43620761, 44459623⟩ ⟨783493533,
    784364209⟩))))) (.splitTheta 776776900 (.splitTheta 773418584 (.splitTheta 771428471
    (.splitTheta 770557796 (.splitTheta 770184650 (.covered .secondNegative ⟨44459622, 45298484⟩
    ⟨769935886, 770309033⟩) (.covered .secondNegative ⟨44459622, 45298484⟩ ⟨770309032,
    770682179⟩)) (.splitTheta 770930942 (.covered .secondNegative ⟨44459622, 45298484⟩
    ⟨770682178, 771055326⟩) (.covered .secondNegative ⟨44459622, 45298484⟩ ⟨771055325,
    771552854⟩))) (.splitTheta 772423527 (.splitTheta 771925999 (.covered .secondNegative
    ⟨44459622, 45298484⟩ ⟨771552853, 772050382⟩) (.covered .secondNegative ⟨44459622, 45298484⟩
    ⟨772050381, 772547911⟩)) (.splitTheta 772921056 (.covered .secondNegative ⟨44459622,
    45298484⟩ ⟨772547910, 773045439⟩) (.covered .secondNegative ⟨44459622, 45298484⟩ ⟨773045438,
    773542967⟩)))) (.splitTheta 775284315 (.splitTheta 774040495 (.covered .secondNegative
    ⟨44459622, 45298484⟩ ⟨773542966, 774164878⟩) (.splitTheta 774662405 (.covered
    .secondNegative ⟨44459622, 45298484⟩ ⟨774164877, 774786788⟩) (.covered .secondNegative
    ⟨44459622, 45298484⟩ ⟨774786787, 775408698⟩))) (.splitTheta 776030608 (.covered
    .secondNegative ⟨44459622, 45298484⟩ ⟨775408697, 776154991⟩) (.covered .secondNegative
    ⟨44459622, 45298484⟩ ⟨776154990, 776901284⟩)))) (.splitTheta 780135217 (.splitTheta
    778393868 (.splitTheta 777523193 (.covered .secondNegative ⟨44459622, 45298484⟩ ⟨776901283,
    777647576⟩) (.covered .secondNegative ⟨44459622, 45298484⟩ ⟨777647575, 778518251⟩))
    (.splitTheta 779264542 (.covered .secondNegative ⟨44459622, 45298484⟩ ⟨778518250,
    779388925⟩) (.covered .secondNegative ⟨44459622, 45298484⟩ ⟨779388924, 780259600⟩)))
    (.splitTheta 782125330 (.splitTheta 781130273 (.covered .secondNegative ⟨44459622, 45298484⟩
    ⟨780259599, 781254657⟩) (.covered .secondNegative ⟨44459622, 45298484⟩ ⟨781254656,
    782249713⟩)) (.splitTheta 783244769 (.covered .secondNegative ⟨44459622, 45298484⟩
    ⟨782249712, 783369152⟩) (.covered .secondNegative ⟨44459622, 45298484⟩ ⟨783369151,
    784364209⟩))))))) (.splitPhi 46137344 (.splitPhi 45298483 (.splitTheta 777274429
    (.splitTheta 773667348 (.splitTheta 771304089 (.covered .firstNegative ⟨45298483, 46137345⟩
    ⟨769935886, 771428472⟩) (.splitTheta 772547910 (.covered .firstNegative ⟨45298483, 46137345⟩
    ⟨771428471, 772672293⟩) (.covered .firstNegative ⟨45298483, 46137345⟩ ⟨772672292,
    773791731⟩))) (.splitTheta 775533080 (.splitTheta 774662405 (.covered .firstNegative
    ⟨45298483, 46137345⟩ ⟨773791730, 774786788⟩) (.covered .firstNegative ⟨45298483, 46137345⟩
    ⟨774786787, 775657463⟩)) (.splitTheta 776403754 (.covered .secondNegative ⟨45298483,
    46137345⟩ ⟨775657462, 776528137⟩) (.covered .secondNegative ⟨45298483, 46137345⟩ ⟨776528136,
    777398812⟩)))) (.splitTheta 781254656 (.splitTheta 779140160 (.splitTheta 778145103
    (.covered .secondNegative ⟨45298483, 46137345⟩ ⟨777398811, 778269486⟩) (.covered
    .secondNegative ⟨45298483, 46137345⟩ ⟨778269485, 779264543⟩)) (.splitTheta 780135217
    (.covered .secondNegative ⟨45298483, 46137345⟩ ⟨779264542, 780259600⟩) (.covered
    .secondNegative ⟨45298483, 46137345⟩ ⟨780259599, 781379039⟩))) (.splitTheta 782374094
    (.covered .secondNegative ⟨45298483, 46137345⟩ ⟨781379038, 782498477⟩) (.splitTheta
    783493533 (.covered .secondNegative ⟨45298483, 46137345⟩ ⟨782498476, 783617916⟩) (.covered
    .secondNegative ⟨45298483, 46137345⟩ ⟨783617915, 784364209⟩))))) (.splitTheta 776652518
    (.splitTheta 773418584 (.covered .firstNegative ⟨46137344, 46976205⟩ ⟨769935886, 773542967⟩)
    (.covered .firstNegative ⟨46137344, 46976205⟩ ⟨773542966, 776776901⟩)) (.splitTheta
    779513306 (.covered .firstNegative ⟨46137344, 46976205⟩ ⟨776776900, 779637689⟩) (.splitTheta
    782000948 (.covered .firstNegative ⟨46137344, 46976205⟩ ⟨779637688, 782125331⟩) (.splitTheta
    784115443 (.covered .firstNegative ⟨46137344, 46976205⟩ ⟨782125330, 784239827⟩) .empty)))))
    (.splitPhi 48653926 (.splitPhi 46976204 (.splitTheta 775657462 (.splitTheta 771925999 .empty
    (.covered .firstNegative ⟨46976204, 48653927⟩ ⟨772174763, 775906227⟩)) (.splitTheta
    778891396 (.covered .firstNegative ⟨46976204, 48653927⟩ ⟨775906226, 779140161⟩) (.splitTheta
    781627802 (.covered .firstNegative ⟨46976204, 48653927⟩ ⟨779140160, 781876567⟩) (.covered
    .firstNegative ⟨46976204, 48653927⟩ ⟨781876566, 783369152⟩)))) (.splitTheta 779886453
    (.splitTheta 771925999 .empty (.covered .firstNegative ⟨48653926, 50331649⟩ ⟨772174763,
    780135218⟩)) (.covered .firstNegative ⟨48653926, 50331649⟩ ⟨780135217, 783369152⟩)))
    (.splitPhi 50331648 (.splitTheta 777896339 (.covered .firstNegative ⟨50331648, 53687092⟩
    ⟨769438357, 778393869⟩) (.covered .firstNegative ⟨50331648, 53687092⟩ ⟨778393868,
    783369152⟩)) (.splitPhi 53687091 (.splitTheta 773418584 (.covered .firstNegative ⟨53687091,
    60397978⟩ ⟨763468017, 774413642⟩) (.covered .firstNegative ⟨53687091, 60397978⟩ ⟨774413641,
    779388925⟩)) (.splitPhi 60397977 (.covered .firstNegative ⟨60397977, 67108865⟩ ⟨763468017,
    779388925⟩) (.splitPhi 67108864 (.covered .firstNegative ⟨67108864, 80530637⟩ ⟨763468017,
    779388925⟩) (.covered .firstNegative ⟨80530636, 107374183⟩ ⟨763468017, 779388925⟩))))))))

/-- The kernel verifies the selected residual endpoint for every rectangle. -/
theorem coverChecked : cover.check = true := by
  gerver_kernel_decide

end GerverSofa.PartE.ReplayData.Bundle007

namespace GerverSofa.PartE.ReplayData.Bundle008

/-- Verified rectangles indexed by the lower endpoints of the subdivision cells. -/
def cover : RectangleCover :=
  .splitPhi 41733324 (.splitPhi 39845888 (.splitTheta 699575131 (.splitTheta 683505258
    (.splitPhi 37748736 (.splitTheta 674220442 .empty (.splitPhi 36909875 (.splitTheta 677077309
    (.splitPhi 36071014 .empty (.covered .secondPositive ⟨36909875, 37748737⟩ ⟨674934659,
    677791526⟩)) (.splitTheta 679219958 (.covered .secondPositive ⟨36909875, 37748737⟩
    ⟨677791525, 679934176⟩) (.splitTheta 681362608 (.covered .secondPositive ⟨36909875,
    37748737⟩ ⟨679934175, 682076826⟩) (.covered .firstPositive ⟨36909875, 37748737⟩ ⟨682076825,
    684219475⟩)))) (.splitTheta 679219958 (.splitTheta 677077309 (.covered .secondPositive
    ⟨37748736, 38587597⟩ ⟨674934659, 677791526⟩) (.covered .secondPositive ⟨37748736, 38587597⟩
    ⟨677791525, 679934176⟩)) (.splitTheta 681362608 (.covered .secondPositive ⟨37748736,
    38587597⟩ ⟨679934175, 682076826⟩) (.covered .secondPositive ⟨37748736, 38587597⟩ ⟨682076825,
    684219475⟩))))) (.splitPhi 38587596 (.splitTheta 674220442 (.splitTheta 668506710 .empty
    (.splitTheta 671363576 .empty (.covered .secondPositive ⟨38587596, 39426458⟩ ⟨672077793,
    674934660⟩))) (.splitTheta 678505742 (.splitTheta 676363092 (.covered .secondPositive
    ⟨38587596, 39426458⟩ ⟨674934659, 677077310⟩) (.covered .secondPositive ⟨38587596, 39426458⟩
    ⟨677077309, 679219959⟩)) (.splitTheta 680648392 (.covered .secondPositive ⟨38587596,
    39426458⟩ ⟨679219958, 681362609⟩) (.splitTheta 682791041 (.covered .secondPositive
    ⟨38587596, 39426458⟩ ⟨681362608, 683505259⟩) .empty)))) (.splitTheta 674220442 (.splitTheta
    668506710 .empty (.splitTheta 671363576 .empty (.covered .secondPositive ⟨39426457,
    40265319⟩ ⟨672077793, 674934660⟩))) (.splitTheta 678505742 (.splitTheta 676363092 (.covered
    .secondPositive ⟨39426457, 40265319⟩ ⟨674934659, 677077310⟩) (.covered .secondPositive
    ⟨39426457, 40265319⟩ ⟨677077309, 679219959⟩)) (.splitTheta 680648392 (.covered
    .secondPositive ⟨39426457, 40265319⟩ ⟨679219958, 681362609⟩) .empty))))) (.splitTheta
    692075857 (.splitPhi 37748736 (.splitPhi 36909875 (.splitTheta 688504774 (.splitTheta
    685647908 (.covered .firstPositive ⟨36909875, 37748737⟩ ⟨684219474, 686362125⟩) (.covered
    .firstPositive ⟨36909875, 37748737⟩ ⟨686362124, 689218991⟩)) (.covered .firstPositive
    ⟨36909875, 37748737⟩ ⟨689218990, 692790074⟩)) .empty) .empty) (.splitPhi 38587596 (.splitPhi
    37748736 (.splitPhi 36909875 (.splitTheta 695646940 (.covered .firstPositive ⟨36909875,
    37748737⟩ ⟨692790073, 696361157⟩) (.splitTheta 697789589 (.covered .firstPositive ⟨36909875,
    37748737⟩ ⟨696361156, 698503807⟩) .empty)) (.splitTheta 694932723 .empty (.splitTheta
    697075373 (.covered .firstPositive ⟨37748736, 38587597⟩ ⟨695646940, 697789590⟩) .empty)))
    .empty) .empty))) (.splitPhi 39007027 (.splitTheta 727072469 (.splitTheta 707788621 .empty
    (.splitTheta 716359220 (.splitTheta 711359704 (.splitTheta 709217054 .empty (.covered
    .firstPositive ⟨38587596, 39426458⟩ ⟨709931271, 712073922⟩)) (.splitTheta 713502354
    (.covered .firstPositive ⟨38587596, 39426458⟩ ⟨712073921, 714216571⟩) (.covered
    .firstPositive ⟨38587596, 39426458⟩ ⟨714216570, 717073438⟩))) (.splitTheta 722787169
    (.splitTheta 719216086 (.covered .firstPositive ⟨38587596, 39426458⟩ ⟨717073437, 719930304⟩)
    (.covered .firstPositive ⟨38587596, 39426458⟩ ⟨719930303, 723501387⟩)) (.covered
    .firstPositive ⟨38587596, 39426458⟩ ⟨723501386, 727786686⟩)))) (.splitPhi 33554432
    (.splitPhi 26843545 (.splitPhi 13421772 (.splitPhi 0 .empty (.covered .firstPositive
    ⟨13421772, 26843546⟩ ⟨787349378, 795309832⟩)) (.covered .firstPositive ⟨26843545, 33554433⟩
    ⟨787349378, 795309832⟩)) (.covered .firstPositive ⟨33554432, 36909876⟩ ⟨787349378,
    795309832⟩)) (.splitPhi 36909875 (.splitTheta 792324661 (.covered .firstPositive ⟨36909875,
    40265319⟩ ⟨787349378, 792822190⟩) (.covered .firstPositive ⟨36909875, 40265319⟩ ⟨792822189,
    795309832⟩)) .empty))) (.splitTheta 709217054 (.splitPhi 39426457 (.splitTheta 704217538
    (.splitTheta 702074889 (.splitTheta 700646456 .empty (.covered .secondPositive ⟨39426457,
    39845889⟩ ⟨701003564, 702431998⟩)) (.splitTheta 703146214 (.covered .secondPositive
    ⟨39426457, 39845889⟩ ⟨702431997, 703503323⟩) (.covered .secondPositive ⟨39426457, 39845889⟩
    ⟨703503322, 704574648⟩))) (.splitTheta 706360188 (.splitTheta 705288863 (.covered
    .secondPositive ⟨39426457, 39845889⟩ ⟨704574647, 705645973⟩) (.covered .firstPositive
    ⟨39426457, 39845889⟩ ⟨705645972, 706717297⟩)) (.splitTheta 707788621 (.covered
    .firstPositive ⟨39426457, 39845889⟩ ⟨706717296, 708145731⟩) (.covered .firstPositive
    ⟨39426457, 39845889⟩ ⟨708145730, 709574164⟩)))) (.splitTheta 704217538 (.splitTheta
    702074889 (.splitTheta 700646456 .empty (.covered .secondPositive ⟨39845888, 40265319⟩
    ⟨701003564, 702431998⟩)) (.splitTheta 703146214 (.covered .secondPositive ⟨39845888,
    40265319⟩ ⟨702431997, 703503323⟩) (.covered .secondPositive ⟨39845888, 40265319⟩ ⟨703503322,
    704574648⟩))) (.splitTheta 706717296 (.splitTheta 705288863 (.covered .secondPositive
    ⟨39845888, 40265319⟩ ⟨704574647, 705645973⟩) (.splitTheta 706360188 (.covered
    .secondPositive ⟨39845888, 40265319⟩ ⟨705645972, 706717297⟩) .empty)) .empty))) (.splitTheta
    714216570 (.splitPhi 39426457 (.splitTheta 711002596 (.covered .firstPositive ⟨39426457,
    39845889⟩ ⟨709574163, 711359705⟩) (.splitTheta 713145246 (.covered .firstPositive ⟨39426457,
    39845889⟩ ⟨711359704, 713502355⟩) .empty)) (.splitTheta 711716812 .empty (.splitTheta
    713145246 (.splitTheta 712073921 .empty (.covered .firstPositive ⟨39845888, 40265319⟩
    ⟨712431029, 713502355⟩)) .empty))) (.splitTheta 720644520 .empty (.splitTheta 725644036
    (.splitTheta 722787169 .empty (.splitTheta 723501386 .empty (.covered .firstPositive
    ⟨39426457, 40265319⟩ ⟨724215602, 726358253⟩))) .empty)))))) (.splitPhi 40684748 (.splitTheta
    705645972 (.splitTheta 696718264 (.splitTheta 684933691 (.splitTheta 677077309 (.splitTheta
    672077793 .empty (.splitTheta 674934659 (.splitTheta 672792009 .empty (.covered
    .firstNegative ⟨40265318, 41104180⟩ ⟨673506226, 675648877⟩)) (.covered .secondPositive
    ⟨40265318, 41104180⟩ ⟨675648876, 677791526⟩))) (.splitTheta 680648392 (.splitTheta 679219958
    (.covered .secondPositive ⟨40265318, 41104180⟩ ⟨677791525, 679934176⟩) .empty) .empty))
    .empty) (.splitPhi 40265318 (.splitTheta 701360672 (.splitTheta 698860914 .empty
    (.splitTheta 700289347 (.covered .secondPositive ⟨40265318, 40684749⟩ ⟨699218022,
    700646457⟩) (.covered .secondPositive ⟨40265318, 40684749⟩ ⟨700646456, 701717781⟩)))
    (.splitTheta 703503322 (.splitTheta 702431997 (.covered .secondPositive ⟨40265318, 40684749⟩
    ⟨701717780, 702789106⟩) (.covered .secondPositive ⟨40265318, 40684749⟩ ⟨702789105,
    703860431⟩)) (.splitTheta 704574647 (.covered .secondPositive ⟨40265318, 40684749⟩
    ⟨703860430, 704931756⟩) (.covered .secondPositive ⟨40265318, 40684749⟩ ⟨704931755,
    706003081⟩)))) (.splitTheta 701360672 (.splitTheta 698860914 .empty (.splitTheta 700289347
    (.covered .secondPositive ⟨40684748, 41104180⟩ ⟨699218022, 700646457⟩) (.covered
    .secondPositive ⟨40684748, 41104180⟩ ⟨700646456, 701717781⟩))) (.splitTheta 703503322
    (.splitTheta 702431997 (.covered .secondPositive ⟨40684748, 41104180⟩ ⟨701717780,
    702789106⟩) (.covered .secondPositive ⟨40684748, 41104180⟩ ⟨702789105, 703860431⟩))
    (.splitTheta 704574647 (.covered .secondPositive ⟨40684748, 41104180⟩ ⟨703860430,
    704931756⟩) .empty))))) (.splitTheta 714038016 .empty (.splitTheta 715466449 .empty
    (.splitTheta 788841963 (.covered .firstPositive ⟨40265318, 41943041⟩ ⟨784861736, 789090728⟩)
    (.covered .firstPositive ⟨40265318, 41943041⟩ ⟨789090727, 792324662⟩))))) (.splitTheta
    707788621 (.splitTheta 698860914 (.splitTheta 685647908 (.splitTheta 677077309 (.splitTheta
    672077793 .empty (.splitTheta 672792009 .empty (.covered .firstNegative ⟨41104179, 41943041⟩
    ⟨673506226, 677791526⟩))) (.splitTheta 680648392 (.covered .firstNegative ⟨41104179,
    41943041⟩ ⟨677791525, 681362609⟩) (.splitTheta 683505258 (.covered .firstNegative ⟨41104179,
    41943041⟩ ⟨681362608, 684219475⟩) (.covered .firstNegative ⟨41104179, 41943041⟩ ⟨684219474,
    686362125⟩)))) (.splitTheta 694218506 (.splitTheta 689933207 (.splitTheta 687790557
    (.covered .firstNegative ⟨41104179, 41943041⟩ ⟨686362124, 688504775⟩) .empty) .empty)
    .empty)) (.splitPhi 41104179 (.splitTheta 703146214 (.splitTheta 701003564 (.splitTheta
    699932239 .empty (.covered .firstNegative ⟨41104179, 41523610⟩ ⟨700289347, 701360673⟩))
    (.splitTheta 702074889 (.covered .secondPositive ⟨41104179, 41523610⟩ ⟨701360672,
    702431998⟩) (.covered .secondPositive ⟨41104179, 41523610⟩ ⟨702431997, 703503323⟩))) .empty)
    (.splitTheta 703860430 (.splitTheta 702074889 (.splitTheta 699932239 .empty (.covered
    .firstNegative ⟨41523609, 41943041⟩ ⟨700289347, 702431998⟩)) (.covered .firstNegative
    ⟨41523609, 41943041⟩ ⟨702431997, 704217539⟩)) (.splitTheta 705288863 (.covered
    .firstNegative ⟨41523609, 41943041⟩ ⟨704217538, 705645973⟩) (.splitTheta 706717296 (.covered
    .firstNegative ⟨41523609, 41943041⟩ ⟨705645972, 707074406⟩) (.covered .firstNegative
    ⟨41523609, 41943041⟩ ⟨707074405, 708145731⟩)))))) (.splitTheta 713680908 (.splitTheta
    712073921 (.splitPhi 41104179 .empty (.splitTheta 709931271 (.splitTheta 708859946 (.covered
    .firstNegative ⟨41523609, 41943041⟩ ⟨708145730, 709217055⟩) .empty) .empty)) .empty)
    (.splitPhi 41104179 (.splitPhi 40894464 .empty (.splitTheta 714573679 .empty (.splitTheta
    715287895 (.covered .secondPositive ⟨41104179, 41313895⟩ ⟨714752233, 715466450⟩) .empty)))
    (.splitTheta 714395125 .empty (.splitPhi 41313894 (.splitTheta 714573679 .empty (.splitTheta
    715287895 (.covered .secondPositive ⟨41313894, 41523610⟩ ⟨714752233, 715466450⟩) .empty))
    (.splitPhi 41523609 (.splitTheta 715109341 (.covered .secondPositive ⟨41523609, 41733325⟩
    ⟨714573679, 715287896⟩) .empty) (.covered .firstNegative ⟨41733324, 41943041⟩ ⟨714573679,
    715645005⟩))))))))) (.splitTheta 768381110 (.splitPhi 43201331 (.splitPhi 42781900
    (.splitTheta 763343635 (.splitTheta 707788621 (.splitPhi 41943040 (.splitTheta 702074889
    (.splitTheta 698503806 .empty (.splitTheta 699932239 .empty (.covered .firstNegative
    ⟨41943040, 42781901⟩ ⟨700646456, 702789106⟩))) .empty) (.splitTheta 699932239 .empty
    (.splitTheta 704217538 (.covered .firstNegative ⟨42781900, 43620762⟩ ⟨700646456, 704931756⟩)
    (.covered .firstNegative ⟨42781900, 43620762⟩ ⟨704931755, 708502839⟩)))) (.splitTheta
    713502354 (.splitPhi 41943040 .empty (.splitTheta 710645488 (.covered .firstNegative
    ⟨42781900, 43620762⟩ ⟨708502838, 711359705⟩) (.splitPhi 42362470 .empty (.covered
    .firstNegative ⟨42781900, 43620762⟩ ⟨711359704, 714216571⟩)))) (.splitPhi 42362470 .empty
    (.covered .secondNegative ⟨42781900, 43201332⟩ ⟨762472961, 763405827⟩)))) (.splitTheta
    765395940 (.splitTheta 764338692 (.covered .secondNegative ⟨42781900, 43201332⟩ ⟨763405826,
    764400884⟩) (.covered .secondNegative ⟨42781900, 43201332⟩ ⟨764400883, 765458132⟩))
    (.splitTheta 766515378 (.covered .secondNegative ⟨42781900, 43201332⟩ ⟨765458131,
    766577570⟩) (.splitTheta 767448244 (.splitTheta 767323862 (.covered .firstPositive
    ⟨42781900, 43201332⟩ ⟨766577569, 767386054⟩) .empty) .empty)))) (.splitTheta 765582513
    (.splitTheta 764463074 (.splitTheta 763405826 (.covered .secondNegative ⟨43201331, 43620762⟩
    ⟨762472961, 763468018⟩) (.covered .secondNegative ⟨43201331, 43620762⟩ ⟨763468017,
    764525266⟩)) (.covered .secondNegative ⟨43201331, 43620762⟩ ⟨764525265, 765644705⟩))
    (.splitTheta 766764143 (.covered .secondNegative ⟨43201331, 43620762⟩ ⟨765644704,
    766826335⟩) (.splitTheta 767572626 (.splitTheta 767323862 (.covered .secondNegative
    ⟨43201331, 43620762⟩ ⟨766826334, 767386054⟩) .empty) .empty)))) (.splitPhi 43620761
    (.splitTheta 764587456 (.splitTheta 763468017 (.splitTheta 730643552 .empty (.covered
    .secondNegative ⟨43620761, 44040193⟩ ⟨762472961, 763530209⟩)) (.covered .secondNegative
    ⟨43620761, 44040193⟩ ⟨763530208, 764649648⟩)) (.splitTheta 765458131 (.splitTheta 765395940
    (.covered .secondNegative ⟨43620761, 44040193⟩ ⟨764649647, 765458132⟩) .empty) .empty))
    (.splitPhi 44040192 (.splitTheta 764463074 (.splitTheta 763530208 (.covered .secondNegative
    ⟨44040192, 44459623⟩ ⟨762472961, 763592400⟩) (.covered .secondNegative ⟨44040192, 44459623⟩
    ⟨763592399, 764525266⟩)) (.splitTheta 765395940 (.splitTheta 764525265 .empty (.covered
    .secondNegative ⟨44040192, 44459623⟩ ⟨764587456, 765458132⟩)) .empty)) .empty))) (.splitPhi
    44459622 (.splitPhi 42781900 (.splitPhi 41943040 (.splitTheta 788220052 (.covered
    .firstPositive ⟨41943040, 42781901⟩ ⟨784612972, 788344435⟩) (.splitTheta 791080840 (.covered
    .firstPositive ⟨41943040, 42781901⟩ ⟨788344434, 791205223⟩) .empty)) (.splitTheta 788717581
    (.splitTheta 787100614 (.splitTheta 785732411 (.covered .firstPositive ⟨42781900, 43620762⟩
    ⟨784612972, 785856794⟩) (.covered .firstPositive ⟨42781900, 43620762⟩ ⟨785856793,
    787224997⟩)) (.covered .firstPositive ⟨42781900, 43620762⟩ ⟨787224996, 788841964⟩))
    (.splitTheta 790458930 (.covered .firstPositive ⟨42781900, 43620762⟩ ⟨788841963, 790583313⟩)
    (.splitTheta 791329604 (.splitTheta 791080840 (.covered .firstPositive ⟨42781900, 43620762⟩
    ⟨790583312, 791205223⟩) .empty) .empty)))) (.splitPhi 43620761 (.splitTheta 787722524
    (.splitTheta 786478703 (.splitTheta 785359264 (.covered .secondNegative ⟨43620761, 44459623⟩
    ⟨784364208, 785483647⟩) (.covered .secondNegative ⟨43620761, 44459623⟩ ⟨785483646,
    786603086⟩)) (.covered .secondNegative ⟨43620761, 44459623⟩ ⟨786603085, 787846907⟩))
    (.splitTheta 790334548 (.splitTheta 788966345 (.covered .secondNegative ⟨43620761, 44459623⟩
    ⟨787846906, 789090728⟩) (.covered .secondNegative ⟨43620761, 44459623⟩ ⟨789090727,
    790458931⟩)) (.covered .secondNegative ⟨43620761, 44459623⟩ ⟨790458930, 791827134⟩)))
    (.splitTheta 787846906 (.splitTheta 786603085 (.splitTheta 785359264 (.covered
    .secondNegative ⟨44459622, 45298484⟩ ⟨784364208, 785483647⟩) (.covered .secondNegative
    ⟨44459622, 45298484⟩ ⟨785483646, 786727468⟩)) (.covered .secondNegative ⟨44459622, 45298484⟩
    ⟨786727467, 787971289⟩)) (.splitTheta 789215109 (.covered .secondNegative ⟨44459622,
    45298484⟩ ⟨787971288, 789339492⟩) (.splitTheta 790583312 (.covered .secondNegative
    ⟨44459622, 45298484⟩ ⟨789339491, 790707695⟩) (.covered .secondNegative ⟨44459622, 45298484⟩
    ⟨790707694, 791578370⟩)))))) (.splitPhi 46137344 (.splitPhi 45298483 (.splitTheta 788220052
    (.splitTheta 786851849 (.splitTheta 785483646 (.covered .secondNegative ⟨45298483, 46137345⟩
    ⟨784364208, 785608029⟩) (.covered .secondNegative ⟨45298483, 46137345⟩ ⟨785608028,
    786976232⟩)) (.covered .secondNegative ⟨45298483, 46137345⟩ ⟨786976231, 788344435⟩))
    (.splitTheta 789712637 (.covered .secondNegative ⟨45298483, 46137345⟩ ⟨788344434,
    789837020⟩) (.covered .secondNegative ⟨45298483, 46137345⟩ ⟨789837019, 791329605⟩)))
    (.splitTheta 787846906 (.splitTheta 786105557 (.covered .firstNegative ⟨46137344, 46976205⟩
    ⟨784364208, 786229940⟩) (.covered .firstNegative ⟨46137344, 46976205⟩ ⟨786229939,
    787971289⟩)) (.splitTheta 789463873 (.covered .secondNegative ⟨46137344, 46976205⟩
    ⟨787971288, 789588256⟩) (.splitTheta 791080840 (.covered .secondNegative ⟨46137344,
    46976205⟩ ⟨789588255, 791205223⟩) .empty)))) (.splitPhi 46976204 (.splitTheta 787349378
    (.splitTheta 785359264 (.covered .firstNegative ⟨46976204, 48653927⟩ ⟨783369151, 785608029⟩)
    (.covered .firstNegative ⟨46976204, 48653927⟩ ⟨785608028, 787598143⟩)) (.splitTheta
    789090727 (.covered .firstNegative ⟨46976204, 48653927⟩ ⟨787598142, 789339492⟩) (.splitTheta
    790832076 (.covered .firstNegative ⟨46976204, 48653927⟩ ⟨789339491, 791080841⟩) .empty)))
    (.splitPhi 48653926 (.splitTheta 789837019 (.covered .firstNegative ⟨48653926, 50331649⟩
    ⟨783369151, 790085785⟩) (.covered .firstNegative ⟨48653926, 50331649⟩ ⟨790085784,
    791329605⟩)) (.splitTheta 790334548 (.covered .firstNegative ⟨50331648, 53687092⟩
    ⟨783369151, 790832077⟩) .empty))))))

/-- The kernel verifies the selected residual endpoint for every rectangle. -/
theorem coverChecked : cover.check = true := by
  gerver_kernel_decide

end GerverSofa.PartE.ReplayData.Bundle008

namespace GerverSofa.PartE.ReplayData.Bundle009

/-- Verified rectangles indexed by the lower endpoints of the subdivision cells. -/
def cover : RectangleCover :=
  .splitPhi 42362470 (.splitPhi 42152755 (.splitPhi 41943040 (.splitPhi 41523609 (.splitPhi
    40265318 (.splitPhi 33554432 (.splitPhi 26843545 (.splitPhi 13421772 (.splitPhi 0 .empty
    (.covered .firstPositive ⟨13421772, 26843546⟩ ⟨795309831, 803270286⟩)) (.covered
    .firstPositive ⟨26843545, 33554433⟩ ⟨795309831, 803270286⟩)) (.covered .firstPositive
    ⟨33554432, 36909876⟩ ⟨795309831, 803270286⟩)) (.splitPhi 36909875 (.splitTheta 801280171
    (.covered .firstPositive ⟨36909875, 40265319⟩ ⟨795309831, 801777701⟩) (.covered
    .firstPositive ⟨36909875, 40265319⟩ ⟨801777700, 803270286⟩)) (.splitTheta 797299944
    (.covered .firstPositive ⟨40265318, 41943041⟩ ⟨792324661, 797548710⟩) (.covered
    .firstPositive ⟨40265318, 41943041⟩ ⟨797548709, 800285116⟩)))) (.splitPhi 41104179
    (.splitTheta 737907499 (.covered .firstPositive ⟨41104179, 41523610⟩ ⟨736601487, 737969691⟩)
    (.covered .firstPositive ⟨41104179, 41523610⟩ ⟨737969690, 739089130⟩)) (.splitTheta
    737845308 (.splitTheta 737285588 (.splitTheta 736850251 (.splitTheta 736663678 .empty
    (.covered .firstPositive ⟨41523609, 41943041⟩ ⟨736725869, 736912443⟩)) (.splitTheta
    737036824 (.covered .firstPositive ⟨41523609, 41943041⟩ ⟨736912442, 737099016⟩) (.covered
    .firstPositive ⟨41523609, 41943041⟩ ⟨737099015, 737347780⟩))) (.splitTheta 737534353
    (.covered .firstPositive ⟨41523609, 41943041⟩ ⟨737347779, 737596545⟩) (.covered
    .firstPositive ⟨41523609, 41943041⟩ ⟨737596544, 737907500⟩))) (.splitTheta 738218454
    (.covered .firstPositive ⟨41523609, 41943041⟩ ⟨737907499, 738280646⟩) (.splitTheta 738653791
    (.covered .firstPositive ⟨41523609, 41943041⟩ ⟨738280645, 738715983⟩) (.covered
    .firstPositive ⟨41523609, 41943041⟩ ⟨738715982, 739089130⟩)))))) (.splitTheta 737627639
    (.splitTheta 736663678 (.splitTheta 736368271 (.covered .firstPositive ⟨41943040, 42047898⟩
    ⟨736103959, 736383819⟩) .empty) (.splitTheta 737161206 (.splitTheta 736943538 (.splitTheta
    736788060 .empty (.splitTheta 736850251 .empty (.covered .firstPositive ⟨41943040, 42152756⟩
    ⟨736881347, 736974634⟩))) (.splitTheta 737036824 (.covered .firstPositive ⟨41943040,
    42152756⟩ ⟨736974633, 737067921⟩) (.covered .firstPositive ⟨41943040, 42152756⟩ ⟨737067920,
    737192303⟩))) (.splitTheta 737441066 (.splitTheta 737285588 (.covered .firstPositive
    ⟨41943040, 42152756⟩ ⟨737192302, 737316685⟩) (.covered .firstPositive ⟨41943040, 42152756⟩
    ⟨737316684, 737472163⟩)) (.covered .firstPositive ⟨41943040, 42152756⟩ ⟨737472162,
    737658736⟩)))) (.splitTheta 738684887 (.splitTheta 738094072 (.splitTheta 737845308
    (.covered .firstPositive ⟨41943040, 42152756⟩ ⟨737658735, 737876404⟩) (.covered
    .firstPositive ⟨41943040, 42152756⟩ ⟨737876403, 738125168⟩)) (.splitTheta 738373932
    (.covered .firstPositive ⟨41943040, 42152756⟩ ⟨738125167, 738405028⟩) (.covered
    .firstPositive ⟨41943040, 42152756⟩ ⟨738405027, 738715983⟩))) (.splitTheta 795807359 .empty
    (.splitTheta 798046237 (.splitTheta 796553652 (.covered .firstPositive ⟨41943040, 43620762⟩
    ⟨796056124, 796802417⟩) (.splitTheta 797299944 (.covered .firstPositive ⟨41943040, 43620762⟩
    ⟨796802416, 797548710⟩) (.covered .firstPositive ⟨41943040, 43620762⟩ ⟨797548709,
    798295002⟩))) (.splitTheta 799041294 (.covered .firstPositive ⟨41943040, 43620762⟩
    ⟨798295001, 799290059⟩) (.covered .firstPositive ⟨41943040, 43620762⟩ ⟨799290058,
    800285116⟩))))))) (.splitTheta 737176754 (.splitTheta 736446009 (.splitPhi 42047897
    (.splitTheta 736306079 (.covered .firstPositive ⟨42047897, 42152756⟩ ⟨736103959, 736321628⟩)
    (.splitTheta 736368271 (.covered .firstPositive ⟨42047897, 42152756⟩ ⟨736321627, 736383819⟩)
    .empty)) (.splitTheta 736243888 (.splitTheta 736150602 .empty (.splitTheta 736197245
    (.covered .secondNegative ⟨42152755, 42257613⟩ ⟨736166150, 736212794⟩) (.covered
    .secondNegative ⟨42152755, 42257613⟩ ⟨736212793, 736259437⟩))) (.splitTheta 736337175
    (.splitTheta 736290532 (.covered .secondNegative ⟨42152755, 42257613⟩ ⟨736259436,
    736306080⟩) (.covered .secondNegative ⟨42152755, 42257613⟩ ⟨736306079, 736352724⟩))
    (.splitTheta 736383818 (.covered .secondNegative ⟨42152755, 42257613⟩ ⟨736352723,
    736399367⟩) (.covered .secondNegative ⟨42152755, 42257613⟩ ⟨736399366, 736461558⟩)))))
    (.splitTheta 736788060 (.splitTheta 736632582 (.splitTheta 736508200 (.splitPhi 42047897
    .empty (.covered .secondNegative ⟨42152755, 42257613⟩ ⟨736461557, 736523749⟩)) (.splitTheta
    736570391 (.covered .secondNegative ⟨42152755, 42257613⟩ ⟨736523748, 736585940⟩) (.covered
    .secondNegative ⟨42152755, 42257613⟩ ⟨736585939, 736648131⟩))) (.splitTheta 736710321
    (.covered .secondNegative ⟨42152755, 42257613⟩ ⟨736648130, 736725870⟩) (.covered
    .secondNegative ⟨42152755, 42257613⟩ ⟨736725869, 736803609⟩))) (.splitTheta 736974633
    (.splitTheta 736881347 (.covered .secondNegative ⟨42152755, 42257613⟩ ⟨736803608,
    736896895⟩) (.covered .secondNegative ⟨42152755, 42257613⟩ ⟨736896894, 736990182⟩))
    (.splitTheta 737067920 (.covered .secondNegative ⟨42152755, 42257613⟩ ⟨736990181,
    737083469⟩) (.covered .secondNegative ⟨42152755, 42257613⟩ ⟨737083468, 737192303⟩)))))
    (.splitTheta 738016333 (.splitTheta 737534353 (.splitTheta 737409970 (.splitTheta 737285588
    (.covered .secondNegative ⟨42152755, 42257613⟩ ⟨737192302, 737301137⟩) (.covered
    .secondNegative ⟨42152755, 42257613⟩ ⟨737301136, 737425519⟩)) (.covered .secondNegative
    ⟨42152755, 42257613⟩ ⟨737425518, 737549901⟩)) (.splitTheta 737829760 (.splitTheta 737674282
    (.covered .firstPositive ⟨42152755, 42257613⟩ ⟨737549900, 737689831⟩) (.covered
    .firstPositive ⟨42152755, 42257613⟩ ⟨737689830, 737845309⟩)) (.covered .firstPositive
    ⟨42152755, 42257613⟩ ⟨737845308, 738031882⟩))) (.splitTheta 738234002 (.covered
    .firstPositive ⟨42152755, 42257613⟩ ⟨738031881, 738249551⟩) (.splitTheta 738482766 (.covered
    .firstPositive ⟨42152755, 42257613⟩ ⟨738249550, 738498315⟩) (.covered .firstPositive
    ⟨42152755, 42257613⟩ ⟨738498314, 738715983⟩)))))) (.splitPhi 42257612 (.splitTheta 737409970
    (.splitTheta 736710321 (.splitTheta 736383818 (.splitTheta 736259436 (.splitTheta 736197245
    (.splitTheta 736135054 (.covered .secondNegative ⟨42257612, 42362471⟩ ⟨736103959,
    736150603⟩) (.covered .secondNegative ⟨42257612, 42362471⟩ ⟨736150602, 736212794⟩))
    (.covered .secondNegative ⟨42257612, 42362471⟩ ⟨736212793, 736274985⟩)) (.splitTheta
    736321627 (.covered .secondNegative ⟨42257612, 42362471⟩ ⟨736274984, 736337176⟩) (.covered
    .secondNegative ⟨42257612, 42362471⟩ ⟨736337175, 736399367⟩))) (.splitTheta 736539296
    (.splitTheta 736461557 (.covered .secondNegative ⟨42257612, 42362471⟩ ⟨736399366,
    736477106⟩) (.covered .secondNegative ⟨42257612, 42362471⟩ ⟨736477105, 736554845⟩))
    (.splitTheta 736617035 (.covered .secondNegative ⟨42257612, 42362471⟩ ⟨736554844,
    736632583⟩) (.covered .secondNegative ⟨42257612, 42362471⟩ ⟨736632582, 736725870⟩))))
    (.splitTheta 737021276 (.splitTheta 736912442 (.splitTheta 736803608 (.covered
    .secondNegative ⟨42257612, 42362471⟩ ⟨736725869, 736819157⟩) (.covered .secondNegative
    ⟨42257612, 42362471⟩ ⟨736819156, 736927991⟩)) (.covered .secondNegative ⟨42257612, 42362471⟩
    ⟨736927990, 737036825⟩)) (.splitTheta 737270041 (.splitTheta 737145659 (.covered
    .secondNegative ⟨42257612, 42362471⟩ ⟨737036824, 737161207⟩) (.covered .secondNegative
    ⟨42257612, 42362471⟩ ⟨737161206, 737285589⟩)) (.covered .secondNegative ⟨42257612, 42362471⟩
    ⟨737285588, 737425519⟩)))) (.splitTheta 738062976 (.splitTheta 737705378 (.splitTheta
    737549900 (.covered .secondNegative ⟨42257612, 42362471⟩ ⟨737425518, 737565449⟩) (.covered
    .secondNegative ⟨42257612, 42362471⟩ ⟨737565448, 737720927⟩)) (.splitTheta 737876403
    (.covered .secondNegative ⟨42257612, 42362471⟩ ⟨737720926, 737891952⟩) (.covered
    .secondNegative ⟨42257612, 42362471⟩ ⟨737891951, 738078525⟩))) (.splitTheta 738451670
    (.splitTheta 738249550 (.covered .secondNegative ⟨42257612, 42362471⟩ ⟨738078524,
    738265098⟩) (.covered .secondNegative ⟨42257612, 42362471⟩ ⟨738265097, 738467219⟩))
    (.splitTheta 738669339 (.covered .secondNegative ⟨42257612, 42362471⟩ ⟨738467218,
    738684888⟩) .empty)))) (.splitTheta 737316684 (.splitTheta 736679226 (.splitTheta 736383818
    (.splitTheta 736228341 (.splitTheta 736150602 (.covered .secondNegative ⟨42362470, 42467329⟩
    ⟨736103959, 736166151⟩) (.covered .secondNegative ⟨42362470, 42467329⟩ ⟨736166150,
    736243889⟩)) (.splitTheta 736306079 (.covered .secondNegative ⟨42362470, 42467329⟩
    ⟨736243888, 736321628⟩) (.covered .secondNegative ⟨42362470, 42467329⟩ ⟨736321627,
    736399367⟩))) (.splitTheta 736570391 (.splitTheta 736477105 (.covered .secondNegative
    ⟨42362470, 42467329⟩ ⟨736399366, 736492654⟩) (.covered .secondNegative ⟨42362470, 42467329⟩
    ⟨736492653, 736585940⟩)) (.covered .secondNegative ⟨42362470, 42467329⟩ ⟨736585939,
    736694775⟩))) (.splitTheta 737036824 (.splitTheta 736912442 (.splitTheta 736788060 (.covered
    .secondNegative ⟨42362470, 42467329⟩ ⟨736694774, 736803609⟩) (.covered .secondNegative
    ⟨42362470, 42467329⟩ ⟨736803608, 736927991⟩)) (.covered .secondNegative ⟨42362470, 42467329⟩
    ⟨736927990, 737052373⟩)) (.splitTheta 737176754 (.covered .secondNegative ⟨42362470,
    42467329⟩ ⟨737052372, 737192303⟩) (.covered .secondNegative ⟨42362470, 42467329⟩ ⟨737192302,
    737332233⟩)))) (.splitTheta 738016333 (.splitTheta 737643187 (.splitTheta 737472162
    (.covered .secondNegative ⟨42362470, 42467329⟩ ⟨737332232, 737487710⟩) (.covered
    .secondNegative ⟨42362470, 42467329⟩ ⟨737487709, 737658736⟩)) (.splitTheta 737829760
    (.covered .secondNegative ⟨42362470, 42467329⟩ ⟨737658735, 737845309⟩) (.covered
    .secondNegative ⟨42362470, 42467329⟩ ⟨737845308, 738031882⟩))) (.splitTheta 738436123
    (.splitTheta 738218454 (.covered .secondNegative ⟨42362470, 42467329⟩ ⟨738031881,
    738234003⟩) (.covered .secondNegative ⟨42362470, 42467329⟩ ⟨738234002, 738451671⟩))
    (.splitTheta 738669339 (.covered .secondNegative ⟨42362470, 42467329⟩ ⟨738451670,
    738684888⟩) .empty)))))) (.splitPhi 42991616 (.splitPhi 42467328 (.splitTheta 737363327
    (.splitTheta 736756965 (.splitTheta 736399366 (.splitTheta 736259436 (.covered
    .firstNegative ⟨42467328, 42572186⟩ ⟨736103959, 736274985⟩) (.covered .firstNegative
    ⟨42467328, 42572186⟩ ⟨736274984, 736414915⟩)) (.splitTheta 736523748 (.covered
    .firstNegative ⟨42467328, 42572186⟩ ⟨736414914, 736539297⟩) (.splitTheta 736632582 (.covered
    .firstNegative ⟨42467328, 42572186⟩ ⟨736539296, 736648131⟩) (.covered .secondNegative
    ⟨42467328, 42572186⟩ ⟨736648130, 736772513⟩)))) (.splitTheta 737036824 (.splitTheta
    736896894 (.covered .secondNegative ⟨42467328, 42572186⟩ ⟨736772512, 736912443⟩) (.covered
    .secondNegative ⟨42467328, 42572186⟩ ⟨736912442, 737052373⟩)) (.splitTheta 737192302
    (.covered .secondNegative ⟨42467328, 42572186⟩ ⟨737052372, 737207851⟩) (.covered
    .secondNegative ⟨42467328, 42572186⟩ ⟨737207850, 737378876⟩)))) (.splitTheta 737923047
    (.splitTheta 737720926 (.splitTheta 737534353 (.covered .secondNegative ⟨42467328, 42572186⟩
    ⟨737378875, 737549901⟩) (.covered .secondNegative ⟨42467328, 42572186⟩ ⟨737549900,
    737736474⟩)) (.covered .secondNegative ⟨42467328, 42572186⟩ ⟨737736473, 737938595⟩))
    (.splitTheta 738373932 (.splitTheta 738140715 (.covered .secondNegative ⟨42467328, 42572186⟩
    ⟨737938594, 738156264⟩) (.covered .secondNegative ⟨42467328, 42572186⟩ ⟨738156263,
    738389480⟩)) (.splitTheta 738622696 (.covered .secondNegative ⟨42467328, 42572186⟩
    ⟨738389479, 738638245⟩) (.covered .secondNegative ⟨42467328, 42572186⟩ ⟨738638244,
    738715983⟩))))) (.splitPhi 42572185 (.splitTheta 737860856 (.splitTheta 737099015
    (.splitTheta 736632582 (.splitTheta 736290532 (.covered .firstNegative ⟨42572185, 42781901⟩
    ⟨736103959, 736321628⟩) (.splitTheta 736477105 (.covered .firstNegative ⟨42572185, 42781901⟩
    ⟨736321627, 736508201⟩) (.covered .firstNegative ⟨42572185, 42781901⟩ ⟨736508200,
    736663679⟩))) (.splitTheta 736881347 (.splitTheta 736756965 (.covered .firstNegative
    ⟨42572185, 42781901⟩ ⟨736663678, 736788061⟩) (.covered .firstNegative ⟨42572185, 42781901⟩
    ⟨736788060, 736912443⟩)) (.splitTheta 736974633 (.covered .firstNegative ⟨42572185,
    42781901⟩ ⟨736912442, 737005730⟩) (.splitTheta 737067920 (.covered .firstNegative ⟨42572185,
    42781901⟩ ⟨737005729, 737099016⟩) .empty)))) (.splitTheta 737596544 .empty (.splitTheta
    737643187 .empty (.covered .firstNegative ⟨42572185, 42677044⟩ ⟨737658735, 737876404⟩))))
    (.splitTheta 738342836 (.splitTheta 738094072 (.covered .secondNegative ⟨42572185, 42677044⟩
    ⟨737876403, 738109621⟩) (.covered .secondNegative ⟨42572185, 42677044⟩ ⟨738109620,
    738358385⟩)) (.splitTheta 738607148 (.covered .secondNegative ⟨42572185, 42677044⟩
    ⟨738358384, 738622697⟩) (.covered .firstNegative ⟨42572185, 42677044⟩ ⟨738622696,
    738715983⟩)))) (.splitPhi 42677043 (.splitTheta 738140715 (.splitTheta 737643187 .empty
    (.covered .firstNegative ⟨42677043, 42781901⟩ ⟨737658735, 738156264⟩)) (.splitTheta
    738560505 (.covered .firstNegative ⟨42677043, 42781901⟩ ⟨738156263, 738576054⟩) (.covered
    .firstNegative ⟨42677043, 42781901⟩ ⟨738576053, 738715983⟩))) (.splitTheta 738031881
    (.splitTheta 737036824 (.splitTheta 736601487 (.splitTheta 736352723 (.covered
    .firstNegative ⟨42781900, 43201332⟩ ⟨736103959, 736414915⟩) (.covered .firstNegative
    ⟨42781900, 43201332⟩ ⟨736414914, 736663679⟩)) (.splitTheta 736850251 (.covered
    .firstNegative ⟨42781900, 43201332⟩ ⟨736663678, 736912443⟩) (.covered .firstNegative
    ⟨42781900, 43201332⟩ ⟨736912442, 737099016⟩))) (.splitTheta 737534353 (.splitTheta 737285588
    (.splitTheta 737223397 (.covered .firstNegative ⟨42781900, 43201332⟩ ⟨737099015, 737285589⟩)
    .empty) .empty) .empty)) (.splitPhi 42781900 (.splitTheta 738280645 .empty (.covered
    .firstNegative ⟨42781900, 42991617⟩ ⟨738311741, 738591601⟩)) (.splitTheta 738280645 .empty
    (.covered .firstNegative ⟨42991616, 43201332⟩ ⟨738311741, 738591601⟩))))))) (.splitPhi
    45298483 (.splitPhi 43620761 (.splitTheta 793195336 (.splitTheta 737409970 (.covered
    .firstNegative ⟨43201331, 43620762⟩ ⟨736103959, 737472163⟩) (.splitPhi 43201331 (.covered
    .firstNegative ⟨43201331, 43620762⟩ ⟨737472162, 738591601⟩) (.covered .secondNegative
    ⟨43620761, 44459623⟩ ⟨791827133, 793319719⟩))) (.splitTheta 796304888 (.splitTheta 794687921
    (.covered .secondNegative ⟨43620761, 44459623⟩ ⟨793319718, 794812304⟩) (.covered
    .secondNegative ⟨43620761, 44459623⟩ ⟨794812303, 796429271⟩)) (.splitTheta 797921855
    (.covered .secondNegative ⟨43620761, 44459623⟩ ⟨796429270, 798046238⟩) (.covered
    .secondNegative ⟨43620761, 44459623⟩ ⟨798046237, 799787587⟩)))) (.splitPhi 44459622
    (.splitTheta 796304888 (.splitTheta 794563539 (.splitTheta 792946572 (.covered
    .secondNegative ⟨44459622, 45298484⟩ ⟨791578369, 793070955⟩) (.covered .secondNegative
    ⟨44459622, 45298484⟩ ⟨793070954, 794687922⟩)) (.covered .secondNegative ⟨44459622, 45298484⟩
    ⟨794687921, 796429271⟩)) (.splitTheta 798046237 (.covered .secondNegative ⟨44459622,
    45298484⟩ ⟨796429270, 798170620⟩) (.covered .secondNegative ⟨44459622, 45298484⟩ ⟨798170619,
    799787587⟩))) (.splitTheta 794563539 (.splitTheta 792822189 (.covered .secondNegative
    ⟨45298483, 46137345⟩ ⟨791329604, 792946573⟩) (.covered .secondNegative ⟨45298483, 46137345⟩
    ⟨792946572, 794687922⟩)) (.splitTheta 796304888 (.covered .secondNegative ⟨45298483,
    46137345⟩ ⟨794687921, 796429271⟩) (.splitTheta 798170619 (.covered .secondNegative
    ⟨45298483, 46137345⟩ ⟨796429270, 798295002⟩) (.covered .secondNegative ⟨45298483, 46137345⟩
    ⟨798295001, 799538823⟩)))))) (.splitPhi 46976204 (.splitTheta 794812303 (.splitPhi 46137344
    (.splitTheta 792946572 (.covered .secondNegative ⟨46137344, 46976205⟩ ⟨791329604,
    793070955⟩) (.covered .secondNegative ⟨46137344, 46976205⟩ ⟨793070954, 794936686⟩))
    (.splitTheta 792573425 (.covered .firstNegative ⟨46976204, 48653927⟩ ⟨791329604, 792822190⟩)
    (.splitTheta 793817246 (.covered .firstNegative ⟨46976204, 48653927⟩ ⟨792822189, 794066011⟩)
    (.covered .firstNegative ⟨46976204, 48653927⟩ ⟨794066010, 795061068⟩)))) (.splitPhi 46137344
    (.splitTheta 796678034 (.covered .secondNegative ⟨46137344, 46976205⟩ ⟨794936685,
    796802417⟩) (.splitTheta 798668147 (.covered .secondNegative ⟨46137344, 46976205⟩
    ⟨796802416, 798792531⟩) (.covered .secondNegative ⟨46137344, 46976205⟩ ⟨798792530,
    799290059⟩))) (.splitTheta 796802416 (.splitTheta 795807359 (.covered .firstNegative
    ⟨46976204, 48653927⟩ ⟨795061067, 796056125⟩) (.covered .firstNegative ⟨46976204, 48653927⟩
    ⟨796056124, 797051181⟩)) (.splitTheta 797548709 (.covered .firstNegative ⟨46976204,
    48653927⟩ ⟨797051180, 797797474⟩) (.splitTheta 798295001 (.covered .firstNegative ⟨46976204,
    48653927⟩ ⟨797797473, 798543766⟩) .empty))))) (.splitPhi 50331648 (.splitPhi 48653926
    (.splitTheta 796802416 (.covered .firstNegative ⟨48653926, 50331649⟩ ⟨791329604, 797051181⟩)
    (.covered .firstNegative ⟨48653926, 50331649⟩ ⟨797051180, 799290059⟩)) (.splitTheta
    797299944 (.covered .firstNegative ⟨50331648, 53687092⟩ ⟨791329604, 797797474⟩) (.covered
    .firstNegative ⟨50331648, 53687092⟩ ⟨797797473, 799290059⟩))) (.splitPhi 60397977 (.splitPhi
    53687091 (.splitTheta 787349378 (.covered .firstNegative ⟨53687091, 60397978⟩ ⟨779388924,
    788344435⟩) (.covered .firstNegative ⟨53687091, 60397978⟩ ⟨788344434, 795309832⟩)) (.covered
    .firstNegative ⟨60397977, 67108865⟩ ⟨779388924, 795309832⟩)) (.splitPhi 80530636 (.splitPhi
    67108864 (.covered .firstNegative ⟨67108864, 80530637⟩ ⟨779388924, 795309832⟩) (.covered
    .firstNegative ⟨80530636, 107374183⟩ ⟨779388924, 795309832⟩)) (.splitPhi 161061273
    (.splitPhi 107374182 (.splitTheta 779388924 (.covered .firstNegative ⟨107374182, 161061274⟩
    ⟨763468017, 787349379⟩) .empty) (.covered .firstNegative ⟨161061273, 214748365⟩ ⟨763468017,
    795309832⟩)) (.splitPhi 214748364 (.covered .firstNegative ⟨214748364, 322122548⟩
    ⟨731626204, 795309832⟩) (.covered .firstNegative ⟨322122547, 429496730⟩ ⟨731626204,
    795309832⟩)))))))))

/-- The kernel verifies the selected residual endpoint for every rectangle. -/
theorem coverChecked : cover.check = true := by
  gerver_kernel_decide

end GerverSofa.PartE.ReplayData.Bundle009

namespace GerverSofa.PartE.ReplayData.Bundle010

/-- Verified rectangles indexed by the lower endpoints of the subdivision cells. -/
def cover : RectangleCover :=
  .splitPhi 43620761 (.splitTheta 747422728 (.splitPhi 40265318 (.splitPhi 38587596 (.splitPhi
    36909875 (.splitPhi 33554432 (.splitPhi 26843545 (.splitPhi 13421772 (.splitPhi 0 .empty
    (.covered .firstPositive ⟨13421772, 26843546⟩ ⟨739586657, 747547111⟩)) (.covered
    .firstPositive ⟨26843545, 33554433⟩ ⟨739586657, 747547111⟩)) (.splitTheta 746054525
    (.covered .firstPositive ⟨33554432, 36909876⟩ ⟨738094072, 746552055⟩) .empty)) (.splitTheta
    744561940 (.covered .firstPositive ⟨36909875, 38587597⟩ ⟨737596544, 744810706⟩) (.covered
    .firstPositive ⟨36909875, 38587597⟩ ⟨744810705, 747547111⟩))) (.splitTheta 742074299
    (.splitTheta 739586657 (.covered .firstPositive ⟨38587596, 40265319⟩ ⟨737596544, 739835422⟩)
    (.covered .firstPositive ⟨38587596, 40265319⟩ ⟨739835421, 742323064⟩)) (.splitTheta
    745059469 (.covered .firstPositive ⟨38587596, 40265319⟩ ⟨742323063, 745308234⟩) (.covered
    .firstPositive ⟨38587596, 40265319⟩ ⟨745308233, 747547111⟩)))) (.splitTheta 740706096
    (.splitTheta 738715982 (.splitTheta 736974633 (.covered .firstPositive ⟨40265318, 41104180⟩
    ⟨735606430, 737099016⟩) (.covered .firstPositive ⟨40265318, 41104180⟩ ⟨737099015,
    738840365⟩)) (.covered .firstPositive ⟨40265318, 41104180⟩ ⟨738840364, 740830479⟩))
    (.splitTheta 742944973 (.covered .firstPositive ⟨40265318, 41104180⟩ ⟨740830478, 743069356⟩)
    (.splitTheta 745556997 (.covered .firstPositive ⟨40265318, 41104180⟩ ⟨743069355, 745681380⟩)
    (.covered .firstPositive ⟨40265318, 41104180⟩ ⟨745681379, 747547111⟩))))) (.splitTheta
    742944973 (.splitTheta 739711039 (.splitTheta 737099015 (.covered .firstNegative ⟨43620761,
    44459623⟩ ⟨735606430, 737223398⟩) (.splitTheta 738467218 (.covered .firstNegative ⟨43620761,
    44459623⟩ ⟨737223397, 738591601⟩) (.covered .firstNegative ⟨43620761, 44459623⟩ ⟨738591600,
    739835422⟩))) (.splitTheta 741576770 (.splitTheta 740706096 (.covered .firstNegative
    ⟨43620761, 44459623⟩ ⟨739835421, 740830479⟩) (.covered .firstNegative ⟨43620761, 44459623⟩
    ⟨740830478, 741701153⟩)) (.splitTheta 742323063 (.covered .firstNegative ⟨43620761,
    44459623⟩ ⟨741701152, 742447446⟩) (.splitPhi 41104179 .empty (.covered .firstNegative
    ⟨43620761, 44459623⟩ ⟨742447445, 743069356⟩))))) (.splitTheta 744935087 (.splitPhi 41104179
    (.splitTheta 743940030 .empty (.splitTheta 744561940 (.splitTheta 744188794 .empty (.covered
    .firstPositive ⟨41104179, 41943041⟩ ⟨744313176, 744686323⟩)) (.covered .firstPositive
    ⟨41104179, 41943041⟩ ⟨744686322, 745059470⟩))) (.splitTheta 744064412 (.splitTheta 743566884
    (.covered .firstNegative ⟨43620761, 44459623⟩ ⟨743069355, 743691267⟩) (.covered
    .firstNegative ⟨43620761, 44459623⟩ ⟨743691266, 744188795⟩)) (.splitTheta 744561940
    (.covered .firstNegative ⟨43620761, 44459623⟩ ⟨744188794, 744686323⟩) (.covered
    .firstNegative ⟨43620761, 44459623⟩ ⟨744686322, 745059470⟩)))) (.splitTheta 745930143
    (.splitPhi 41104179 (.splitTheta 745432615 (.covered .firstPositive ⟨41104179, 41943041⟩
    ⟨745059469, 745556998⟩) (.covered .firstPositive ⟨41104179, 41943041⟩ ⟨745556997,
    746054526⟩)) (.splitTheta 745432615 (.splitTheta 745308233 (.covered .firstNegative
    ⟨43620761, 44459623⟩ ⟨745059469, 745432616⟩) .empty) .empty)) (.splitTheta 746552054
    (.splitPhi 41104179 (.covered .firstPositive ⟨41104179, 41943041⟩ ⟨746054525, 746676437⟩)
    .empty) (.splitPhi 41104179 (.splitTheta 747298346 (.covered .firstPositive ⟨41104179,
    41943041⟩ ⟨746676436, 747422729⟩) .empty) .empty)))))) (.splitPhi 40265318 (.splitPhi
    36909875 (.splitPhi 26843545 (.splitPhi 13421772 (.splitPhi 0 .empty (.covered
    .firstPositive ⟨13421772, 26843546⟩ ⟨803270285, 819191192⟩)) (.covered .firstPositive
    ⟨26843545, 33554433⟩ ⟨803270285, 819191192⟩)) (.splitTheta 808245568 (.splitPhi 33554432
    (.covered .firstPositive ⟨33554432, 36909876⟩ ⟨803270285, 808743097⟩) (.covered
    .firstPositive ⟨36909875, 40265319⟩ ⟨803270285, 808743097⟩)) .empty)) (.splitTheta 806255455
    (.covered .firstPositive ⟨40265318, 41943041⟩ ⟨800285115, 806504220⟩) (.splitTheta 813469616
    (.covered .firstPositive ⟨40265318, 41943041⟩ ⟨806504219, 813718381⟩) (.covered
    .firstPositive ⟨40265318, 41943041⟩ ⟨813718380, 817698607⟩)))) (.splitPhi 41943040
    (.splitTheta 807748040 (.splitTheta 804016577 (.splitTheta 802523992 (.splitTheta 801280171
    (.covered .firstPositive ⟨41943040, 43620762⟩ ⟨800285115, 801528936⟩) (.covered
    .firstPositive ⟨41943040, 43620762⟩ ⟨801528935, 802772757⟩)) (.covered .firstPositive
    ⟨41943040, 43620762⟩ ⟨802772756, 804265342⟩)) (.splitTheta 805757926 (.covered
    .firstPositive ⟨41943040, 43620762⟩ ⟨804265341, 806006691⟩) (.covered .firstPositive
    ⟨41943040, 43620762⟩ ⟨806006690, 807996805⟩))) (.splitTheta 812474559 (.splitTheta 809986917
    (.covered .firstPositive ⟨41943040, 43620762⟩ ⟨807996804, 810235682⟩) (.covered
    .firstPositive ⟨41943040, 43620762⟩ ⟨810235681, 812723324⟩)) (.splitTheta 815210965
    (.covered .firstPositive ⟨41943040, 43620762⟩ ⟨812723323, 815459730⟩) (.covered
    .firstPositive ⟨41943040, 43620762⟩ ⟨815459729, 817201079⟩)))) (.splitTheta 807499275
    (.splitTheta 803394667 (.splitTheta 801528935 (.covered .secondNegative ⟨43620761, 44459623⟩
    ⟨799787586, 801653318⟩) (.covered .secondNegative ⟨43620761, 44459623⟩ ⟨801653317,
    803519050⟩)) (.splitTheta 805384780 (.covered .secondNegative ⟨43620761, 44459623⟩
    ⟨803519049, 805509163⟩) (.covered .secondNegative ⟨43620761, 44459623⟩ ⟨805509162,
    807623659⟩))) (.splitTheta 811977031 (.splitTheta 809738153 (.covered .secondNegative
    ⟨43620761, 44459623⟩ ⟨807623658, 809862536⟩) (.covered .secondNegative ⟨43620761, 44459623⟩
    ⟨809862535, 812101414⟩)) (.splitTheta 814464672 (.splitTheta 814340290 (.covered
    .secondNegative ⟨43620761, 44459623⟩ ⟨812101413, 814464673⟩) .empty) .empty)))))) (.splitPhi
    45298483 (.splitPhi 44459622 (.splitTheta 803643431 (.splitTheta 742447445 (.splitTheta
    739213511 (.covered .firstNegative ⟨44459622, 45298484⟩ ⟨735606430, 739337894⟩) (.covered
    .firstNegative ⟨44459622, 45298484⟩ ⟨739337893, 742571828⟩)) (.splitTheta 746427672
    (.splitTheta 745308233 (.covered .firstNegative ⟨44459622, 45298484⟩ ⟨742571827, 745432616⟩)
    (.covered .firstNegative ⟨44459622, 45298484⟩ ⟨745432615, 746552055⟩)) (.splitTheta
    801653317 (.covered .secondNegative ⟨44459622, 45298484⟩ ⟨799787586, 801777701⟩) (.covered
    .secondNegative ⟨44459622, 45298484⟩ ⟨801777700, 803767814⟩)))) (.splitTheta 810360063
    (.splitTheta 807996804 (.splitTheta 805757926 (.covered .secondNegative ⟨44459622, 45298484⟩
    ⟨803767813, 805882309⟩) (.covered .secondNegative ⟨44459622, 45298484⟩ ⟨805882308,
    808121187⟩)) (.covered .secondNegative ⟨44459622, 45298484⟩ ⟨808121186, 810484447⟩))
    (.splitTheta 814340290 (.splitTheta 812350177 (.splitTheta 812101413 (.covered
    .secondNegative ⟨44459622, 45298484⟩ ⟨810484446, 812225796⟩) .empty) (.splitTheta 812847705
    .empty (.covered .secondNegative ⟨44459622, 45298484⟩ ⟨812972087, 814464673⟩))) .empty)))
    (.splitTheta 803519049 (.splitTheta 745805761 (.splitTheta 739337893 (.covered
    .firstNegative ⟨45298483, 46976205⟩ ⟨735606430, 739586658⟩) (.splitTheta 742820591 (.covered
    .firstNegative ⟨45298483, 46976205⟩ ⟨739586657, 743069356⟩) (.covered .firstNegative
    ⟨45298483, 46976205⟩ ⟨743069355, 746054526⟩))) (.splitTheta 801404553 (.splitTheta 746303290
    .empty (.covered .secondNegative ⟨45298483, 46137345⟩ ⟨799538822, 801528936⟩)) (.covered
    .secondNegative ⟨45298483, 46137345⟩ ⟨801528935, 803643432⟩))) (.splitTheta 809986917
    (.splitTheta 805757926 (.covered .secondNegative ⟨45298483, 46137345⟩ ⟨803643431,
    805882309⟩) (.splitTheta 808121186 (.covered .secondNegative ⟨45298483, 46137345⟩
    ⟨805882308, 808245569⟩) (.covered .secondNegative ⟨45298483, 46137345⟩ ⟨808245568,
    810111300⟩))) .empty))) (.splitPhi 46976204 (.splitTheta 805757926 (.splitPhi 46137344
    (.splitTheta 803519049 (.splitTheta 801280171 (.covered .secondNegative ⟨46137344, 46976205⟩
    ⟨799290058, 801404554⟩) (.covered .secondNegative ⟨46137344, 46976205⟩ ⟨801404553,
    803643432⟩)) (.covered .secondNegative ⟨46137344, 46976205⟩ ⟨803643431, 805882309⟩))
    (.splitTheta 801280171 (.splitTheta 743566884 (.splitTheta 739586657 (.covered
    .firstNegative ⟨46976204, 50331649⟩ ⟨735606430, 740084186⟩) (.covered .firstNegative
    ⟨46976204, 50331649⟩ ⟨740084185, 744064413⟩)) (.splitTheta 799787586 (.splitTheta 745059469
    (.covered .firstNegative ⟨46976204, 50331649⟩ ⟨744064412, 745556998⟩) .empty) .empty))
    (.splitTheta 803892195 .empty (.splitTheta 805633544 (.covered .firstNegative ⟨46976204,
    47815066⟩ ⟨804016577, 805757927⟩) .empty)))) (.splitPhi 46137344 (.splitTheta 808618714
    (.splitTheta 807872422 (.covered .secondNegative ⟨46137344, 46976205⟩ ⟨805882308,
    807996805⟩) .empty) (.splitTheta 810733210 (.splitTheta 809986917 (.covered .secondNegative
    ⟨46137344, 46976205⟩ ⟨808743096, 810111300⟩) .empty) (.splitTheta 811728266 .empty
    (.splitTheta 812101413 .empty (.covered .secondNegative ⟨46137344, 46976205⟩ ⟨812225795,
    812972088⟩))))) .empty)) (.splitPhi 48653926 (.splitPhi 47815065 (.splitTheta 805757926
    (.splitTheta 803892195 .empty (.splitTheta 805633544 (.covered .firstNegative ⟨47815065,
    48653927⟩ ⟨804016577, 805757927⟩) .empty)) (.splitTheta 807126129 .empty (.splitTheta
    807872422 .empty (.covered .firstNegative ⟨47815065, 48653927⟩ ⟨807996804, 808743097⟩))))
    (.splitTheta 808494332 (.splitTheta 804016577 (.covered .firstNegative ⟨48653926, 50331649⟩
    ⟨799290058, 804265342⟩) (.covered .firstNegative ⟨48653926, 50331649⟩ ⟨804265341,
    808743097⟩)) (.splitTheta 812474559 (.covered .firstNegative ⟨48653926, 50331649⟩
    ⟨808743096, 812723324⟩) (.splitTheta 815957257 (.covered .firstNegative ⟨48653926, 50331649⟩
    ⟨812723323, 816206022⟩) (.covered .firstNegative ⟨48653926, 50331649⟩ ⟨816206021,
    817201079⟩))))) (.splitPhi 50331648 (.splitTheta 804265341 (.splitTheta 745059469 (.covered
    .firstNegative ⟨50331648, 53687092⟩ ⟨735606430, 745556998⟩) (.covered .firstNegative
    ⟨50331648, 53687092⟩ ⟨799290058, 804762871⟩)) (.splitTheta 809240625 (.covered
    .firstNegative ⟨50331648, 53687092⟩ ⟨804762870, 809738154⟩) (.splitTheta 813718380 (.covered
    .firstNegative ⟨50331648, 53687092⟩ ⟨809738153, 814215909⟩) (.covered .firstNegative
    ⟨50331648, 53687092⟩ ⟨814215908, 817201079⟩)))) (.splitPhi 53687091 (.splitTheta 801280171
    (.covered .firstNegative ⟨53687091, 60397978⟩ ⟨795309831, 802275229⟩) (.splitTheta 807250511
    (.covered .firstNegative ⟨53687091, 60397978⟩ ⟨802275228, 808245569⟩) (.covered
    .firstNegative ⟨53687091, 60397978⟩ ⟨808245568, 811230739⟩))) (.splitPhi 60397977 (.covered
    .firstNegative ⟨60397977, 67108865⟩ ⟨795309831, 811230739⟩) (.splitPhi 67108864 (.covered
    .firstNegative ⟨67108864, 80530637⟩ ⟨795309831, 811230739⟩) (.covered .firstNegative
    ⟨80530636, 107374183⟩ ⟨795309831, 811230739⟩))))))))

/-- The kernel verifies the selected residual endpoint for every rectangle. -/
theorem coverChecked : cover.check = true := by
  gerver_kernel_decide

end GerverSofa.PartE.ReplayData.Bundle010

namespace GerverSofa.PartE.ReplayData.Bundle011

/-- Verified rectangles indexed by the lower endpoints of the subdivision cells. -/
def cover : RectangleCover :=
  .splitPhi 42126540 (.splitPhi 41943040 (.splitTheta 519949663 (.splitPhi 20132659 (.splitTheta
    451384872 (.splitTheta 342823954 (.splitTheta 251404232 .empty (.splitPhi 0 .empty
    (.splitTheta 297114093 .empty (.covered .secondPositive ⟨13421772, 26843546⟩ ⟨308541558,
    354251420⟩)))) .empty) (.splitPhi 6710886 (.splitPhi 0 .empty (.splitTheta 474239803 .empty
    (.splitTheta 497094733 (.covered .secondPositive ⟨6710886, 13421773⟩ ⟨479953535, 502808466⟩)
    .empty))) (.splitPhi 13421772 (.splitTheta 491381000 (.splitTheta 468526070 .empty
    (.splitTheta 474239803 .empty (.covered .secondPositive ⟨13421772, 20132660⟩ ⟨479953535,
    497094734⟩))) (.splitTheta 508522198 (.covered .secondPositive ⟨13421772, 20132660⟩
    ⟨497094733, 514235932⟩) .empty)) (.splitTheta 479953535 (.splitTheta 462812337 .empty
    (.covered .secondPositive ⟨20132659, 26843546⟩ ⟨468526070, 485667269⟩)) (.splitTheta
    497094733 (.covered .secondPositive ⟨20132659, 26843546⟩ ⟨485667268, 502808466⟩) .empty)))))
    (.splitTheta 428529942 (.splitPhi 26843545 (.splitTheta 297114093 (.splitTheta 205694372
    (.splitTheta 137129581 (.covered .secondPositive ⟨26843545, 53687092⟩ ⟨91419721, 159984512⟩)
    .empty) .empty) (.splitTheta 365678884 (.splitTheta 331396488 (.covered .secondPositive
    ⟨26843545, 40265319⟩ ⟨308541558, 342823955⟩) .empty) .empty)) (.splitTheta 354251419
    (.splitTheta 274259163 .empty (.splitTheta 319969023 (.covered .firstNegative ⟨40265318,
    53687092⟩ ⟨285686628, 331396489⟩) (.covered .firstNegative ⟨40265318, 53687092⟩ ⟨331396488,
    365678885⟩))) .empty)) (.splitTheta 479953535 (.splitPhi 26843545 (.splitTheta 462812337
    (.splitTheta 439957407 .empty (.covered .secondPositive ⟨26843545, 33554433⟩ ⟨445671140,
    468526071⟩)) (.covered .secondPositive ⟨26843545, 33554433⟩ ⟨468526070, 485667269⟩))
    (.splitTheta 457098605 (.splitPhi 33554432 (.splitTheta 439957407 .empty (.covered
    .secondPositive ⟨33554432, 40265319⟩ ⟨445671140, 462812338⟩)) .empty) (.splitPhi 33554432
    (.splitTheta 474239803 (.covered .secondPositive ⟨33554432, 40265319⟩ ⟨462812337,
    479953536⟩) .empty) .empty))) (.splitTheta 497094733 .empty (.splitPhi 26843545 .empty
    (.splitPhi 33554432 .empty (.splitTheta 502808465 .empty (.covered .firstNegative ⟨40265318,
    46976205⟩ ⟨508522198, 525663397⟩)))))))) (.splitPhi 41523609 (.splitPhi 40265318
    (.splitTheta 539947727 .empty (.splitPhi 33554432 (.splitPhi 26843545 (.splitTheta 545661460
    .empty (.covered .firstPositive ⟨26843545, 33554433⟩ ⟨855013232, 858993460⟩)) (.splitTheta
    545661460 .empty (.covered .firstPositive ⟨33554432, 40265319⟩ ⟨855013232, 858993460⟩)))
    (.splitTheta 545661460 .empty (.splitTheta 857998402 (.covered .firstPositive ⟨40265318,
    43620762⟩ ⟨855013232, 858495931⟩) .empty)))) (.splitPhi 41104179 (.splitTheta 733865081
    (.covered .firstPositive ⟨41104179, 41523610⟩ ⟨733118789, 733927273⟩) (.covered
    .firstPositive ⟨41104179, 41523610⟩ ⟨733927272, 734113846⟩)) (.splitTheta 733802890
    (.covered .firstPositive ⟨41523609, 41733325⟩ ⟨733118789, 733833987⟩) (.covered
    .firstPositive ⟨41523609, 41733325⟩ ⟨733833986, 734113846⟩)))) (.splitPhi 41733324
    (.splitTheta 733585221 (.splitTheta 733305362 (.splitTheta 733180980 (.covered
    .firstPositive ⟨41733324, 41943041⟩ ⟨733118789, 733212076⟩) (.covered .firstPositive
    ⟨41733324, 41943041⟩ ⟨733212075, 733336458⟩)) (.splitTheta 733429744 (.covered
    .firstPositive ⟨41733324, 41943041⟩ ⟨733336457, 733460840⟩) (.covered .firstPositive
    ⟨41733324, 41943041⟩ ⟨733460839, 733616318⟩))) (.splitTheta 733771795 (.covered
    .firstPositive ⟨41733324, 41943041⟩ ⟨733616317, 733802891⟩) (.splitTheta 733989463 (.covered
    .firstPositive ⟨41733324, 41943041⟩ ⟨733802890, 734020560⟩) (.covered .firstPositive
    ⟨41733324, 41943041⟩ ⟨734020559, 734113846⟩)))) (.splitTheta 733289814 (.splitTheta
    733118789 (.splitTheta 733041050 .empty (.splitTheta 733072145 .empty (.covered
    .firstPositive ⟨41943040, 42047898⟩ ⟨733087693, 733134337⟩))) (.splitTheta 733227623
    (.splitTheta 733165432 (.covered .firstPositive ⟨41943040, 42047898⟩ ⟨733134336, 733180981⟩)
    (.covered .firstPositive ⟨41943040, 42047898⟩ ⟨733180980, 733243172⟩)) (.covered
    .firstPositive ⟨41943040, 42047898⟩ ⟨733243171, 733305363⟩))) (.splitTheta 733460839
    (.splitTheta 733367553 (.covered .firstPositive ⟨41943040, 42047898⟩ ⟨733305362, 733383101⟩)
    (.covered .firstPositive ⟨41943040, 42047898⟩ ⟨733383100, 733476388⟩)) (.splitTheta
    733569674 (.covered .firstPositive ⟨41943040, 42047898⟩ ⟨733476387, 733585222⟩) .empty))))))
    (.splitPhi 42100326 (.splitTheta 733293701 (.splitTheta 733142110 (.splitTheta 733060484
    (.splitTheta 733025502 (.splitPhi 42074112 .empty (.covered .secondNegative ⟨42100326,
    42126541⟩ ⟨732994406, 733029390⟩)) (.splitPhi 42047897 .empty (.covered .secondNegative
    ⟨42100326, 42126541⟩ ⟨733029389, 733064372⟩))) (.splitTheta 733099354 (.splitPhi 42047897
    .empty (.covered .secondNegative ⟨42100326, 42126541⟩ ⟨733064371, 733103242⟩)) (.splitPhi
    42047897 (.splitTheta 733118789 (.covered .firstPositive ⟨42047897, 42100327⟩ ⟨733103241,
    733126563⟩) (.covered .firstPositive ⟨42047897, 42100327⟩ ⟨733126562, 733149885⟩)) (.covered
    .secondNegative ⟨42100326, 42126541⟩ ⟨733103241, 733145998⟩)))) (.splitPhi 42047897
    (.splitTheta 733204301 (.splitTheta 733173206 (.covered .firstPositive ⟨42047897, 42100327⟩
    ⟨733149884, 733180981⟩) (.covered .firstPositive ⟨42047897, 42100327⟩ ⟨733180980,
    733212076⟩)) (.splitTheta 733243171 (.covered .firstPositive ⟨42047897, 42100327⟩
    ⟨733212075, 733250946⟩) (.covered .firstPositive ⟨42047897, 42100327⟩ ⟨733250945,
    733297589⟩))) (.splitTheta 733235397 (.splitTheta 733188753 (.covered .secondNegative
    ⟨42100326, 42126541⟩ ⟨733145997, 733192641⟩) (.covered .secondNegative ⟨42100326, 42126541⟩
    ⟨733192640, 733239285⟩)) (.splitTheta 733285927 (.covered .secondNegative ⟨42100326,
    42126541⟩ ⟨733239284, 733289815⟩) (.covered .secondNegative ⟨42100326, 42126541⟩ ⟨733289814,
    733344232⟩))))) (.splitPhi 42047897 (.splitTheta 733476387 (.splitTheta 733406422
    (.splitTheta 733344231 (.covered .firstPositive ⟨42047897, 42100327⟩ ⟨733297588, 733352006⟩)
    (.covered .firstPositive ⟨42047897, 42100327⟩ ⟨733352005, 733414197⟩)) (.covered
    .firstPositive ⟨42047897, 42100327⟩ ⟨733414196, 733484162⟩)) (.splitTheta 733554126
    (.covered .firstPositive ⟨42047897, 42100327⟩ ⟨733484161, 733561901⟩) (.covered
    .firstPositive ⟨42047897, 42100327⟩ ⟨733561900, 733616318⟩))) (.splitTheta 733460839
    (.splitTheta 733398648 (.splitTheta 733340344 (.covered .secondNegative ⟨42100326, 42126541⟩
    ⟨733289814, 733344232⟩) (.covered .secondNegative ⟨42100326, 42126541⟩ ⟨733344231,
    733402536⟩)) (.covered .secondNegative ⟨42100326, 42126541⟩ ⟨733402535, 733464727⟩))
    (.splitTheta 733530804 (.covered .secondNegative ⟨42100326, 42126541⟩ ⟨733464726,
    733534692⟩) (.splitTheta 733596882 (.covered .firstPositive ⟨42100326, 42126541⟩ ⟨733534691,
    733600770⟩) .empty))))) (.splitTheta 733324796 (.splitTheta 733161545 (.splitTheta 733072145
    (.splitTheta 733029389 (.covered .secondNegative ⟨42126540, 42152756⟩ ⟨732994406,
    733033277⟩) (.covered .secondNegative ⟨42126540, 42152756⟩ ⟨733033276, 733076033⟩))
    (.splitTheta 733114902 (.covered .secondNegative ⟨42126540, 42152756⟩ ⟨733076032,
    733118790⟩) (.covered .secondNegative ⟨42126540, 42152756⟩ ⟨733118789, 733165433⟩)))
    (.splitTheta 733266492 (.splitTheta 733212075 (.covered .secondNegative ⟨42126540, 42152756⟩
    ⟨733165432, 733215963⟩) (.covered .secondNegative ⟨42126540, 42152756⟩ ⟨733215962,
    733270380⟩)) (.covered .secondNegative ⟨42126540, 42152756⟩ ⟨733270379, 733328684⟩)))
    (.splitTheta 733453065 (.splitTheta 733386987 (.covered .secondNegative ⟨42126540, 42152756⟩
    ⟨733328683, 733390875⟩) (.covered .secondNegative ⟨42126540, 42152756⟩ ⟨733390874,
    733456953⟩)) (.splitTheta 733526917 (.covered .secondNegative ⟨42126540, 42152756⟩
    ⟨733456952, 733530805⟩) (.splitTheta 733596882 (.covered .secondNegative ⟨42126540,
    42152756⟩ ⟨733530804, 733600770⟩) .empty)))))) (.splitPhi 42231398 (.splitPhi 42152755
    (.splitTheta 733305362 (.splitTheta 733130449 (.splitTheta 733079919 (.splitTheta 733033276
    (.covered .secondNegative ⟨42152755, 42178970⟩ ⟨732994406, 733037164⟩) (.covered
    .secondNegative ⟨42152755, 42178970⟩ ⟨733037163, 733083807⟩)) (.covered .secondNegative
    ⟨42152755, 42178970⟩ ⟨733083806, 733134337⟩)) (.splitTheta 733243171 (.splitTheta 733184867
    (.covered .secondNegative ⟨42152755, 42178970⟩ ⟨733134336, 733188754⟩) (.covered
    .secondNegative ⟨42152755, 42178970⟩ ⟨733188753, 733247059⟩)) (.covered .secondNegative
    ⟨42152755, 42178970⟩ ⟨733247058, 733309250⟩))) (.splitTheta 733441405 (.splitTheta 733371440
    (.covered .secondNegative ⟨42152755, 42178970⟩ ⟨733309249, 733375328⟩) (.covered
    .secondNegative ⟨42152755, 42178970⟩ ⟨733375327, 733445293⟩)) (.splitTheta 733503596
    (.splitTheta 733484161 (.covered .secondNegative ⟨42152755, 42178970⟩ ⟨733445292,
    733488049⟩) .empty) .empty))) (.splitPhi 42178969 (.splitTheta 733262605 (.splitTheta
    733142110 (.splitTheta 733087693 (.splitTheta 733037163 (.covered .secondNegative ⟨42178969,
    42205185⟩ ⟨732994406, 733041051⟩) (.covered .secondNegative ⟨42178969, 42205185⟩ ⟨733041050,
    733091581⟩)) (.covered .secondNegative ⟨42178969, 42205185⟩ ⟨733091580, 733145998⟩))
    (.splitTheta 733200414 (.covered .secondNegative ⟨42178969, 42205185⟩ ⟨733145997,
    733204302⟩) (.covered .secondNegative ⟨42178969, 42205185⟩ ⟨733204301, 733266493⟩)))
    (.splitTheta 733398648 (.splitTheta 733328683 (.covered .secondNegative ⟨42178969, 42205185⟩
    ⟨733266492, 733332571⟩) (.covered .secondNegative ⟨42178969, 42205185⟩ ⟨733332570,
    733402536⟩)) (.splitTheta 733476387 (.covered .secondNegative ⟨42178969, 42205185⟩
    ⟨733402535, 733480275⟩) .empty))) (.splitTheta 733367553 (.splitTheta 733282040 (.splitTheta
    733157658 (.splitTheta 733056598 (.splitTheta 733025502 (.covered .firstNegative ⟨42205184,
    42257613⟩ ⟨732994406, 733033277⟩) (.covered .firstNegative ⟨42205184, 42257613⟩ ⟨733033276,
    733064372⟩)) (.splitTheta 733111015 (.splitTheta 733087693 (.covered .firstNegative
    ⟨42205184, 42257613⟩ ⟨733064371, 733095468⟩) (.covered .firstNegative ⟨42205184, 42257613⟩
    ⟨733095467, 733118790⟩)) (.splitTheta 733134336 (.covered .firstNegative ⟨42205184,
    42257613⟩ ⟨733118789, 733142111⟩) (.covered .firstNegative ⟨42205184, 42257613⟩ ⟨733142110,
    733165433⟩)))) .empty) (.splitPhi 42205184 (.splitTheta 733355892 (.covered .secondNegative
    ⟨42205184, 42231399⟩ ⟨733285927, 733359780⟩) (.covered .firstNegative ⟨42205184, 42231399⟩
    ⟨733359779, 733371441⟩)) (.covered .firstNegative ⟨42231398, 42257613⟩ ⟨733285927,
    733371441⟩))) .empty))) (.splitPhi 46976204 (.splitPhi 42362470 (.splitTheta 733429744
    (.splitTheta 733243171 (.splitPhi 42257612 (.splitTheta 733087693 (.splitTheta 733041050
    (.covered .firstNegative ⟨42257612, 42362471⟩ ⟨732994406, 733056599⟩) (.covered
    .firstNegative ⟨42257612, 42362471⟩ ⟨733056598, 733103242⟩)) (.splitTheta 733180980
    (.splitTheta 733134336 (.covered .firstNegative ⟨42257612, 42362471⟩ ⟨733103241, 733149885⟩)
    (.covered .firstNegative ⟨42257612, 42362471⟩ ⟨733149884, 733196528⟩)) .empty)) (.splitTheta
    733056598 (.covered .firstNegative ⟨42362470, 42572186⟩ ⟨732994406, 733087694⟩) (.splitTheta
    733149884 (.covered .firstNegative ⟨42362470, 42572186⟩ ⟨733087693, 733180981⟩) (.covered
    .firstNegative ⟨42362470, 42572186⟩ ⟨733180980, 733274267⟩)))) .empty) (.splitPhi 42257612
    (.splitTheta 733546352 (.splitTheta 733437518 .empty (.covered .firstNegative ⟨42257612,
    42310042⟩ ⟨733445292, 733554127⟩)) (.covered .firstNegative ⟨42257612, 42310042⟩ ⟨733554126,
    733616318⟩)) (.splitPhi 42310041 (.splitTheta 733437518 .empty (.covered .firstNegative
    ⟨42310041, 42362471⟩ ⟨733445292, 733616318⟩)) .empty))) (.splitTheta 733585221 (.splitPhi
    42781900 (.splitPhi 42572185 (.covered .firstNegative ⟨42572185, 42781901⟩ ⟨732994406,
    733616318⟩) (.covered .firstNegative ⟨42781900, 43201332⟩ ⟨732870024, 733616318⟩))
    (.splitPhi 43201331 (.covered .firstNegative ⟨43201331, 43620762⟩ ⟨732870024, 733616318⟩)
    (.splitTheta 502808465 .empty (.splitTheta 531377128 (.covered .firstNegative ⟨46976204,
    53687092⟩ ⟨508522198, 537090862⟩) .empty)))) (.splitPhi 45298483 (.splitPhi 43620761
    (.splitTheta 857003345 (.covered .firstPositive ⟨43620761, 45298484⟩ ⟨855013232, 857252111⟩)
    (.covered .firstPositive ⟨43620761, 45298484⟩ ⟨857252110, 858993460⟩)) (.splitTheta
    856505817 (.covered .secondNegative ⟨45298483, 46976205⟩ ⟨855013232, 856754582⟩)
    (.splitTheta 858247166 (.covered .secondNegative ⟨45298483, 46976205⟩ ⟨856754581,
    858495931⟩) .empty))) (.splitTheta 856257053 (.covered .secondNegative ⟨46976204, 48653927⟩
    ⟨854764468, 856505818⟩) (.splitTheta 857998402 (.covered .secondNegative ⟨46976204,
    48653927⟩ ⟨856505817, 858247167⟩) (.covered .secondNegative ⟨46976204, 48653927⟩ ⟨858247166,
    858993460⟩)))))) (.splitPhi 60397977 (.splitPhi 52009369 (.splitTheta 856257053 (.splitPhi
    50331648 (.splitPhi 48653926 (.covered .secondNegative ⟨48653926, 50331649⟩ ⟨854515704,
    856505818⟩) .empty) .empty) (.splitPhi 48653926 (.splitTheta 858247166 (.covered
    .secondNegative ⟨48653926, 50331649⟩ ⟨856505817, 858495931⟩) .empty) (.splitPhi 50331648
    (.covered .firstNegative ⟨50331648, 52009370⟩ ⟨856505817, 858993460⟩) (.covered
    .firstNegative ⟨52009369, 53687092⟩ ⟨856505817, 858993460⟩)))) (.splitTheta 537090861
    (.splitTheta 319969023 (.splitTheta 159984511 (.splitTheta 91419721 .empty (.covered
    .firstNegative ⟨53687091, 80530637⟩ ⟨114274651, 182839443⟩)) .empty) (.splitTheta 457098605
    .empty (.splitTheta 491381000 .empty (.splitTheta 525663396 (.covered .firstNegative
    ⟨53687091, 67108865⟩ ⟨502808465, 537090862⟩) .empty)))) (.splitPhi 53687091 .empty (.covered
    .firstNegative ⟨60397977, 67108865⟩ ⟨843072552, 858993460⟩)))) (.splitPhi 107374182
    (.splitTheta 411388744 (.splitTheta 205694372 (.splitPhi 80530636 (.splitTheta 91419721
    .empty (.covered .firstNegative ⟨80530636, 107374183⟩ ⟨114274651, 228549303⟩)) .empty)
    (.splitTheta 319969023 (.splitPhi 80530636 (.covered .firstNegative ⟨80530636, 107374183⟩
    ⟨228549302, 342823955⟩) .empty) (.splitPhi 80530636 (.covered .firstNegative ⟨80530636,
    107374183⟩ ⟨342823954, 434243676⟩) .empty))) (.splitTheta 537090861 (.splitTheta 479953535
    (.splitPhi 67108864 .empty (.covered .firstNegative ⟨80530636, 107374183⟩ ⟨434243675,
    502808466⟩)) (.splitPhi 67108864 (.splitTheta 491381000 .empty (.covered .firstNegative
    ⟨67108864, 80530637⟩ ⟨502808465, 548518327⟩)) .empty)) (.splitPhi 67108864 (.covered
    .firstNegative ⟨67108864, 80530637⟩ ⟨843072552, 858993460⟩) (.splitPhi 80530636 (.covered
    .firstNegative ⟨80530636, 107374183⟩ ⟨843072552, 858993460⟩) .empty)))) (.splitPhi 429496729
    (.splitPhi 214748364 (.splitTheta 365678884 (.splitPhi 161061273 (.splitTheta 274259163
    (.covered .firstNegative ⟨161061273, 214748365⟩ ⟨137129581, 319969024⟩) .empty) .empty)
    (.splitPhi 161061273 (.covered .firstNegative ⟨161061273, 214748365⟩ ⟨827151645, 858993460⟩)
    (.splitTheta 827151645 (.covered .firstNegative ⟨214748364, 322122548⟩ ⟨795309831,
    843072553⟩) .empty))) (.splitPhi 322122547 (.splitTheta 274259163 .empty (.covered
    .firstNegative ⟨322122547, 429496730⟩ ⟨795309831, 858993460⟩)) (.covered .firstNegative
    ⟨429496729, 536870913⟩ ⟨731626204, 858993460⟩))) (.splitPhi 536870912 (.covered
    .firstNegative ⟨536870912, 644245095⟩ ⟨731626204, 858993460⟩) (.splitPhi 644245094 (.covered
    .firstNegative ⟨644245094, 751619277⟩ ⟨731626204, 858993460⟩) (.covered .firstNegative
    ⟨751619276, 858993460⟩ ⟨747547110, 858993460⟩))))))))

/-- The kernel verifies the selected residual endpoint for every rectangle. -/
theorem coverChecked : cover.check = true := by
  gerver_kernel_decide

end GerverSofa.PartE.ReplayData.Bundle011

namespace GerverSofa.PartE.ReplayData.Bundle012

/-- Verified rectangles indexed by the lower endpoints of the subdivision cells. -/
def cover : RectangleCover :=
  .splitPhi 42080665 (.splitPhi 42021683 (.splitPhi 41523609 (.splitTheta 698503806 (.splitPhi
    33554432 (.splitPhi 30198988 (.splitPhi 26843545 (.splitPhi 20132659 .empty (.splitTheta
    688504774 (.covered .firstPositive ⟨26843545, 30198989⟩ ⟨674220442, 691361641⟩) .empty))
    (.splitTheta 682791041 .empty (.splitTheta 691361640 (.covered .firstPositive ⟨30198988,
    33554433⟩ ⟨685647908, 694218507⟩) .empty))) (.splitTheta 678505742 (.splitTheta 672792009
    (.splitTheta 668506710 (.covered .firstPositive ⟨33554432, 35232154⟩ ⟨665649844, 669935144⟩)
    (.covered .firstPositive ⟨33554432, 35232154⟩ ⟨669935143, 674220443⟩)) (.covered
    .firstPositive ⟨33554432, 35232154⟩ ⟨674220442, 679934176⟩)) (.splitTheta 685647908
    (.covered .firstPositive ⟨33554432, 35232154⟩ ⟨679934175, 687076342⟩) (.splitTheta 694218506
    (.covered .firstPositive ⟨33554432, 35232154⟩ ⟨687076341, 695646941⟩) .empty))))
    (.splitTheta 675648876 .empty (.splitTheta 687076341 .empty (.splitTheta 694218506
    (.splitTheta 689933207 .empty (.covered .firstPositive ⟨35232153, 36909876⟩ ⟨691361640,
    695646941⟩)) .empty)))) (.splitTheta 718501870 .empty (.splitPhi 36909875 (.splitPhi
    33554432 .empty (.splitTheta 722787169 (.covered .firstPositive ⟨36909875, 38587597⟩
    ⟨719930303, 724215603⟩) (.splitTheta 727072469 (.covered .firstPositive ⟨36909875, 38587597⟩
    ⟨724215602, 728500903⟩) .empty))) (.splitPhi 41104179 (.covered .firstPositive ⟨41104179,
    41523610⟩ ⟨732123732, 732621261⟩) (.covered .firstPositive ⟨41523609, 41733325⟩ ⟨732123732,
    732621261⟩))))) (.splitPhi 41838182 (.splitPhi 41733324 (.splitTheta 732481330 (.covered
    .firstPositive ⟨41733324, 41838183⟩ ⟨732123732, 732496879⟩) .empty) (.splitTheta 732310305
    (.covered .firstPositive ⟨41838182, 41943041⟩ ⟨732123732, 732325854⟩) (.splitTheta 732481330
    (.covered .firstPositive ⟨41838182, 41943041⟩ ⟨732325853, 732496879⟩) .empty))) (.splitPhi
    41943040 (.splitTheta 694218506 (.splitTheta 677077309 (.splitTheta 667078277 (.covered
    .firstNegative ⟨41943040, 43620762⟩ ⟨662792977, 668506711⟩) (.splitTheta 671363576 (.covered
    .firstNegative ⟨41943040, 43620762⟩ ⟨668506710, 672792010⟩) (.splitTheta 675648876 (.covered
    .firstNegative ⟨41943040, 43620762⟩ ⟨672792009, 677077310⟩) .empty))) .empty) (.splitTheta
    732147054 (.covered .firstPositive ⟨41943040, 41995469⟩ ⟨731999350, 732154828⟩) (.covered
    .firstPositive ⟨41943040, 41995469⟩ ⟨732154827, 732248115⟩))) (.splitTheta 732069315
    (.splitTheta 732014898 (.splitPhi 41995468 (.splitTheta 732011011 (.covered .firstPositive
    ⟨41995468, 42021684⟩ ⟨731999350, 732014899⟩) .empty) (.splitTheta 732011011 (.covered
    .firstPositive ⟨42021683, 42047898⟩ ⟨731999350, 732014899⟩) .empty)) .empty) (.splitTheta
    732162601 (.splitTheta 732115958 .empty (.splitTheta 732139280 .empty (.covered
    .firstPositive ⟨41995468, 42047898⟩ ⟨732147054, 732170376⟩))) (.splitTheta 732185923
    (.covered .firstPositive ⟨41995468, 42047898⟩ ⟨732170375, 732193698⟩) (.splitTheta 732217018
    (.covered .firstPositive ⟨41995468, 42047898⟩ ⟨732193697, 732224793⟩) (.covered
    .firstPositive ⟨41995468, 42047898⟩ ⟨732224792, 732248115⟩)))))))) (.splitPhi 42061004
    (.splitPhi 42047897 (.splitTheta 732090693 (.splitTheta 732053767 (.covered .firstPositive
    ⟨42047897, 42061005⟩ ⟨731999350, 732055711⟩) (.covered .firstPositive ⟨42047897, 42061005⟩
    ⟨732055710, 732092637⟩)) (.splitTheta 732162601 (.splitTheta 732119845 .empty (.splitTheta
    732139280 .empty (.splitTheta 732150940 .empty (.covered .firstPositive ⟨42047897, 42074113⟩
    ⟨732154827, 732166489⟩)))) (.splitTheta 732205358 (.splitTheta 732189810 (.splitTheta
    732174262 (.covered .firstPositive ⟨42047897, 42074113⟩ ⟨732166488, 732178150⟩) (.covered
    .firstPositive ⟨42047897, 42074113⟩ ⟨732178149, 732193698⟩)) (.covered .firstPositive
    ⟨42047897, 42074113⟩ ⟨732193697, 732209246⟩)) (.splitTheta 732224792 (.covered
    .firstPositive ⟨42047897, 42074113⟩ ⟨732209245, 732228680⟩) (.covered .firstPositive
    ⟨42047897, 42074113⟩ ⟨732228679, 732248115⟩))))) (.splitTheta 732057654 (.splitTheta
    732034332 (.splitTheta 732014898 (.covered .firstPositive ⟨42061004, 42074113⟩ ⟨731999350,
    732016842⟩) (.covered .firstPositive ⟨42061004, 42074113⟩ ⟨732016841, 732036277⟩)) (.covered
    .firstPositive ⟨42061004, 42074113⟩ ⟨732036276, 732059598⟩)) (.splitTheta 732084862
    (.covered .firstPositive ⟨42061004, 42074113⟩ ⟨732059597, 732086807⟩) (.splitTheta 732090693
    (.covered .firstPositive ⟨42061004, 42074113⟩ ⟨732086806, 732092637⟩) .empty))))
    (.splitTheta 732048908 (.splitPhi 42074112 (.splitTheta 732029474 (.splitTheta 732012954
    (.covered .firstPositive ⟨42074112, 42080666⟩ ⟨731999350, 732013927⟩) (.covered
    .firstPositive ⟨42074112, 42080666⟩ ⟨732013926, 732030446⟩)) (.covered .firstPositive
    ⟨42074112, 42080666⟩ ⟨732030445, 732049881⟩)) (.splitTheta 732030445 (.splitTheta 732013926
    (.covered .secondNegative ⟨42080665, 42087220⟩ ⟨731999350, 732014899⟩) (.covered
    .secondNegative ⟨42080665, 42087220⟩ ⟨732014898, 732031418⟩)) (.covered .secondNegative
    ⟨42080665, 42087220⟩ ⟨732031417, 732049881⟩))) (.splitTheta 732123732 (.splitTheta 732064456
    (.splitPhi 42074112 (.covered .firstPositive ⟨42074112, 42080666⟩ ⟨732049880, 732065429⟩)
    (.covered .secondNegative ⟨42080665, 42087220⟩ ⟨732049880, 732065429⟩)) .empty) (.splitTheta
    732185923 (.splitTheta 732156771 (.splitTheta 732139280 (.splitTheta 732131506 .empty
    (.splitTheta 732133449 .empty (.covered .secondNegative ⟨42074112, 42087220⟩ ⟨732135393,
    732141224⟩))) (.splitTheta 732145110 (.covered .secondNegative ⟨42074112, 42087220⟩
    ⟨732141223, 732147055⟩) (.splitTheta 732150940 (.covered .secondNegative ⟨42074112,
    42087220⟩ ⟨732147054, 732152885⟩) (.covered .secondNegative ⟨42074112, 42087220⟩ ⟨732152884,
    732158715⟩)))) (.splitTheta 732170375 (.splitTheta 732162601 (.covered .secondNegative
    ⟨42074112, 42087220⟩ ⟨732158714, 732164546⟩) (.covered .secondNegative ⟨42074112, 42087220⟩
    ⟨732164545, 732172320⟩)) (.splitTheta 732178149 (.covered .secondNegative ⟨42074112,
    42087220⟩ ⟨732172319, 732180094⟩) (.covered .firstPositive ⟨42074112, 42087220⟩ ⟨732180093,
    732187867⟩)))) (.splitTheta 732217018 (.splitTheta 732205358 (.splitTheta 732195640
    (.covered .firstPositive ⟨42074112, 42087220⟩ ⟨732187866, 732197585⟩) (.covered
    .firstPositive ⟨42074112, 42087220⟩ ⟨732197584, 732207302⟩)) (.covered .firstPositive
    ⟨42074112, 42087220⟩ ⟨732207301, 732218963⟩)) (.splitTheta 732230623 (.covered
    .firstPositive ⟨42074112, 42087220⟩ ⟨732218962, 732232567⟩) (.covered .firstPositive
    ⟨42074112, 42087220⟩ ⟨732232566, 732248115⟩)))))))) (.splitPhi 42113433 (.splitTheta
    732086806 (.splitPhi 42093772 (.splitPhi 42087219 (.splitTheta 732032389 (.splitTheta
    732014898 (.covered .secondNegative ⟨42087219, 42093773⟩ ⟨731999350, 732015870⟩) (.covered
    .secondNegative ⟨42087219, 42093773⟩ ⟨732015869, 732033362⟩)) (.splitTheta 732057654
    (.splitTheta 732042106 (.splitTheta 732035304 (.covered .secondNegative ⟨42087219, 42093773⟩
    ⟨732033361, 732036277⟩) .empty) .empty) .empty)) (.splitTheta 732015869 (.covered
    .secondNegative ⟨42093772, 42100327⟩ ⟨731999350, 732016842⟩) (.covered .secondNegative
    ⟨42093772, 42100327⟩ ⟨732016841, 732036277⟩))) (.splitPhi 42100326 (.splitTheta 732036276
    (.splitTheta 732011011 (.splitTheta 732008095 (.covered .secondNegative ⟨42100326, 42106881⟩
    ⟨731999350, 732009068⟩) .empty) .empty) (.splitTheta 732061541 .empty (.splitTheta 732073202
    .empty (.splitTheta 732080976 (.splitTheta 732075145 .empty (.covered .secondNegative
    ⟨42100326, 42113434⟩ ⟨732077089, 732082920⟩)) (.covered .secondNegative ⟨42100326, 42113434⟩
    ⟨732082919, 732088750⟩))))) (.splitTheta 732024615 (.splitPhi 42106880 (.covered
    .firstNegative ⟨42106880, 42113434⟩ ⟨731999350, 732009068⟩) (.covered .firstNegative
    ⟨42113433, 42126541⟩ ⟨731999350, 732026559⟩)) (.splitTheta 732047937 (.covered
    .firstNegative ⟨42113433, 42126541⟩ ⟨732026558, 732049881⟩) (.splitTheta 732069315 (.covered
    .firstNegative ⟨42113433, 42126541⟩ ⟨732049880, 732071259⟩) (.covered .firstNegative
    ⟨42113433, 42126541⟩ ⟨732071258, 732088750⟩)))))) (.splitTheta 732156771 (.splitTheta
    732127619 (.splitPhi 42087219 (.splitTheta 732104297 .empty (.splitTheta 732115958
    (.splitTheta 732110128 (.covered .secondNegative ⟨42087219, 42100327⟩ ⟨732106241,
    732112072⟩) (.covered .secondNegative ⟨42087219, 42100327⟩ ⟨732112071, 732117902⟩))
    (.splitTheta 732121788 (.covered .secondNegative ⟨42087219, 42100327⟩ ⟨732117901,
    732123733⟩) (.covered .secondNegative ⟨42087219, 42100327⟩ ⟨732123732, 732129563⟩))))
    (.splitPhi 42100326 (.splitTheta 732104297 (.splitTheta 732092636 (.covered .secondNegative
    ⟨42100326, 42113434⟩ ⟨732088749, 732094581⟩) (.splitTheta 732098467 (.covered
    .secondNegative ⟨42100326, 42113434⟩ ⟨732094580, 732100411⟩) (.covered .secondNegative
    ⟨42100326, 42113434⟩ ⟨732100410, 732106242⟩))) (.splitTheta 732112071 (.covered
    .secondNegative ⟨42100326, 42113434⟩ ⟨732106241, 732114016⟩) (.splitTheta 732119845
    (.covered .secondNegative ⟨42100326, 42113434⟩ ⟨732114015, 732121789⟩) (.covered
    .secondNegative ⟨42100326, 42113434⟩ ⟨732121788, 732129563⟩)))) (.splitTheta 732102354
    (.covered .firstNegative ⟨42113433, 42126541⟩ ⟨732088749, 732104298⟩) (.splitTheta 732115958
    (.covered .firstNegative ⟨42113433, 42126541⟩ ⟨732104297, 732117902⟩) (.covered
    .firstNegative ⟨42113433, 42126541⟩ ⟨732117901, 732129563⟩))))) (.splitPhi 42087219
    (.splitTheta 732141223 (.splitTheta 732133449 (.covered .secondNegative ⟨42087219, 42100327⟩
    ⟨732129562, 732135394⟩) (.covered .secondNegative ⟨42087219, 42100327⟩ ⟨732135393,
    732143168⟩)) (.splitTheta 732148997 (.covered .secondNegative ⟨42087219, 42100327⟩
    ⟨732143167, 732150941⟩) (.covered .secondNegative ⟨42087219, 42100327⟩ ⟨732150940,
    732158715⟩))) (.splitPhi 42100326 (.splitTheta 732137336 (.covered .secondNegative
    ⟨42100326, 42113434⟩ ⟨732129562, 732139281⟩) (.splitTheta 732147054 (.covered
    .secondNegative ⟨42100326, 42113434⟩ ⟨732139280, 732148998⟩) (.covered .secondNegative
    ⟨42100326, 42113434⟩ ⟨732148997, 732158715⟩))) (.splitTheta 732139280 (.covered
    .secondNegative ⟨42113433, 42126541⟩ ⟨732129562, 732141224⟩) (.splitTheta 732150940
    (.covered .secondNegative ⟨42113433, 42126541⟩ ⟨732141223, 732152885⟩) (.covered
    .secondNegative ⟨42113433, 42126541⟩ ⟨732152884, 732166489⟩)))))) (.splitPhi 42087219
    (.splitTheta 732197584 (.splitTheta 732176206 (.splitTheta 732166488 (.covered
    .secondNegative ⟨42087219, 42100327⟩ ⟨732158714, 732168433⟩) (.covered .secondNegative
    ⟨42087219, 42100327⟩ ⟨732168432, 732178150⟩)) (.splitTheta 732185923 (.covered
    .secondNegative ⟨42087219, 42100327⟩ ⟨732178149, 732187867⟩) (.covered .secondNegative
    ⟨42087219, 42100327⟩ ⟨732187866, 732199528⟩))) (.splitTheta 732222849 (.splitTheta 732209245
    (.covered .secondNegative ⟨42087219, 42100327⟩ ⟨732199527, 732211189⟩) (.covered
    .secondNegative ⟨42087219, 42100327⟩ ⟨732211188, 732224793⟩)) (.splitTheta 732236453
    (.covered .secondNegative ⟨42087219, 42100327⟩ ⟨732224792, 732238398⟩) (.covered
    .secondNegative ⟨42087219, 42100327⟩ ⟨732238397, 732248115⟩)))) (.splitPhi 42100326
    (.splitTheta 732207301 (.splitTheta 732180093 (.splitTheta 732168432 (.covered
    .secondNegative ⟨42100326, 42113434⟩ ⟨732158714, 732170376⟩) (.covered .secondNegative
    ⟨42100326, 42113434⟩ ⟨732170375, 732182037⟩)) (.splitTheta 732193697 (.covered
    .secondNegative ⟨42100326, 42113434⟩ ⟨732182036, 732195641⟩) (.covered .secondNegative
    ⟨42100326, 42113434⟩ ⟨732195640, 732209246⟩))) (.splitTheta 732222849 (.covered
    .secondNegative ⟨42100326, 42113434⟩ ⟨732209245, 732224793⟩) (.splitTheta 732238397
    (.covered .secondNegative ⟨42100326, 42113434⟩ ⟨732224792, 732240341⟩) (.covered
    .secondNegative ⟨42100326, 42113434⟩ ⟨732240340, 732248115⟩)))) (.splitTheta 732193697
    (.splitTheta 732178149 (.splitTheta 732164545 (.covered .secondNegative ⟨42113433, 42126541⟩
    ⟨732152884, 732166489⟩) (.covered .secondNegative ⟨42113433, 42126541⟩ ⟨732166488,
    732180094⟩)) (.covered .secondNegative ⟨42113433, 42126541⟩ ⟨732180093, 732195641⟩))
    (.splitTheta 732226736 (.splitTheta 732209245 (.covered .secondNegative ⟨42113433, 42126541⟩
    ⟨732195640, 732211189⟩) (.covered .secondNegative ⟨42113433, 42126541⟩ ⟨732211188,
    732228680⟩)) (.splitTheta 732244227 (.covered .secondNegative ⟨42113433, 42126541⟩
    ⟨732228679, 732246171⟩) .empty))))))) (.splitPhi 42781900 (.splitPhi 42139648 (.splitTheta
    732139280 (.splitTheta 732057654 (.splitTheta 732030445 (.covered .firstNegative ⟨42126540,
    42152756⟩ ⟨731999350, 732034333⟩) (.covered .firstNegative ⟨42126540, 42152756⟩ ⟨732034332,
    732061542⟩)) (.splitTheta 732104297 (.splitTheta 732080976 (.covered .firstNegative
    ⟨42126540, 42152756⟩ ⟨732061541, 732084863⟩) (.covered .firstNegative ⟨42126540, 42152756⟩
    ⟨732084862, 732108185⟩)) (.splitTheta 732123732 (.covered .firstNegative ⟨42126540,
    42152756⟩ ⟨732108184, 732127620⟩) (.covered .firstNegative ⟨42126540, 42152756⟩ ⟨732127619,
    732143168⟩)))) (.splitTheta 732213132 (.splitTheta 732174262 (.splitTheta 732150940
    (.covered .firstNegative ⟨42126540, 42152756⟩ ⟨732143167, 732154828⟩) (.splitTheta 732162601
    (.covered .firstNegative ⟨42126540, 42152756⟩ ⟨732154827, 732166489⟩) (.covered
    .firstNegative ⟨42126540, 42152756⟩ ⟨732166488, 732178150⟩))) .empty) (.splitTheta 732236453
    .empty (.splitPhi 42126540 (.splitTheta 732238397 .empty (.covered .firstNegative ⟨42126540,
    42139649⟩ ⟨732240340, 732248115⟩)) (.splitTheta 732238397 .empty (.covered .firstNegative
    ⟨42139648, 42152756⟩ ⟨732240340, 732248115⟩)))))) (.splitPhi 42205184 (.splitPhi 42152755
    (.splitTheta 732108184 (.splitTheta 732038219 (.covered .firstNegative ⟨42152755, 42205185⟩
    ⟨731999350, 732045994⟩) (.splitTheta 732077089 (.covered .firstNegative ⟨42152755, 42205185⟩
    ⟨732045993, 732084863⟩) (.covered .firstNegative ⟨42152755, 42205185⟩ ⟨732084862,
    732115959⟩))) (.splitTheta 732162601 (.splitTheta 732139280 (.covered .firstNegative
    ⟨42152755, 42205185⟩ ⟨732115958, 732147055⟩) (.covered .firstNegative ⟨42152755, 42205185⟩
    ⟨732147054, 732170376⟩)) (.splitTheta 732201471 (.splitTheta 732185923 (.covered
    .firstNegative ⟨42152755, 42205185⟩ ⟨732170375, 732193698⟩) .empty) .empty))) (.splitTheta
    732170375 (.covered .firstNegative ⟨42205184, 42257613⟩ ⟨731999350, 732178150⟩) (.covered
    .firstNegative ⟨42205184, 42257613⟩ ⟨732178149, 732248115⟩))) (.splitPhi 42257612
    (.splitTheta 732185923 (.covered .firstNegative ⟨42257612, 42362471⟩ ⟨731999350, 732201472⟩)
    (.covered .firstNegative ⟨42257612, 42362471⟩ ⟨732201471, 732248115⟩)) (.splitPhi 42362470
    (.covered .firstNegative ⟨42362470, 42572186⟩ ⟨731999350, 732248115⟩) (.splitPhi 42572185
    (.covered .firstNegative ⟨42572185, 42781901⟩ ⟨731999350, 732248115⟩) (.covered
    .firstNegative ⟨42781900, 43201332⟩ ⟨731874968, 732123733⟩)))))) (.splitPhi 46976204
    (.splitPhi 43620761 (.splitTheta 704217538 (.splitTheta 688504774 .empty (.splitTheta
    697075373 .empty (.splitTheta 699932239 .empty (.covered .firstNegative ⟨43620761, 45298484⟩
    ⟨701360672, 705645973⟩)))) (.splitTheta 717073437 .empty (.splitPhi 43201331 (.covered
    .firstNegative ⟨43201331, 43620762⟩ ⟨731874968, 732123733⟩) .empty))) (.splitTheta 708502838
    (.splitPhi 45298483 (.splitTheta 698503806 .empty (.splitTheta 699932239 .empty (.covered
    .firstNegative ⟨45298483, 46976205⟩ ⟨701360672, 709931272⟩))) (.splitTheta 688504774 .empty
    (.splitTheta 697075373 .empty (.splitTheta 699932239 .empty (.covered .firstNegative
    ⟨46976204, 50331649⟩ ⟨702789105, 711359705⟩))))) (.splitTheta 721358736 (.splitTheta
    715645004 (.splitPhi 45298483 (.covered .firstNegative ⟨45298483, 46976205⟩ ⟨709931271,
    717073438⟩) .empty) (.splitPhi 45298483 (.covered .firstNegative ⟨45298483, 46976205⟩
    ⟨717073437, 722787170⟩) .empty)) (.splitPhi 45298483 (.splitTheta 727072469 (.covered
    .firstNegative ⟨45298483, 46976205⟩ ⟨722787169, 728500903⟩) .empty) .empty)))) (.splitPhi
    67108864 (.splitPhi 53687091 (.splitPhi 50331648 (.splitTheta 699932239 .empty (.splitTheta
    717073437 (.covered .firstNegative ⟨50331648, 53687092⟩ ⟨702789105, 719930304⟩) (.covered
    .firstNegative ⟨50331648, 53687092⟩ ⟨719930303, 731357769⟩))) (.splitTheta 685647908 .empty
    (.splitTheta 708502838 (.splitTheta 691361640 .empty (.covered .firstNegative ⟨53687091,
    60397978⟩ ⟨697075373, 714216571⟩)) (.covered .firstNegative ⟨53687091, 60397978⟩ ⟨714216570,
    731357769⟩)))) (.splitPhi 60397977 (.splitTheta 691361640 .empty (.covered .firstNegative
    ⟨60397977, 67108865⟩ ⟨697075373, 731357769⟩)) (.splitTheta 662792977 (.covered
    .firstNegative ⟨67108864, 80530637⟩ ⟨639938047, 674220443⟩) (.splitTheta 697075373 (.covered
    .firstNegative ⟨67108864, 80530637⟩ ⟨674220442, 708502839⟩) .empty)))) (.splitPhi 161061273
    (.splitPhi 107374182 .empty (.splitPhi 134217728 .empty (.splitTheta 639938047 (.covered
    .firstNegative ⟨161061273, 214748365⟩ ⟨548518326, 685647909⟩) .empty))) (.splitPhi 268435456
    .empty (.splitPhi 322122547 .empty (.splitPhi 429496729 .empty (.splitPhi 536870912
    (.covered .firstNegative ⟨536870912, 644245095⟩ ⟨457098605, 731357769⟩) .empty)))))))))

/-- The kernel verifies the selected residual endpoint for every rectangle. -/
theorem coverChecked : cover.check = true := by
  gerver_kernel_decide

end GerverSofa.PartE.ReplayData.Bundle012

namespace GerverSofa.PartE.ReplayData.Bundle013

/-- Verified rectangles indexed by the lower endpoints of the subdivision cells. -/
def cover : RectangleCover :=
  .splitPhi 42080665 (.splitPhi 42070835 (.splitPhi 42047897 (.splitPhi 42021683 (.splitPhi
    41995468 (.splitPhi 41943040 (.covered .firstPositive ⟨41943040, 41995469⟩ ⟨731874968,
    731999351⟩) (.splitTheta 731991576 (.covered .firstPositive ⟨41995468, 42021684⟩ ⟨731874968,
    731995464⟩) .empty)) (.splitTheta 731913837 (.covered .firstPositive ⟨42021683, 42047898⟩
    ⟨731874968, 731917725⟩) (.splitTheta 731964367 (.covered .firstPositive ⟨42021683, 42047898⟩
    ⟨731917724, 731968255⟩) (.covered .firstPositive ⟨42021683, 42047898⟩ ⟨731968254,
    731999351⟩)))) (.splitTheta 731952707 (.splitTheta 731909950 (.covered .firstPositive
    ⟨42047897, 42061005⟩ ⟨731874968, 731911895⟩) (.covered .firstPositive ⟨42047897, 42061005⟩
    ⟨731911894, 731954651⟩)) (.covered .firstPositive ⟨42047897, 42061005⟩ ⟨731954650,
    731999351⟩))) (.splitTheta 731742326 (.splitPhi 42067558 (.covered .firstPositive ⟨42067558,
    42070836⟩ ⟨731738925, 731742813⟩) (.covered .secondNegative ⟨42070835, 42074113⟩ ⟨731738925,
    731742813⟩)) (.splitTheta 731908007 (.splitPhi 42061004 (.splitTheta 731890515 (.covered
    .firstPositive ⟨42061004, 42067559⟩ ⟨731874968, 731891488⟩) .empty) (.splitTheta 731887600
    (.covered .firstPositive ⟨42067558, 42074113⟩ ⟨731874968, 731888573⟩) (.splitTheta 731890515
    (.covered .firstPositive ⟨42067558, 42074113⟩ ⟨731888572, 731891488⟩) .empty))) (.splitTheta
    731956593 (.splitTheta 731931328 (.splitTheta 731919668 .empty (.splitTheta 731925498
    (.covered .firstPositive ⟨42061004, 42074113⟩ ⟨731921611, 731927442⟩) (.covered
    .firstPositive ⟨42061004, 42074113⟩ ⟨731927441, 731933273⟩))) (.splitTheta 731946876
    (.splitTheta 731939102 (.covered .firstPositive ⟨42061004, 42074113⟩ ⟨731933272, 731941047⟩)
    (.covered .firstPositive ⟨42061004, 42074113⟩ ⟨731941046, 731948821⟩)) (.covered
    .firstPositive ⟨42061004, 42074113⟩ ⟨731948820, 731958538⟩))) (.splitTheta 731981859
    (.splitTheta 731968254 (.covered .firstPositive ⟨42061004, 42074113⟩ ⟨731958537, 731970199⟩)
    (.covered .firstPositive ⟨42061004, 42074113⟩ ⟨731970198, 731983803⟩)) (.covered
    .firstPositive ⟨42061004, 42074113⟩ ⟨731983802, 731999351⟩)))))) (.splitPhi 42074112
    (.splitTheta 731904120 (.splitTheta 731742326 (.splitTheta 731740382 (.splitTheta 731738925
    .empty (.covered .secondNegative ⟨42074112, 42077389⟩ ⟨731738925, 731742813⟩)) (.splitTheta
    731740868 .empty (.covered .secondNegative ⟨42074112, 42077389⟩ ⟨731738925, 731742813⟩)))
    (.splitTheta 731890515 (.splitTheta 731884685 (.splitTheta 731878855 (.covered
    .secondNegative ⟨42074112, 42080666⟩ ⟨731874968, 731879827⟩) (.covered .secondNegative
    ⟨42074112, 42080666⟩ ⟨731879826, 731885658⟩)) (.covered .secondNegative ⟨42074112, 42080666⟩
    ⟨731885657, 731891488⟩)) (.splitTheta 731897318 (.covered .secondNegative ⟨42074112,
    42080666⟩ ⟨731891487, 731898290⟩) (.covered .secondNegative ⟨42074112, 42080666⟩ ⟨731898289,
    731905092⟩)))) (.splitTheta 731947848 (.splitTheta 731928413 (.splitTheta 731919668
    (.splitTheta 731911894 (.covered .secondNegative ⟨42074112, 42080666⟩ ⟨731905091,
    731912866⟩) (.covered .secondNegative ⟨42074112, 42080666⟩ ⟨731912865, 731920640⟩))
    (.covered .secondNegative ⟨42074112, 42080666⟩ ⟨731920639, 731929386⟩)) (.splitTheta
    731938130 (.covered .secondNegative ⟨42074112, 42080666⟩ ⟨731929385, 731939103⟩) (.covered
    .secondNegative ⟨42074112, 42080666⟩ ⟨731939102, 731948821⟩))) (.splitTheta 731970198
    (.splitTheta 731958537 (.covered .secondNegative ⟨42074112, 42080666⟩ ⟨731948820,
    731959510⟩) (.covered .secondNegative ⟨42074112, 42080666⟩ ⟨731959509, 731971170⟩))
    (.splitTheta 731982830 (.covered .secondNegative ⟨42074112, 42080666⟩ ⟨731971169,
    731983803⟩) (.splitTheta 731996435 (.covered .secondNegative ⟨42074112, 42080666⟩
    ⟨731983802, 731997407⟩) .empty))))) (.splitTheta 731887600 (.splitPhi 42077388 (.covered
    .secondNegative ⟨42077388, 42080666⟩ ⟨731738925, 731742813⟩) (.splitTheta 731742326
    (.covered .secondNegative ⟨42080665, 42083943⟩ ⟨731738925, 731742813⟩) (.splitTheta
    731880798 (.covered .secondNegative ⟨42080665, 42087220⟩ ⟨731874968, 731881771⟩) (.covered
    .secondNegative ⟨42080665, 42087220⟩ ⟨731881770, 731888573⟩)))) (.splitTheta 731941046
    (.splitTheta 731911894 (.splitTheta 731903148 (.splitTheta 731895374 (.covered
    .secondNegative ⟨42080665, 42087220⟩ ⟨731888572, 731896347⟩) (.covered .secondNegative
    ⟨42080665, 42087220⟩ ⟨731896346, 731904121⟩)) (.covered .secondNegative ⟨42080665, 42087220⟩
    ⟨731904120, 731912866⟩)) (.splitTheta 731930357 (.splitTheta 731920639 (.covered
    .secondNegative ⟨42080665, 42087220⟩ ⟨731912865, 731921612⟩) (.covered .secondNegative
    ⟨42080665, 42087220⟩ ⟨731921611, 731931329⟩)) (.covered .secondNegative ⟨42080665, 42087220⟩
    ⟨731931328, 731942018⟩))) (.splitTheta 731965339 (.splitTheta 731952707 (.covered
    .secondNegative ⟨42080665, 42087220⟩ ⟨731942017, 731953679⟩) (.covered .secondNegative
    ⟨42080665, 42087220⟩ ⟨731953678, 731966312⟩)) (.splitTheta 731978943 (.covered
    .secondNegative ⟨42080665, 42087220⟩ ⟨731966311, 731979916⟩) (.splitTheta 731993519
    (.covered .secondNegative ⟨42080665, 42087220⟩ ⟨731979915, 731994492⟩) (.covered
    .secondNegative ⟨42080665, 42087220⟩ ⟨731994491, 731999351⟩)))))))) (.splitPhi 42093772
    (.splitPhi 42087219 (.splitTheta 731881770 (.splitPhi 42083942 (.covered .firstNegative
    ⟨42083942, 42087220⟩ ⟨731738925, 731742813⟩) (.splitTheta 731741840 (.splitTheta 731739897
    (.splitTheta 731738925 (.covered .firstNegative ⟨42087219, 42093773⟩ ⟨731738925, 731742813⟩)
    (.covered .firstNegative ⟨42087219, 42093773⟩ ⟨731738925, 731742813⟩)) (.splitTheta
    731740868 (.covered .firstNegative ⟨42087219, 42093773⟩ ⟨731738925, 731742813⟩) (.covered
    .firstNegative ⟨42087219, 42093773⟩ ⟨731738925, 731742813⟩))) (.covered .secondNegative
    ⟨42087219, 42093773⟩ ⟨731874968, 731882743⟩))) (.splitTheta 731940074 (.splitTheta 731908007
    (.splitTheta 731898289 (.splitTheta 731889544 (.covered .secondNegative ⟨42087219, 42093773⟩
    ⟨731882742, 731890516⟩) (.covered .secondNegative ⟨42087219, 42093773⟩ ⟨731890515,
    731899262⟩)) (.covered .secondNegative ⟨42087219, 42093773⟩ ⟨731899261, 731908979⟩))
    (.splitTheta 731928413 (.splitTheta 731917724 (.covered .secondNegative ⟨42087219, 42093773⟩
    ⟨731908978, 731918697⟩) (.covered .secondNegative ⟨42087219, 42093773⟩ ⟨731918696,
    731929386⟩)) (.covered .secondNegative ⟨42087219, 42093773⟩ ⟨731929385, 731941047⟩)))
    (.splitTheta 731966311 (.splitTheta 731952707 (.covered .secondNegative ⟨42087219, 42093773⟩
    ⟨731941046, 731953679⟩) (.covered .secondNegative ⟨42087219, 42093773⟩ ⟨731953678,
    731967284⟩)) (.splitTheta 731980887 (.covered .secondNegative ⟨42087219, 42093773⟩
    ⟨731967283, 731981860⟩) (.splitTheta 731996435 (.covered .secondNegative ⟨42087219,
    42093773⟩ ⟨731981859, 731997407⟩) .empty))))) (.splitTheta 731923554 (.splitTheta 731882742
    (.splitTheta 731741840 (.covered .firstNegative ⟨42093772, 42100327⟩ ⟨731738925, 731742813⟩)
    (.covered .firstNegative ⟨42093772, 42100327⟩ ⟨731874968, 731883714⟩)) (.splitTheta
    731901205 (.splitTheta 731891487 (.covered .secondNegative ⟨42093772, 42100327⟩ ⟨731883713,
    731892460⟩) (.covered .secondNegative ⟨42093772, 42100327⟩ ⟨731892459, 731902177⟩))
    (.splitTheta 731911894 (.covered .secondNegative ⟨42093772, 42100327⟩ ⟨731902176,
    731912866⟩) (.covered .secondNegative ⟨42093772, 42100327⟩ ⟨731912865, 731924527⟩))))
    (.splitTheta 731964367 (.splitTheta 731949791 (.splitTheta 731936187 (.covered
    .secondNegative ⟨42093772, 42100327⟩ ⟨731924526, 731937160⟩) (.covered .secondNegative
    ⟨42093772, 42100327⟩ ⟨731937159, 731950764⟩)) (.covered .secondNegative ⟨42093772, 42100327⟩
    ⟨731950763, 731965340⟩)) (.splitTheta 731979915 (.covered .secondNegative ⟨42093772,
    42100327⟩ ⟨731965339, 731980888⟩) (.splitTheta 731996435 (.covered .secondNegative
    ⟨42093772, 42100327⟩ ⟨731980887, 731997407⟩) .empty))))) (.splitPhi 42106880 (.splitTheta
    731956593 (.splitTheta 731915781 (.splitTheta 731894402 (.splitTheta 731884685 (.covered
    .firstNegative ⟨42100326, 42113434⟩ ⟨731874968, 731886630⟩) (.covered .firstNegative
    ⟨42100326, 42113434⟩ ⟨731886629, 731896347⟩)) (.splitTheta 731902176 (.covered
    .firstNegative ⟨42100326, 42113434⟩ ⟨731896346, 731904121⟩) (.splitTheta 731909950 (.covered
    .firstNegative ⟨42100326, 42113434⟩ ⟨731904120, 731911895⟩) (.covered .firstNegative
    ⟨42100326, 42113434⟩ ⟨731911894, 731917725⟩)))) (.splitTheta 731935215 (.splitTheta
    731925498 (.splitTheta 731921611 (.covered .firstNegative ⟨42100326, 42113434⟩ ⟨731917724,
    731923555⟩) .empty) .empty) .empty)) (.splitPhi 42100326 (.splitTheta 731973113 (.covered
    .secondNegative ⟨42100326, 42106881⟩ ⟨731958537, 731974086⟩) (.splitTheta 731989632
    (.covered .secondNegative ⟨42100326, 42106881⟩ ⟨731974085, 731990605⟩) (.covered
    .firstNegative ⟨42100326, 42106881⟩ ⟨731990604, 731999351⟩))) (.splitTheta 731988661
    (.covered .firstNegative ⟨42106880, 42113434⟩ ⟨731958537, 731989633⟩) (.covered
    .firstNegative ⟨42106880, 42113434⟩ ⟨731989632, 731999351⟩)))) (.splitPhi 42113433
    (.splitTheta 731917724 (.covered .firstNegative ⟨42113433, 42126541⟩ ⟨731874968, 731919669⟩)
    (.splitTheta 731956593 (.covered .firstNegative ⟨42113433, 42126541⟩ ⟨731919668, 731958538⟩)
    (.splitTheta 731989632 (.covered .firstNegative ⟨42113433, 42126541⟩ ⟨731958537, 731991577⟩)
    (.covered .firstNegative ⟨42113433, 42126541⟩ ⟨731991576, 731999351⟩)))) (.splitPhi 42152755
    (.splitPhi 42126540 (.splitTheta 731921611 (.covered .firstNegative ⟨42126540, 42152756⟩
    ⟨731874968, 731925499⟩) (.splitTheta 731964367 (.covered .firstNegative ⟨42126540, 42152756⟩
    ⟨731925498, 731968255⟩) (.covered .firstNegative ⟨42126540, 42152756⟩ ⟨731968254,
    731999351⟩))) (.splitTheta 731929385 (.covered .firstNegative ⟨42152755, 42205185⟩
    ⟨731874968, 731937160⟩) (.splitTheta 731983802 (.covered .firstNegative ⟨42152755, 42205185⟩
    ⟨731937159, 731991577⟩) .empty))) (.splitPhi 42205184 (.covered .firstNegative ⟨42205184,
    42257613⟩ ⟨731874968, 731999351⟩) (.splitPhi 42362470 (.splitPhi 42257612 (.covered
    .firstNegative ⟨42257612, 42362471⟩ ⟨731874968, 731999351⟩) (.covered .firstNegative
    ⟨42362470, 42572186⟩ ⟨731874968, 731999351⟩)) (.splitTheta 731750586 .empty (.splitPhi
    42572185 (.covered .firstNegative ⟨42572185, 42781901⟩ ⟨731874968, 731999351⟩)
    .empty))))))))

/-- The kernel verifies the selected residual endpoint for every rectangle. -/
theorem coverChecked : cover.check = true := by
  gerver_kernel_decide

end GerverSofa.PartE.ReplayData.Bundle013

namespace GerverSofa.PartE.ReplayData.Bundle014

/-- Verified rectangles indexed by the lower endpoints of the subdivision cells. -/
def cover : RectangleCover :=
  .splitPhi 42362470 (.splitPhi 42152755 (.splitPhi 41943040 (.splitPhi 41523609 (.splitPhi
    41104179 (.splitTheta 740830478 (.covered .firstPositive ⟨41104179, 41523610⟩ ⟨739089129,
    740892670⟩) (.splitTheta 742260872 (.covered .firstPositive ⟨41104179, 41523610⟩ ⟨740892669,
    742323064⟩) .empty)) (.splitTheta 740954860 (.splitTheta 740208567 (.splitTheta 739586657
    (.covered .firstPositive ⟨41523609, 41943041⟩ ⟨739089129, 739648849⟩) (.covered
    .firstPositive ⟨41523609, 41943041⟩ ⟨739648848, 740270759⟩)) (.covered .firstPositive
    ⟨41523609, 41943041⟩ ⟨740270758, 741017052⟩)) (.splitTheta 741825535 (.covered
    .firstPositive ⟨41523609, 41943041⟩ ⟨741017051, 741887727⟩) (.splitTheta 742260872 (.covered
    .firstPositive ⟨41523609, 41943041⟩ ⟨741887726, 742323064⟩) .empty)))) (.splitTheta
    740581714 (.splitTheta 739493370 (.splitTheta 739058033 (.covered .firstPositive ⟨41943040,
    42152756⟩ ⟨738715982, 739089130⟩) (.covered .firstPositive ⟨41943040, 42152756⟩ ⟨739089129,
    739524467⟩)) (.splitTheta 739990899 (.covered .firstPositive ⟨41943040, 42152756⟩
    ⟨739524466, 740021995⟩) (.covered .firstPositive ⟨41943040, 42152756⟩ ⟨740021994,
    740612810⟩))) (.splitTheta 741265815 (.covered .firstPositive ⟨41943040, 42152756⟩
    ⟨740612809, 741296912⟩) (.splitTheta 742043203 (.covered .firstPositive ⟨41943040, 42152756⟩
    ⟨741296911, 742074300⟩) (.covered .firstPositive ⟨41943040, 42152756⟩ ⟨742074299,
    742447446⟩))))) (.splitTheta 740006447 (.splitTheta 739400084 (.splitTheta 739026938
    (.covered .firstPositive ⟨42152755, 42257613⟩ ⟨738715982, 739042486⟩) (.covered
    .firstPositive ⟨42152755, 42257613⟩ ⟨739042485, 739415633⟩)) (.splitTheta 739835421
    (.covered .firstPositive ⟨42152755, 42257613⟩ ⟨739415632, 739850970⟩) (.splitTheta 739975351
    (.covered .firstPositive ⟨42152755, 42257613⟩ ⟨739850969, 739990900⟩) .empty))) (.splitTheta
    741141433 (.splitTheta 740457332 .empty (.splitTheta 740799382 .empty (.splitTheta 740923764
    (.splitTheta 740830478 .empty (.covered .firstPositive ⟨42152755, 42362471⟩ ⟨740861573,
    740954861⟩)) (.splitTheta 741017051 (.covered .firstPositive ⟨42152755, 42362471⟩
    ⟨740954860, 741048147⟩) (.covered .firstPositive ⟨42152755, 42362471⟩ ⟨741048146,
    741172530⟩))))) (.splitTheta 741825535 (.splitTheta 741421293 (.splitTheta 741265815
    (.covered .firstPositive ⟨42152755, 42362471⟩ ⟨741172529, 741296912⟩) (.covered
    .firstPositive ⟨42152755, 42362471⟩ ⟨741296911, 741452389⟩)) (.splitTheta 741607866
    (.covered .firstPositive ⟨42152755, 42362471⟩ ⟨741452388, 741638962⟩) (.covered
    .firstPositive ⟨42152755, 42362471⟩ ⟨741638961, 741856631⟩))) (.splitTheta 742074299
    (.covered .firstPositive ⟨42152755, 42362471⟩ ⟨741856630, 742105395⟩) (.splitTheta 742354158
    (.covered .firstPositive ⟨42152755, 42362471⟩ ⟨742105394, 742385255⟩) .empty))))))
    (.splitTheta 739773230 (.splitPhi 42257612 (.splitTheta 739197963 (.splitTheta 738933651
    (.covered .secondNegative ⟨42257612, 42362471⟩ ⟨738715982, 738949200⟩) (.covered
    .secondNegative ⟨42257612, 42362471⟩ ⟨738949199, 739213512⟩)) (.splitTheta 739477823
    (.covered .secondNegative ⟨42257612, 42362471⟩ ⟨739213511, 739493371⟩) (.covered
    .secondNegative ⟨42257612, 42362471⟩ ⟨739493370, 739788779⟩))) (.splitTheta 739244606
    (.splitTheta 738964747 (.covered .secondNegative ⟨42362470, 42467329⟩ ⟨738715982,
    738980295⟩) (.covered .secondNegative ⟨42362470, 42467329⟩ ⟨738980294, 739260155⟩))
    (.splitTheta 739524466 (.covered .secondNegative ⟨42362470, 42467329⟩ ⟨739260154,
    739540015⟩) .empty))) (.splitTheta 740706096 (.splitTheta 740068638 (.splitPhi 42257612
    (.splitTheta 739975351 (.covered .secondNegative ⟨42257612, 42362471⟩ ⟨739788778,
    739990900⟩) .empty) .empty) (.splitTheta 740239663 .empty (.splitTheta 740457332 .empty
    (.splitTheta 740581714 .empty (.splitTheta 740612809 .empty (.covered .secondNegative
    ⟨42362470, 42572186⟩ ⟨740643905, 740737192⟩)))))) (.splitTheta 741576770 (.splitTheta
    741079242 (.splitTheta 740892669 (.splitTheta 740799382 (.covered .secondNegative ⟨42362470,
    42572186⟩ ⟨740737191, 740830479⟩) (.covered .secondNegative ⟨42362470, 42572186⟩ ⟨740830478,
    740923765⟩)) (.splitTheta 740985955 (.covered .secondNegative ⟨42362470, 42572186⟩
    ⟨740923764, 741017052⟩) (.covered .secondNegative ⟨42362470, 42572186⟩ ⟨741017051,
    741110339⟩))) (.splitTheta 741328006 (.splitTheta 741203624 (.covered .secondNegative
    ⟨42362470, 42572186⟩ ⟨741110338, 741234721⟩) (.covered .secondNegative ⟨42362470, 42572186⟩
    ⟨741234720, 741359103⟩)) (.splitTheta 741452388 (.covered .secondNegative ⟨42362470,
    42572186⟩ ⟨741359102, 741483485⟩) (.covered .secondNegative ⟨42362470, 42572186⟩ ⟨741483484,
    741607867⟩)))) (.splitTheta 742043203 (.splitTheta 741732248 (.covered .secondNegative
    ⟨42362470, 42572186⟩ ⟨741607866, 741763344⟩) (.splitTheta 741887726 (.covered
    .secondNegative ⟨42362470, 42572186⟩ ⟨741763343, 741918822⟩) (.covered .secondNegative
    ⟨42362470, 42572186⟩ ⟨741918821, 742074300⟩))) (.splitTheta 742229776 (.covered
    .secondNegative ⟨42362470, 42572186⟩ ⟨742074299, 742260873⟩) (.covered .secondNegative
    ⟨42362470, 42572186⟩ ⟨742260872, 742447446⟩))))))) (.splitPhi 42677043 (.splitTheta
    739275702 (.splitPhi 42467328 (.splitTheta 738980294 (.covered .secondNegative ⟨42467328,
    42572186⟩ ⟨738715982, 738995843⟩) (.covered .secondNegative ⟨42467328, 42572186⟩ ⟨738995842,
    739291251⟩)) (.splitPhi 42572185 (.splitTheta 738995842 (.covered .secondNegative ⟨42572185,
    42677044⟩ ⟨738715982, 739011391⟩) (.splitTheta 739135772 (.splitTheta 739058033 (.covered
    .secondNegative ⟨42572185, 42677044⟩ ⟨739011390, 739073582⟩) .empty) .empty)) (.splitTheta
    739042485 (.covered .firstNegative ⟨42677043, 42781901⟩ ⟨738715982, 739058034⟩) .empty)))
    (.splitTheta 740426236 (.splitTheta 739617753 (.splitPhi 42467328 (.splitTheta 739524466
    (.covered .secondNegative ⟨42467328, 42572186⟩ ⟨739291250, 739540015⟩) .empty) .empty)
    (.splitTheta 739897612 .empty (.splitTheta 740146376 .empty (.splitTheta 740239663 (.covered
    .secondNegative ⟨42572185, 42781901⟩ ⟨740177472, 740270759⟩) (.splitTheta 740332949
    (.covered .secondNegative ⟨42572185, 42781901⟩ ⟨740270758, 740364046⟩) (.covered
    .secondNegative ⟨42572185, 42781901⟩ ⟨740364045, 740457333⟩)))))) (.splitTheta 741421293
    (.splitTheta 740861573 (.splitTheta 740612809 (.splitTheta 740519523 (.covered
    .secondNegative ⟨42572185, 42781901⟩ ⟨740457332, 740550619⟩) (.covered .secondNegative
    ⟨42572185, 42781901⟩ ⟨740550618, 740643906⟩)) (.splitTheta 740737191 (.covered
    .secondNegative ⟨42572185, 42781901⟩ ⟨740643905, 740768288⟩) (.covered .secondNegative
    ⟨42572185, 42781901⟩ ⟨740768287, 740892670⟩))) (.splitTheta 741110338 (.splitTheta 740985955
    (.covered .secondNegative ⟨42572185, 42781901⟩ ⟨740892669, 741017052⟩) (.covered
    .secondNegative ⟨42572185, 42781901⟩ ⟨741017051, 741141434⟩)) (.splitTheta 741265815
    (.covered .secondNegative ⟨42572185, 42781901⟩ ⟨741141433, 741296912⟩) (.covered
    .secondNegative ⟨42572185, 42781901⟩ ⟨741296911, 741452389⟩)))) (.splitTheta 741949917
    (.splitTheta 741763343 (.splitTheta 741576770 (.covered .secondNegative ⟨42572185, 42781901⟩
    ⟨741452388, 741607867⟩) (.covered .secondNegative ⟨42572185, 42781901⟩ ⟨741607866,
    741794440⟩)) (.covered .secondNegative ⟨42572185, 42781901⟩ ⟨741794439, 741981013⟩))
    (.splitTheta 742167585 (.covered .secondNegative ⟨42572185, 42781901⟩ ⟨741981012,
    742198682⟩) (.splitTheta 742385254 (.covered .secondNegative ⟨42572185, 42781901⟩
    ⟨742198681, 742416350⟩) .empty)))))) (.splitPhi 42781900 (.splitTheta 740488427 (.splitTheta
    739617753 (.splitTheta 738964747 (.covered .firstNegative ⟨42781900, 42991617⟩ ⟨738591600,
    738995843⟩) (.splitTheta 739306797 (.covered .firstNegative ⟨42781900, 42991617⟩ ⟨738995842,
    739337894⟩) (.covered .firstNegative ⟨42781900, 42991617⟩ ⟨739337893, 739648849⟩)))
    (.splitTheta 740115281 (.splitTheta 739897612 (.covered .firstNegative ⟨42781900, 42991617⟩
    ⟨739648848, 739928709⟩) (.covered .firstNegative ⟨42781900, 42991617⟩ ⟨739928708,
    740146377⟩)) (.splitTheta 740301854 (.covered .firstNegative ⟨42781900, 42991617⟩
    ⟨740146376, 740332950⟩) (.covered .firstNegative ⟨42781900, 42991617⟩ ⟨740332949,
    740519524⟩)))) (.splitTheta 741296911 (.splitTheta 740954860 (.splitTheta 740643905
    (.covered .firstNegative ⟨42781900, 42991617⟩ ⟨740519523, 740675001⟩) (.splitTheta 740799382
    (.covered .secondNegative ⟨42781900, 42991617⟩ ⟨740675000, 740830479⟩) (.covered
    .secondNegative ⟨42781900, 42991617⟩ ⟨740830478, 740985956⟩))) (.splitTheta 741110338
    (.covered .secondNegative ⟨42781900, 42991617⟩ ⟨740985955, 741141434⟩) (.covered
    .secondNegative ⟨42781900, 42991617⟩ ⟨741141433, 741328007⟩))) (.splitTheta 741701152
    (.splitTheta 741483484 (.covered .secondNegative ⟨42781900, 42991617⟩ ⟨741328006,
    741514580⟩) (.covered .secondNegative ⟨42781900, 42991617⟩ ⟨741514579, 741732249⟩))
    (.splitTheta 741918821 (.covered .secondNegative ⟨42781900, 42991617⟩ ⟨741732248,
    741949918⟩) (.splitTheta 742167585 (.covered .secondNegative ⟨42781900, 42991617⟩
    ⟨741949917, 742198682⟩) (.covered .secondNegative ⟨42781900, 42991617⟩ ⟨742198681,
    742323064⟩)))))) (.splitPhi 42991616 (.splitTheta 740301854 (.splitTheta 739493370 (.covered
    .firstNegative ⟨42991616, 43201332⟩ ⟨738591600, 739524467⟩) (.covered .firstNegative
    ⟨42991616, 43201332⟩ ⟨739524466, 740332950⟩)) (.splitTheta 741017051 (.covered
    .firstNegative ⟨42991616, 43201332⟩ ⟨740332949, 741048147⟩) (.splitTheta 741638961 (.covered
    .firstNegative ⟨42991616, 43201332⟩ ⟨741048146, 741670058⟩) (.splitTheta 742167585 (.covered
    .firstNegative ⟨42991616, 43201332⟩ ⟨741670057, 742198682⟩) (.covered .firstNegative
    ⟨42991616, 43201332⟩ ⟨742198681, 742323064⟩))))) (.splitTheta 740457332 (.splitTheta
    739586657 (.covered .firstNegative ⟨43201331, 43620762⟩ ⟨738591600, 739648849⟩) (.covered
    .firstNegative ⟨43201331, 43620762⟩ ⟨739648848, 740519524⟩)) (.splitTheta 741203624
    (.covered .firstNegative ⟨43201331, 43620762⟩ ⟨740519523, 741265816⟩) (.splitTheta 741887726
    (.covered .firstNegative ⟨43201331, 43620762⟩ ⟨741265815, 741949918⟩) (.covered
    .firstNegative ⟨43201331, 43620762⟩ ⟨741949917, 742323064⟩)))))))

/-- The kernel verifies the selected residual endpoint for every rectangle. -/
theorem coverChecked : cover.check = true := by
  gerver_kernel_decide

end GerverSofa.PartE.ReplayData.Bundle014

namespace GerverSofa.PartE.ReplayData.Bundle015

/-- Verified rectangles indexed by the lower endpoints of the subdivision cells. -/
def cover : RectangleCover :=
  .splitPhi 42781900 (.splitPhi 42362470 (.splitPhi 41943040 (.splitTheta 753393068 (.splitTheta
    750967618 (.splitTheta 749972561 (.covered .firstPositive ⟨41943040, 42362471⟩ ⟨749164078,
    750034753⟩) (.covered .firstPositive ⟨41943040, 42362471⟩ ⟨750034752, 751029810⟩))
    (.splitTheta 752087057 (.covered .firstPositive ⟨41943040, 42362471⟩ ⟨751029809, 752149249⟩)
    (.covered .firstPositive ⟨41943040, 42362471⟩ ⟨752149248, 753455260⟩))) (.splitTheta
    756627003 (.splitTheta 754885653 (.covered .firstPositive ⟨41943040, 42362471⟩ ⟨753455259,
    754947845⟩) (.covered .firstPositive ⟨41943040, 42362471⟩ ⟨754947844, 756689195⟩))
    (.splitTheta 758554925 (.covered .firstPositive ⟨41943040, 42362471⟩ ⟨756689194, 758617117⟩)
    .empty))) (.splitTheta 754201552 (.splitTheta 751713910 (.splitTheta 750407898 .empty
    (.splitTheta 750967618 .empty (.splitTheta 751340764 (.splitTheta 751154191 (.covered
    .secondNegative ⟨42362470, 42781901⟩ ⟨751029809, 751216383⟩) (.covered .secondNegative
    ⟨42362470, 42781901⟩ ⟨751216382, 751402956⟩)) (.splitTheta 751527337 (.covered
    .secondNegative ⟨42362470, 42781901⟩ ⟨751402955, 751589529⟩) (.covered .secondNegative
    ⟨42362470, 42781901⟩ ⟨751589528, 751776102⟩))))) (.splitTheta 752895540 (.splitTheta
    752398012 (.splitTheta 752149248 (.splitTheta 751900483 (.covered .secondNegative ⟨42362470,
    42781901⟩ ⟨751776101, 751962675⟩) (.covered .secondNegative ⟨42362470, 42781901⟩ ⟨751962674,
    752211440⟩)) (.covered .secondNegative ⟨42362470, 42781901⟩ ⟨752211439, 752460204⟩))
    (.splitTheta 752646776 (.covered .secondNegative ⟨42362470, 42781901⟩ ⟨752460203,
    752708968⟩) (.covered .secondNegative ⟨42362470, 42781901⟩ ⟨752708967, 752957732⟩)))
    (.splitTheta 753517451 (.splitTheta 753206495 (.covered .secondNegative ⟨42362470, 42781901⟩
    ⟨752957731, 753268687⟩) (.covered .secondNegative ⟨42362470, 42781901⟩ ⟨753268686,
    753579643⟩)) (.splitTheta 753828406 (.covered .firstPositive ⟨42362470, 42781901⟩
    ⟨753579642, 753890598⟩) (.covered .secondNegative ⟨42362470, 42781901⟩ ⟨753890597,
    754263744⟩))))) (.splitTheta 756751385 (.splitTheta 755507564 (.splitTheta 755010036
    (.splitTheta 754574698 (.covered .firstPositive ⟨42362470, 42781901⟩ ⟨754263743, 754636890⟩)
    (.covered .firstPositive ⟨42362470, 42781901⟩ ⟨754636889, 755072228⟩)) (.covered
    .firstPositive ⟨42362470, 42781901⟩ ⟨755072227, 755569756⟩)) (.splitTheta 756067283
    (.covered .firstPositive ⟨42362470, 42781901⟩ ⟨755569755, 756129475⟩) (.covered
    .firstPositive ⟨42362470, 42781901⟩ ⟨756129474, 756813577⟩))) (.splitTheta 757497677
    (.covered .firstPositive ⟨42362470, 42781901⟩ ⟨756813576, 757559869⟩) (.splitTheta 758368352
    (.covered .firstPositive ⟨42362470, 42781901⟩ ⟨757559868, 758430544⟩) (.splitTheta 758679307
    (.splitTheta 758554925 (.covered .firstPositive ⟨42362470, 42781901⟩ ⟨758430543, 758617117⟩)
    .empty) .empty)))))) (.splitTheta 755818519 (.splitTheta 752522394 (.splitTheta 750718854
    (.splitTheta 749848179 .empty (.splitTheta 750345707 (.splitTheta 750159134 (.splitTheta
    749972561 .empty (.covered .secondNegative ⟨42781900, 43201332⟩ ⟨750034752, 750221326⟩))
    (.covered .secondNegative ⟨42781900, 43201332⟩ ⟨750221325, 750407899⟩)) (.splitTheta
    750532280 (.covered .secondNegative ⟨42781900, 43201332⟩ ⟨750407898, 750594473⟩) (.covered
    .secondNegative ⟨42781900, 43201332⟩ ⟨750594472, 750781046⟩)))) (.splitTheta 751651719
    (.splitTheta 751154191 (.splitTheta 750905427 (.covered .secondNegative ⟨42781900, 43201332⟩
    ⟨750781045, 750967619⟩) (.covered .secondNegative ⟨42781900, 43201332⟩ ⟨750967618,
    751216383⟩)) (.splitTheta 751402955 (.covered .secondNegative ⟨42781900, 43201332⟩
    ⟨751216382, 751465147⟩) (.covered .secondNegative ⟨42781900, 43201332⟩ ⟨751465146,
    751713911⟩))) (.splitTheta 752211439 (.splitTheta 751900483 (.covered .secondNegative
    ⟨42781900, 43201332⟩ ⟨751713910, 751962675⟩) (.covered .secondNegative ⟨42781900, 43201332⟩
    ⟨751962674, 752273631⟩)) (.covered .secondNegative ⟨42781900, 43201332⟩ ⟨752273630,
    752584586⟩)))) (.splitTheta 753952788 (.splitTheta 753206495 (.splitTheta 752833349
    (.covered .secondNegative ⟨42781900, 43201332⟩ ⟨752584585, 752895541⟩) (.covered
    .secondNegative ⟨42781900, 43201332⟩ ⟨752895540, 753268687⟩)) (.splitTheta 753579642
    (.covered .secondNegative ⟨42781900, 43201332⟩ ⟨753268686, 753641834⟩) (.covered
    .secondNegative ⟨42781900, 43201332⟩ ⟨753641833, 754014980⟩))) (.splitTheta 754823462
    (.splitTheta 754388125 (.covered .secondNegative ⟨42781900, 43201332⟩ ⟨754014979,
    754450317⟩) (.covered .secondNegative ⟨42781900, 43201332⟩ ⟨754450316, 754885654⟩))
    (.splitTheta 755320991 (.covered .secondNegative ⟨42781900, 43201332⟩ ⟨754885653,
    755383183⟩) (.covered .secondNegative ⟨42781900, 43201332⟩ ⟨755383182, 755880711⟩)))))
    (.splitTheta 758865880 (.splitTheta 757559868 (.splitTheta 756937958 (.splitTheta 756378238
    (.covered .secondNegative ⟨42781900, 43201332⟩ ⟨755880710, 756440431⟩) (.covered
    .secondNegative ⟨42781900, 43201332⟩ ⟨756440430, 757000150⟩)) (.covered .secondNegative
    ⟨42781900, 43201332⟩ ⟨757000149, 757622060⟩)) (.splitTheta 758181779 (.covered
    .secondNegative ⟨42781900, 43201332⟩ ⟨757622059, 758243971⟩) (.covered .secondNegative
    ⟨42781900, 43201332⟩ ⟨758243970, 758928072⟩))) (.splitTheta 760420656 (.splitTheta 759612173
    (.covered .secondNegative ⟨42781900, 43201332⟩ ⟨758928071, 759674365⟩) (.covered
    .secondNegative ⟨42781900, 43201332⟩ ⟨759674364, 760482848⟩)) (.splitTheta 761229140
    (.covered .secondNegative ⟨42781900, 43201332⟩ ⟨760482847, 761291332⟩) (.splitTheta
    762099814 (.covered .secondNegative ⟨42781900, 43201332⟩ ⟨761291331, 762162006⟩) (.covered
    .firstPositive ⟨42781900, 43201332⟩ ⟨762162005, 762472962⟩))))))) (.splitTheta 755631946
    (.splitTheta 752584585 (.splitPhi 43620761 (.splitPhi 43201331 (.splitTheta 750656663
    (.splitTheta 749723797 (.splitTheta 749350651 (.splitTheta 749164078 (.covered
    .secondNegative ⟨43201331, 43620762⟩ ⟨749039695, 749226270⟩) (.covered .secondNegative
    ⟨43201331, 43620762⟩ ⟨749226269, 749412843⟩)) (.splitTheta 749537224 (.covered
    .secondNegative ⟨43201331, 43620762⟩ ⟨749412842, 749599416⟩) (.covered .secondNegative
    ⟨43201331, 43620762⟩ ⟨749599415, 749785989⟩))) (.splitTheta 750159134 (.splitTheta 749910370
    (.covered .secondNegative ⟨43201331, 43620762⟩ ⟨749785988, 749972562⟩) (.covered
    .secondNegative ⟨43201331, 43620762⟩ ⟨749972561, 750221326⟩)) (.splitTheta 750407898
    (.covered .secondNegative ⟨43201331, 43620762⟩ ⟨750221325, 750470090⟩) (.covered
    .secondNegative ⟨43201331, 43620762⟩ ⟨750470089, 750718855⟩)))) (.splitTheta 751527337
    (.splitTheta 751216382 (.splitTheta 750905427 (.covered .secondNegative ⟨43201331, 43620762⟩
    ⟨750718854, 750967619⟩) (.covered .secondNegative ⟨43201331, 43620762⟩ ⟨750967618,
    751278574⟩)) (.covered .secondNegative ⟨43201331, 43620762⟩ ⟨751278573, 751589529⟩))
    (.splitTheta 752211439 (.splitTheta 751838292 (.covered .secondNegative ⟨43201331, 43620762⟩
    ⟨751589528, 751900484⟩) (.covered .secondNegative ⟨43201331, 43620762⟩ ⟨751900483,
    752273631⟩)) (.covered .secondNegative ⟨43201331, 43620762⟩ ⟨752273630, 752646777⟩))))
    (.splitTheta 750470089 (.splitTheta 749226269 (.covered .firstNegative ⟨43620761, 44040193⟩
    ⟨748542167, 749288461⟩) (.splitTheta 749910370 (.covered .firstNegative ⟨43620761, 44040193⟩
    ⟨749288460, 749972562⟩) (.covered .firstNegative ⟨43620761, 44040193⟩ ⟨749972561,
    750532281⟩))) (.splitTheta 751402955 (.splitTheta 750967618 (.covered .firstNegative
    ⟨43620761, 44040193⟩ ⟨750532280, 751029810⟩) (.covered .firstNegative ⟨43620761, 44040193⟩
    ⟨751029809, 751465147⟩)) (.splitTheta 752149248 (.splitTheta 751776101 (.covered
    .firstNegative ⟨43620761, 44040193⟩ ⟨751465146, 751838293⟩) (.covered .secondNegative
    ⟨43620761, 44040193⟩ ⟨751838292, 752211440⟩)) (.covered .secondNegative ⟨43620761, 44040193⟩
    ⟨752211439, 752646777⟩))))) (.splitTheta 750345707 (.covered .firstNegative ⟨44040192,
    44459623⟩ ⟨748542167, 750407899⟩) (.splitTheta 751962674 (.covered .firstNegative ⟨44040192,
    44459623⟩ ⟨750407898, 752024866⟩) (.covered .firstNegative ⟨44040192, 44459623⟩ ⟨752024865,
    753393069⟩)))) (.splitPhi 43201331 (.splitTheta 754325934 (.splitTheta 753393068
    (.splitTheta 752957731 (.covered .secondNegative ⟨43201331, 43620762⟩ ⟨752646776,
    753019923⟩) (.covered .secondNegative ⟨43201331, 43620762⟩ ⟨753019922, 753455260⟩))
    (.splitTheta 753828406 (.covered .secondNegative ⟨43201331, 43620762⟩ ⟨753455259,
    753890598⟩) (.covered .secondNegative ⟨43201331, 43620762⟩ ⟨753890597, 754388126⟩)))
    (.splitTheta 754823462 (.covered .secondNegative ⟨43201331, 43620762⟩ ⟨754388125,
    754885654⟩) (.splitTheta 755383182 (.covered .secondNegative ⟨43201331, 43620762⟩
    ⟨754885653, 755445374⟩) (.covered .secondNegative ⟨43201331, 43620762⟩ ⟨755445373,
    756005093⟩)))) (.splitPhi 43620761 (.splitTheta 754014979 (.splitTheta 753517451
    (.splitTheta 753019922 (.covered .secondNegative ⟨43620761, 44040193⟩ ⟨752646776,
    753082114⟩) (.covered .secondNegative ⟨43620761, 44040193⟩ ⟨753082113, 753579643⟩))
    (.covered .secondNegative ⟨43620761, 44040193⟩ ⟨753579642, 754077171⟩)) (.splitTheta
    754574698 (.covered .secondNegative ⟨43620761, 44040193⟩ ⟨754077170, 754636890⟩)
    (.splitTheta 755134418 (.covered .secondNegative ⟨43620761, 44040193⟩ ⟨754636889,
    755196610⟩) (.covered .secondNegative ⟨43620761, 44040193⟩ ⟨755196609, 755818520⟩))))
    (.splitTheta 754574698 (.splitTheta 753330877 (.covered .firstNegative ⟨44040192, 44459623⟩
    ⟨752024865, 753393069⟩) (.covered .firstNegative ⟨44040192, 44459623⟩ ⟨753393068,
    754636890⟩)) (.covered .firstNegative ⟨44040192, 44459623⟩ ⟨754636889, 755694138⟩)))))
    (.splitPhi 43201331 (.splitTheta 758617116 (.splitTheta 757186722 (.splitTheta 756564812
    (.splitTheta 755942901 (.covered .secondNegative ⟨43201331, 43620762⟩ ⟨755445373,
    756005093⟩) (.covered .secondNegative ⟨43201331, 43620762⟩ ⟨756005092, 756627004⟩))
    (.covered .secondNegative ⟨43201331, 43620762⟩ ⟨756627003, 757248914⟩)) (.splitTheta
    757870823 (.covered .secondNegative ⟨43201331, 43620762⟩ ⟨757248913, 757933016⟩) (.covered
    .secondNegative ⟨43201331, 43620762⟩ ⟨757933015, 758679308⟩))) (.splitTheta 760234083
    (.splitTheta 759425600 (.covered .secondNegative ⟨43201331, 43620762⟩ ⟨758679307,
    759487792⟩) (.covered .secondNegative ⟨43201331, 43620762⟩ ⟨759487791, 760296275⟩))
    (.splitTheta 761104758 (.covered .secondNegative ⟨43201331, 43620762⟩ ⟨760296274,
    761166950⟩) (.splitTheta 762037623 (.covered .secondNegative ⟨43201331, 43620762⟩
    ⟨761166949, 762099815⟩) (.covered .secondNegative ⟨43201331, 43620762⟩ ⟨762099814,
    762472962⟩))))) (.splitPhi 43620761 (.splitTheta 758679307 (.splitTheta 757124531
    (.splitTheta 756440430 (.splitTheta 755756328 (.covered .secondNegative ⟨43620761, 44040193⟩
    ⟨755196609, 755818520⟩) (.covered .secondNegative ⟨43620761, 44040193⟩ ⟨755818519,
    756502622⟩)) (.covered .secondNegative ⟨43620761, 44040193⟩ ⟨756502621, 757186723⟩))
    (.splitTheta 757870823 (.covered .secondNegative ⟨43620761, 44040193⟩ ⟨757186722,
    757933016⟩) (.covered .secondNegative ⟨43620761, 44040193⟩ ⟨757933015, 758741499⟩)))
    (.splitTheta 760420656 (.splitTheta 759549982 (.covered .secondNegative ⟨43620761, 44040193⟩
    ⟨758741498, 759612174⟩) (.covered .secondNegative ⟨43620761, 44040193⟩ ⟨759612173,
    760482848⟩)) (.splitTheta 761353522 (.covered .secondNegative ⟨43620761, 44040193⟩
    ⟨760482847, 761415714⟩) (.splitTheta 762348579 (.covered .secondNegative ⟨43620761,
    44040193⟩ ⟨761415713, 762410771⟩) .empty)))) (.splitTheta 759052453 (.splitTheta 757373295
    (.splitTheta 756564812 (.covered .firstNegative ⟨44040192, 44459623⟩ ⟨755694137, 756627004⟩)
    (.covered .firstNegative ⟨44040192, 44459623⟩ ⟨756627003, 757435487⟩)) (.splitTheta
    758181779 (.covered .secondNegative ⟨44040192, 44459623⟩ ⟨757435486, 758243971⟩) (.covered
    .secondNegative ⟨44040192, 44459623⟩ ⟨758243970, 759114645⟩))) (.splitTheta 760980376
    (.splitTheta 759985319 (.covered .secondNegative ⟨44040192, 44459623⟩ ⟨759114644,
    760047511⟩) (.covered .secondNegative ⟨44040192, 44459623⟩ ⟨760047510, 761042568⟩))
    (.splitTheta 762037623 (.covered .secondNegative ⟨44040192, 44459623⟩ ⟨761042567,
    762099815⟩) (.covered .secondNegative ⟨44040192, 44459623⟩ ⟨762099814, 762472962⟩)))))))

/-- The kernel verifies the selected residual endpoint for every rectangle. -/
theorem coverChecked : cover.check = true := by
  gerver_kernel_decide

end GerverSofa.PartE.ReplayData.Bundle015

namespace GerverSofa.PartE.ReplayData.Bundle016

/-- Verified rectangles indexed by the lower endpoints of the subdivision cells. -/
def cover : RectangleCover :=
  .splitPhi 42572185 (.splitTheta 745681379 (.splitPhi 42152755 (.splitPhi 41943040 (.splitTheta
    743597979 (.splitTheta 743380311 (.splitPhi 41523609 .empty (.covered .firstPositive
    ⟨41943040, 42152756⟩ ⟨742447445, 743411407⟩)) (.covered .firstPositive ⟨41943040, 42152756⟩
    ⟨743411406, 743629076⟩)) (.splitTheta 744499749 .empty (.splitTheta 745121660 (.splitTheta
    744748514 (.splitTheta 744561940 .empty (.covered .firstPositive ⟨41943040, 42362471⟩
    ⟨744624131, 744810706⟩)) (.splitTheta 744935087 (.covered .firstPositive ⟨41943040,
    42362471⟩ ⟨744810705, 744997279⟩) (.covered .firstPositive ⟨41943040, 42362471⟩ ⟨744997278,
    745183852⟩))) (.splitTheta 745370424 (.covered .firstPositive ⟨41943040, 42362471⟩
    ⟨745183851, 745432616⟩) (.covered .firstPositive ⟨41943040, 42362471⟩ ⟨745432615,
    745743571⟩))))) (.splitTheta 743162642 (.splitTheta 742758400 (.covered .firstPositive
    ⟨42152755, 42362471⟩ ⟨742447445, 742789497⟩) (.covered .firstPositive ⟨42152755, 42362471⟩
    ⟨742789496, 743193738⟩)) (.splitTheta 743597979 (.covered .firstPositive ⟨42152755,
    42362471⟩ ⟨743193737, 743629076⟩) .empty))) (.splitPhi 42362470 (.splitTheta 743908934
    (.splitTheta 743100451 (.splitTheta 742851687 (.splitTheta 742634018 (.covered
    .secondNegative ⟨42362470, 42572186⟩ ⟨742447445, 742665115⟩) (.covered .secondNegative
    ⟨42362470, 42572186⟩ ⟨742665114, 742882783⟩)) (.covered .secondNegative ⟨42362470, 42572186⟩
    ⟨742882782, 743131547⟩)) (.splitTheta 743629075 (.splitTheta 743349215 (.covered
    .secondNegative ⟨42362470, 42572186⟩ ⟨743131546, 743380312⟩) (.covered .secondNegative
    ⟨42362470, 42572186⟩ ⟨743380311, 743660171⟩)) (.covered .secondNegative ⟨42362470, 42572186⟩
    ⟨743660170, 743940031⟩))) (.splitTheta 744903991 (.splitTheta 744561940 (.splitTheta
    744219890 (.covered .secondNegative ⟨42362470, 42572186⟩ ⟨743940030, 744250986⟩) (.covered
    .secondNegative ⟨42362470, 42572186⟩ ⟨744250985, 744593037⟩)) (.covered .secondNegative
    ⟨42362470, 42572186⟩ ⟨744593036, 744935088⟩)) (.splitTheta 745277137 (.covered
    .secondNegative ⟨42362470, 42572186⟩ ⟨744935087, 745308234⟩) (.covered .secondNegative
    ⟨42362470, 42572186⟩ ⟨745308233, 745712476⟩)))) (.splitTheta 744126603 (.splitTheta
    743193737 (.splitTheta 742913878 (.splitTheta 742665114 (.covered .secondNegative ⟨42572185,
    42781901⟩ ⟨742447445, 742696210⟩) (.covered .secondNegative ⟨42572185, 42781901⟩ ⟨742696209,
    742944974⟩)) (.covered .secondNegative ⟨42572185, 42781901⟩ ⟨742944973, 743224834⟩))
    (.splitTheta 743784552 (.splitTheta 743473597 (.covered .secondNegative ⟨42572185, 42781901⟩
    ⟨743224833, 743504694⟩) (.covered .secondNegative ⟨42572185, 42781901⟩ ⟨743504693,
    743815649⟩)) (.covered .secondNegative ⟨42572185, 42781901⟩ ⟨743815648, 744157700⟩)))
    (.splitTheta 744841800 (.splitTheta 744468654 (.covered .secondNegative ⟨42572185, 42781901⟩
    ⟨744157699, 744499750⟩) (.covered .secondNegative ⟨42572185, 42781901⟩ ⟨744499749,
    744872897⟩)) (.splitTheta 745246042 (.covered .secondNegative ⟨42572185, 42781901⟩
    ⟨744872896, 745277138⟩) (.covered .secondNegative ⟨42572185, 42781901⟩ ⟨745277137,
    745712476⟩)))))) (.splitPhi 42362470 (.splitPhi 41943040 (.splitTheta 747298346 (.splitTheta
    746365481 (.splitTheta 745992334 (.covered .firstPositive ⟨41943040, 42362471⟩ ⟨745743570,
    746054526⟩) (.covered .firstPositive ⟨41943040, 42362471⟩ ⟨746054525, 746427673⟩))
    (.splitTheta 746800818 (.covered .firstPositive ⟨41943040, 42362471⟩ ⟨746427672, 746863010⟩)
    (.covered .firstPositive ⟨41943040, 42362471⟩ ⟨746863009, 747360538⟩))) (.splitTheta
    747858066 (.covered .firstPositive ⟨41943040, 42362471⟩ ⟨747360537, 747920258⟩) (.splitTheta
    748542167 (.covered .firstPositive ⟨41943040, 42362471⟩ ⟨747920257, 748604359⟩) (.covered
    .firstPositive ⟨41943040, 42362471⟩ ⟨748604358, 749164079⟩)))) (.splitTheta 747609301
    (.splitTheta 746583149 (.splitTheta 746116716 (.covered .secondNegative ⟨42362470, 42572186⟩
    ⟨745712475, 746147813⟩) (.covered .secondNegative ⟨42362470, 42572186⟩ ⟨746147812,
    746614246⟩)) (.splitTheta 747080678 (.covered .secondNegative ⟨42362470, 42572186⟩
    ⟨746614245, 747111774⟩) (.covered .secondNegative ⟨42362470, 42572186⟩ ⟨747111773,
    747640398⟩))) (.splitTheta 748169021 (.covered .secondNegative ⟨42362470, 42572186⟩
    ⟨747640397, 748200117⟩) (.splitTheta 748604358 (.splitTheta 748573263 (.covered
    .firstPositive ⟨42362470, 42572186⟩ ⟨748200116, 748604359⟩) .empty) .empty)))) (.splitTheta
    747173964 (.splitTheta 746645340 (.splitTheta 746147812 (.covered .secondNegative ⟨42572185,
    42781901⟩ ⟨745712475, 746178908⟩) (.covered .secondNegative ⟨42572185, 42781901⟩ ⟨746178907,
    746676437⟩)) (.covered .secondNegative ⟨42572185, 42781901⟩ ⟨746676436, 747205061⟩))
    (.splitTheta 748324498 (.splitTheta 747733684 (.covered .secondNegative ⟨42572185, 42781901⟩
    ⟨747205060, 747764780⟩) (.covered .secondNegative ⟨42572185, 42781901⟩ ⟨747764779,
    748355595⟩)) (.splitTheta 748666549 (.splitTheta 748573263 (.covered .secondNegative
    ⟨42572185, 42781901⟩ ⟨748355594, 748604359⟩) .empty) .empty))))) (.splitTheta 745867952
    (.splitPhi 42781900 (.splitTheta 744157699 (.splitTheta 743131546 (.splitTheta 742820591
    (.splitTheta 742540732 (.covered .secondNegative ⟨42781900, 42991617⟩ ⟨742323063,
    742571828⟩) (.covered .secondNegative ⟨42781900, 42991617⟩ ⟨742571827, 742851688⟩))
    (.covered .secondNegative ⟨42781900, 42991617⟩ ⟨742851687, 743162643⟩)) (.splitTheta
    743784552 (.splitTheta 743442502 (.covered .secondNegative ⟨42781900, 42991617⟩ ⟨743162642,
    743473598⟩) (.covered .secondNegative ⟨42781900, 42991617⟩ ⟨743473597, 743815649⟩))
    (.covered .secondNegative ⟨42781900, 42991617⟩ ⟨743815648, 744188795⟩))) (.splitTheta
    744966182 (.splitTheta 744561940 (.covered .secondNegative ⟨42781900, 42991617⟩ ⟨744188794,
    744593037⟩) (.covered .secondNegative ⟨42781900, 42991617⟩ ⟨744593036, 744997279⟩))
    (.splitTheta 745401519 (.covered .secondNegative ⟨42781900, 42991617⟩ ⟨744997278,
    745432616⟩) (.covered .secondNegative ⟨42781900, 42991617⟩ ⟨745432615, 745899049⟩))))
    (.splitPhi 42991616 (.splitTheta 744219890 (.splitTheta 743100451 (.splitTheta 742727305
    (.covered .firstNegative ⟨42991616, 43201332⟩ ⟨742323063, 742758401⟩) (.covered
    .firstNegative ⟨42991616, 43201332⟩ ⟨742758400, 743131547⟩)) (.splitTheta 743815648
    (.splitTheta 743442502 (.covered .firstNegative ⟨42991616, 43201332⟩ ⟨743131546, 743473598⟩)
    (.covered .secondNegative ⟨42991616, 43201332⟩ ⟨743473597, 743846744⟩)) (.covered
    .secondNegative ⟨42991616, 43201332⟩ ⟨743846743, 744250986⟩))) (.splitTheta 745121660
    (.splitTheta 744655227 (.covered .secondNegative ⟨42991616, 43201332⟩ ⟨744250985,
    744686323⟩) (.covered .secondNegative ⟨42991616, 43201332⟩ ⟨744686322, 745152756⟩))
    (.splitTheta 745619188 (.covered .secondNegative ⟨42991616, 43201332⟩ ⟨745152755,
    745650285⟩) (.covered .secondNegative ⟨42991616, 43201332⟩ ⟨745650284, 746178908⟩))))
    (.splitTheta 743940030 (.splitTheta 743193737 (.splitTheta 742758400 (.covered
    .firstNegative ⟨43201331, 43620762⟩ ⟨742323063, 742820592⟩) (.covered .firstNegative
    ⟨43201331, 43620762⟩ ⟨742820591, 743255929⟩)) (.splitTheta 743566884 (.covered
    .firstNegative ⟨43201331, 43620762⟩ ⟨743255928, 743629076⟩) (.covered .firstNegative
    ⟨43201331, 43620762⟩ ⟨743629075, 744002222⟩))) (.splitTheta 744935087 (.splitTheta 744499749
    (.splitTheta 744250985 (.covered .firstNegative ⟨43201331, 43620762⟩ ⟨744002221, 744313177⟩)
    (.covered .firstNegative ⟨43201331, 43620762⟩ ⟨744313176, 744561941⟩)) (.splitTheta
    744748514 (.covered .firstNegative ⟨43201331, 43620762⟩ ⟨744561940, 744810706⟩) (.covered
    .firstNegative ⟨43201331, 43620762⟩ ⟨744810705, 744997279⟩))) (.splitTheta 745370424
    (.splitTheta 745121660 (.covered .firstNegative ⟨43201331, 43620762⟩ ⟨744997278, 745183852⟩)
    .empty) .empty))))) (.splitPhi 42991616 (.splitPhi 42781900 (.splitTheta 747484919
    (.splitTheta 746894104 (.splitTheta 746365481 (.covered .secondNegative ⟨42781900, 42991617⟩
    ⟨745899048, 746396577⟩) (.covered .secondNegative ⟨42781900, 42991617⟩ ⟨746396576,
    746925201⟩)) (.covered .secondNegative ⟨42781900, 42991617⟩ ⟨746925200, 747516016⟩))
    (.splitTheta 748013543 (.splitTheta 747733684 (.splitTheta 747640397 (.covered
    .secondNegative ⟨42781900, 42991617⟩ ⟨747516015, 747671494⟩) .empty) .empty) .empty))
    (.splitTheta 746707531 (.splitTheta 746147812 (.covered .secondNegative ⟨42991616, 43201332⟩
    ⟨745650284, 746178908⟩) (.covered .secondNegative ⟨42991616, 43201332⟩ ⟨746178907,
    746738628⟩)) (.splitTheta 747298346 (.covered .secondNegative ⟨42991616, 43201332⟩
    ⟨746738627, 747329443⟩) (.splitTheta 747671493 (.splitTheta 747640397 (.covered
    .secondNegative ⟨42991616, 43201332⟩ ⟨747329442, 747671494⟩) .empty) .empty)))) (.splitTheta
    747142869 (.splitPhi 43201331 (.splitTheta 746707531 (.splitTheta 746241099 .empty (.covered
    .secondNegative ⟨43201331, 43411047⟩ ⟨746272194, 746738628⟩)) .empty) (.splitTheta 746707531
    (.splitTheta 746241099 .empty (.covered .firstNegative ⟨43411046, 43620762⟩ ⟨746272194,
    746738628⟩)) .empty)) (.splitPhi 43201331 .empty (.splitPhi 43620761 (.splitTheta 747484919
    .empty (.splitTheta 748417785 (.covered .firstNegative ⟨43620761, 44040193⟩ ⟨747547110,
    748479977⟩) .empty)) (.splitTheta 747484919 .empty (.covered .firstNegative ⟨44040192,
    44459623⟩ ⟨747547110, 748542168⟩)))))))

/-- The kernel verifies the selected residual endpoint for every rectangle. -/
theorem coverChecked : cover.check = true := by
  gerver_kernel_decide

end GerverSofa.PartE.ReplayData.Bundle016

namespace GerverSofa.PartE.ReplayData.Bundle017

/-- Verified rectangles indexed by the lower endpoints of the subdivision cells. -/
def cover : RectangleCover :=
  .splitPhi 42100326 (.splitPhi 42074112 (.splitPhi 42047897 (.splitPhi 41995468 (.splitPhi
    41943040 (.splitTheta 732434687 (.covered .firstPositive ⟨41943040, 41995469⟩ ⟨732248114,
    732442462⟩) (.covered .firstPositive ⟨41943040, 41995469⟩ ⟨732442461, 732496879⟩))
    (.splitTheta 732380270 (.splitTheta 732325853 (.splitTheta 732279209 (.covered
    .firstPositive ⟨41995468, 42047898⟩ ⟨732248114, 732286984⟩) (.covered .firstPositive
    ⟨41995468, 42047898⟩ ⟨732286983, 732333628⟩)) (.covered .firstPositive ⟨41995468, 42047898⟩
    ⟨732333627, 732388045⟩)) (.splitTheta 732442461 (.covered .firstPositive ⟨41995468,
    42047898⟩ ⟨732388044, 732450236⟩) (.covered .firstPositive ⟨41995468, 42047898⟩ ⟨732450235,
    732496879⟩)))) (.splitTheta 732368609 (.splitTheta 732294757 (.splitTheta 732267549
    (.covered .firstPositive ⟨42047897, 42074113⟩ ⟨732248114, 732271437⟩) (.covered
    .firstPositive ⟨42047897, 42074113⟩ ⟨732271436, 732298645⟩)) (.splitTheta 732329740
    (.covered .firstPositive ⟨42047897, 42074113⟩ ⟨732298644, 732333628⟩) (.covered
    .firstPositive ⟨42047897, 42074113⟩ ⟨732333627, 732372497⟩))) (.splitTheta 732415252
    (.covered .firstPositive ⟨42047897, 42074113⟩ ⟨732372496, 732419140⟩) (.splitTheta 732469670
    (.covered .firstPositive ⟨42047897, 42074113⟩ ⟨732419139, 732473557⟩) (.covered
    .firstPositive ⟨42047897, 42074113⟩ ⟨732473556, 732496879⟩))))) (.splitTheta 732376383
    (.splitTheta 732312248 (.splitTheta 732286983 (.splitTheta 732265605 (.covered
    .firstPositive ⟨42074112, 42087220⟩ ⟨732248114, 732267550⟩) (.covered .firstPositive
    ⟨42074112, 42087220⟩ ⟨732267549, 732288928⟩)) (.covered .firstPositive ⟨42074112, 42087220⟩
    ⟨732288927, 732314193⟩)) (.splitTheta 732341401 (.covered .firstPositive ⟨42074112,
    42087220⟩ ⟨732314192, 732343345⟩) (.covered .firstPositive ⟨42074112, 42087220⟩ ⟨732343344,
    732378327⟩))) (.splitTheta 732415252 (.covered .firstPositive ⟨42074112, 42087220⟩
    ⟨732378326, 732417197⟩) (.splitTheta 732461896 (.covered .firstPositive ⟨42074112, 42087220⟩
    ⟨732417196, 732463840⟩) (.covered .firstPositive ⟨42074112, 42087220⟩ ⟨732463839,
    732496879⟩))))) (.splitPhi 42087219 (.splitTheta 732360835 (.splitTheta 732296701
    (.splitTheta 732279209 (.splitTheta 732261718 (.covered .secondNegative ⟨42087219, 42100327⟩
    ⟨732248114, 732263663⟩) (.covered .secondNegative ⟨42087219, 42100327⟩ ⟨732263662,
    732281154⟩)) (.covered .secondNegative ⟨42087219, 42100327⟩ ⟨732281153, 732298645⟩))
    (.splitTheta 732337514 (.splitTheta 732316135 (.covered .secondNegative ⟨42087219, 42100327⟩
    ⟨732298644, 732318080⟩) (.covered .secondNegative ⟨42087219, 42100327⟩ ⟨732318079,
    732339458⟩)) (.covered .secondNegative ⟨42087219, 42100327⟩ ⟨732339457, 732362780⟩)))
    (.splitTheta 732436631 (.splitTheta 732409422 (.splitTheta 732384157 (.covered
    .secondNegative ⟨42087219, 42100327⟩ ⟨732362779, 732386101⟩) (.covered .secondNegative
    ⟨42087219, 42100327⟩ ⟨732386100, 732411366⟩)) (.covered .secondNegative ⟨42087219, 42100327⟩
    ⟨732411365, 732438575⟩)) (.splitTheta 732465783 (.covered .secondNegative ⟨42087219,
    42100327⟩ ⟨732438574, 732467727⟩) (.covered .secondNegative ⟨42087219, 42100327⟩ ⟨732467726,
    732496879⟩)))) (.splitTheta 732374440 (.splitTheta 732304475 (.splitTheta 732283096
    (.splitTheta 732263662 (.covered .secondNegative ⟨42100326, 42113434⟩ ⟨732248114,
    732265606⟩) (.covered .secondNegative ⟨42100326, 42113434⟩ ⟨732265605, 732285041⟩))
    (.covered .secondNegative ⟨42100326, 42113434⟩ ⟨732285040, 732306419⟩)) (.splitTheta
    732349174 (.splitTheta 732325853 (.covered .secondNegative ⟨42100326, 42113434⟩ ⟨732306418,
    732327797⟩) (.covered .secondNegative ⟨42100326, 42113434⟩ ⟨732327796, 732351119⟩))
    (.covered .secondNegative ⟨42100326, 42113434⟩ ⟨732351118, 732376384⟩))) (.splitTheta
    732430800 (.splitTheta 732401648 (.covered .secondNegative ⟨42100326, 42113434⟩ ⟨732376383,
    732403593⟩) (.covered .secondNegative ⟨42100326, 42113434⟩ ⟨732403592, 732432745⟩))
    (.splitTheta 732461896 (.covered .secondNegative ⟨42100326, 42113434⟩ ⟨732432744,
    732463840⟩) (.covered .secondNegative ⟨42100326, 42113434⟩ ⟨732463839, 732496879⟩))))))
    (.splitPhi 42126540 (.splitPhi 42113433 (.splitTheta 732362779 (.splitTheta 732310305
    (.splitTheta 732286983 (.splitTheta 732265605 (.covered .secondNegative ⟨42113433, 42126541⟩
    ⟨732248114, 732267550⟩) (.covered .secondNegative ⟨42113433, 42126541⟩ ⟨732267549,
    732288928⟩)) (.covered .secondNegative ⟨42113433, 42126541⟩ ⟨732288927, 732312249⟩))
    (.splitTheta 732335570 (.covered .secondNegative ⟨42113433, 42126541⟩ ⟨732312248,
    732337515⟩) (.covered .secondNegative ⟨42113433, 42126541⟩ ⟨732337514, 732364723⟩)))
    (.splitTheta 732423026 (.splitTheta 732391931 (.covered .secondNegative ⟨42113433, 42126541⟩
    ⟨732364722, 732393875⟩) (.covered .secondNegative ⟨42113433, 42126541⟩ ⟨732393874,
    732424971⟩)) (.splitTheta 732456065 (.covered .secondNegative ⟨42113433, 42126541⟩
    ⟨732424970, 732458010⟩) (.splitTheta 732491048 (.covered .secondNegative ⟨42113433,
    42126541⟩ ⟨732458009, 732492992⟩) .empty)))) (.splitTheta 732378326 (.splitTheta 732321966
    (.splitTheta 732273379 (.covered .firstNegative ⟨42126540, 42139649⟩ ⟨732248114, 732275324⟩)
    (.splitTheta 732296701 (.covered .firstNegative ⟨42126540, 42139649⟩ ⟨732275323, 732298645⟩)
    (.covered .secondNegative ⟨42126540, 42139649⟩ ⟨732298644, 732323910⟩))) (.splitTheta
    732349174 (.covered .secondNegative ⟨42126540, 42139649⟩ ⟨732323909, 732351119⟩) (.covered
    .secondNegative ⟨42126540, 42139649⟩ ⟨732351118, 732380271⟩))) (.splitTheta 732444404
    (.splitTheta 732409422 (.covered .secondNegative ⟨42126540, 42139649⟩ ⟨732380270,
    732411366⟩) (.covered .secondNegative ⟨42126540, 42139649⟩ ⟨732411365, 732446349⟩))
    (.splitTheta 732481330 (.covered .secondNegative ⟨42126540, 42139649⟩ ⟨732446348,
    732483275⟩) .empty)))) (.splitPhi 42139648 (.splitTheta 732358892 (.splitTheta 732306418
    (.covered .firstNegative ⟨42139648, 42152756⟩ ⟨732248114, 732308363⟩) (.covered
    .firstNegative ⟨42139648, 42152756⟩ ⟨732308362, 732360836⟩)) (.splitTheta 732442461
    (.splitTheta 732403592 (.covered .firstNegative ⟨42139648, 42152756⟩ ⟨732360835, 732405536⟩)
    (.covered .firstNegative ⟨42139648, 42152756⟩ ⟨732405535, 732444405⟩)) (.splitTheta
    732481330 (.covered .secondNegative ⟨42139648, 42152756⟩ ⟨732444404, 732483275⟩) .empty)))
    (.splitPhi 42178969 (.splitPhi 42152755 (.splitTheta 732368609 (.splitTheta 732314192 .empty
    (.covered .firstNegative ⟨42152755, 42178970⟩ ⟨732318079, 732372497⟩)) (.splitTheta
    732415252 (.covered .firstNegative ⟨42152755, 42178970⟩ ⟨732372496, 732419140⟩) (.splitTheta
    732458009 (.covered .firstNegative ⟨42152755, 42178970⟩ ⟨732419139, 732461897⟩) (.covered
    .firstNegative ⟨42152755, 42178970⟩ ⟨732461896, 732496879⟩)))) (.splitTheta 732438574
    (.splitTheta 732314192 .empty (.covered .firstNegative ⟨42178969, 42205185⟩ ⟨732318079,
    732442462⟩)) (.covered .firstNegative ⟨42178969, 42205185⟩ ⟨732442461, 732496879⟩)))
    (.splitPhi 42205184 (.splitTheta 732380270 (.covered .firstNegative ⟨42205184, 42257613⟩
    ⟨732248114, 732388045⟩) (.covered .firstNegative ⟨42205184, 42257613⟩ ⟨732388044,
    732496879⟩)) (.splitPhi 42257612 (.splitTheta 732403592 (.covered .firstNegative ⟨42257612,
    42362471⟩ ⟨732248114, 732419140⟩) (.covered .firstNegative ⟨42257612, 42362471⟩ ⟨732419139,
    732496879⟩)) (.splitPhi 42362470 (.splitTheta 732434687 (.covered .firstNegative ⟨42362470,
    42572186⟩ ⟨732248114, 732465784⟩) .empty) (.splitPhi 42572185 (.covered .firstNegative
    ⟨42572185, 42781901⟩ ⟨732248114, 732496879⟩) (.splitPhi 42781900 (.covered .firstNegative
    ⟨42781900, 43201332⟩ ⟨732123732, 732372497⟩) (.covered .firstNegative ⟨43201331, 43620762⟩
    ⟨732123732, 732372497⟩)))))))))

/-- The kernel verifies the selected residual endpoint for every rectangle. -/
theorem coverChecked : cover.check = true := by
  gerver_kernel_decide

end GerverSofa.PartE.ReplayData.Bundle017

namespace GerverSofa.PartE.ReplayData.Bundle018

/-- Verified rectangles indexed by the lower endpoints of the subdivision cells. -/
def cover : RectangleCover :=
  .splitPhi 42100326 (.splitPhi 42047897 (.splitPhi 41995468 (.splitPhi 41943040 (.splitPhi
    41733324 (.splitPhi 41523609 (.splitPhi 41104179 (.covered .firstPositive ⟨41104179,
    41523610⟩ ⟨732621260, 733118790⟩) (.covered .firstPositive ⟨41523609, 41733325⟩ ⟨732621260,
    733118790⟩)) (.splitTheta 732838929 .empty (.splitTheta 732963311 .empty (.splitTheta
    733056598 (.covered .firstPositive ⟨41733324, 41943041⟩ ⟨732994406, 733087694⟩) .empty))))
    (.splitTheta 732722321 (.covered .firstPositive ⟨41943040, 41995469⟩ ⟨732496878, 732730096⟩)
    (.splitTheta 732823381 (.splitTheta 732815607 (.covered .firstPositive ⟨41943040, 41995469⟩
    ⟨732730095, 732823382⟩) .empty) .empty))) (.splitTheta 732660130 (.splitTheta 732566843
    (.covered .firstPositive ⟨41995468, 42047898⟩ ⟨732496878, 732574618⟩) (.covered
    .firstPositive ⟨41995468, 42047898⟩ ⟨732574617, 732667905⟩)) (.splitTheta 732768964
    (.covered .firstPositive ⟨41995468, 42047898⟩ ⟨732667904, 732776739⟩) (.splitTheta 732815607
    (.covered .firstPositive ⟨41995468, 42047898⟩ ⟨732776738, 732823382⟩) .empty))))
    (.splitTheta 732726208 (.splitTheta 732636808 (.splitTheta 732559069 (.covered
    .firstPositive ⟨42047897, 42074113⟩ ⟨732496878, 732562957⟩) (.covered .firstPositive
    ⟨42047897, 42074113⟩ ⟨732562956, 732640696⟩)) (.covered .firstPositive ⟨42047897, 42074113⟩
    ⟨732640695, 732730096⟩)) (.splitTheta 732831155 (.covered .firstPositive ⟨42047897,
    42074113⟩ ⟨732730095, 732835043⟩) (.splitTheta 732951650 (.covered .firstPositive ⟨42047897,
    42074113⟩ ⟨732835042, 732955538⟩) (.splitTheta 732974972 (.covered .firstPositive ⟨42047897,
    42074113⟩ ⟨732955537, 732978860⟩) .empty))))) (.splitTheta 732656243 (.splitPhi 42074112
    (.splitTheta 732553239 (.covered .firstPositive ⟨42074112, 42087220⟩ ⟨732496878, 732555183⟩)
    (.splitTheta 732590165 (.splitTheta 732574617 (.covered .firstPositive ⟨42074112, 42087220⟩
    ⟨732555182, 732576561⟩) .empty) (.splitTheta 732621260 .empty (.splitTheta 732632921 .empty
    (.splitTheta 732644582 (.covered .firstPositive ⟨42074112, 42100327⟩ ⟨732636808, 732648470⟩)
    (.covered .firstPositive ⟨42074112, 42100327⟩ ⟨732648469, 732660131⟩)))))) (.splitPhi
    42087219 (.splitTheta 732529917 (.covered .secondNegative ⟨42087219, 42100327⟩ ⟨732496878,
    732531862⟩) (.splitTheta 732566843 (.covered .secondNegative ⟨42087219, 42100327⟩
    ⟨732531861, 732568788⟩) (.splitTheta 732574617 (.covered .firstPositive ⟨42087219, 42100327⟩
    ⟨732568787, 732576561⟩) .empty))) (.splitTheta 732545465 (.splitTheta 732531861 (.splitTheta
    731779738 (.covered .firstNegative ⟨42100326, 42113434⟩ ⟨731773907, 731781682⟩) (.covered
    .secondNegative ⟨42100326, 42113434⟩ ⟨732496878, 732533805⟩)) (.splitTheta 732537691
    (.covered .secondNegative ⟨42100326, 42113434⟩ ⟨732533804, 732539635⟩) .empty)) .empty)))
    (.splitPhi 42074112 (.splitTheta 732823381 (.splitTheta 732730095 (.splitTheta 732687338
    (.splitTheta 732671790 (.covered .firstPositive ⟨42074112, 42100327⟩ ⟨732660130, 732675678⟩)
    (.covered .firstPositive ⟨42074112, 42100327⟩ ⟨732675677, 732691226⟩)) (.splitTheta
    732706773 (.covered .firstPositive ⟨42074112, 42100327⟩ ⟨732691225, 732710661⟩) (.covered
    .firstPositive ⟨42074112, 42100327⟩ ⟨732710660, 732733982⟩))) (.splitTheta 732788399
    (.splitTheta 732757303 (.covered .firstPositive ⟨42074112, 42100327⟩ ⟨732733981, 732761191⟩)
    (.covered .firstPositive ⟨42074112, 42100327⟩ ⟨732761190, 732792287⟩)) (.covered
    .firstPositive ⟨42074112, 42100327⟩ ⟨732792286, 732827269⟩))) (.splitTheta 732908894
    (.splitTheta 732862251 (.covered .firstPositive ⟨42074112, 42100327⟩ ⟨732827268, 732866138⟩)
    (.covered .firstPositive ⟨42074112, 42100327⟩ ⟨732866137, 732912782⟩)) (.splitTheta
    732963311 (.covered .firstPositive ⟨42074112, 42100327⟩ ⟨732912781, 732967199⟩) (.splitTheta
    732974972 (.covered .firstPositive ⟨42074112, 42100327⟩ ⟨732967198, 732978860⟩) .empty))))
    (.splitTheta 732831155 (.splitTheta 732741755 (.splitTheta 732702886 (.splitTheta 732679564
    (.splitTheta 732667904 .empty (.covered .secondNegative ⟨42100326, 42126541⟩ ⟨732671790,
    732683452⟩)) (.splitTheta 732691225 (.covered .secondNegative ⟨42100326, 42126541⟩
    ⟨732683451, 732695113⟩) (.covered .secondNegative ⟨42100326, 42126541⟩ ⟨732695112,
    732706774⟩))) (.splitTheta 732726208 (.splitTheta 732714547 (.covered .secondNegative
    ⟨42100326, 42126541⟩ ⟨732706773, 732718435⟩) (.covered .secondNegative ⟨42100326, 42126541⟩
    ⟨732718434, 732730096⟩)) (.covered .secondNegative ⟨42100326, 42126541⟩ ⟨732730095,
    732745643⟩))) (.splitTheta 732792286 (.splitTheta 732772851 (.splitTheta 732757303 (.covered
    .secondNegative ⟨42100326, 42126541⟩ ⟨732745642, 732761191⟩) (.covered .secondNegative
    ⟨42100326, 42126541⟩ ⟨732761190, 732776739⟩)) (.covered .secondNegative ⟨42100326, 42126541⟩
    ⟨732776738, 732796174⟩)) (.splitTheta 732811720 (.covered .secondNegative ⟨42100326,
    42126541⟩ ⟨732796173, 732815608⟩) (.covered .secondNegative ⟨42100326, 42126541⟩ ⟨732815607,
    732835043⟩)))) (.splitTheta 732905007 (.splitTheta 732877798 (.splitTheta 732854477
    (.covered .secondNegative ⟨42100326, 42126541⟩ ⟨732835042, 732858365⟩) (.covered
    .secondNegative ⟨42100326, 42126541⟩ ⟨732858364, 732881686⟩)) (.covered .secondNegative
    ⟨42100326, 42126541⟩ ⟨732881685, 732908895⟩)) (.splitTheta 732932215 (.covered
    .secondNegative ⟨42100326, 42126541⟩ ⟨732908894, 732936103⟩) (.splitTheta 732963311
    (.covered .secondNegative ⟨42100326, 42126541⟩ ⟨732936102, 732967199⟩) (.covered
    .secondNegative ⟨42100326, 42126541⟩ ⟨732967198, 732994407⟩)))))))) (.splitPhi 42152755
    (.splitTheta 732737868 (.splitTheta 732574617 (.splitPhi 42113433 (.splitTheta 732533804
    (.splitTheta 731779738 (.covered .firstNegative ⟨42113433, 42126541⟩ ⟨731773907, 731781682⟩)
    (.covered .secondNegative ⟨42113433, 42126541⟩ ⟨732496878, 732535749⟩)) .empty) (.splitPhi
    42126540 .empty (.splitTheta 732524087 (.covered .firstNegative ⟨42152755, 42178970⟩
    ⟨732496878, 732527975⟩) (.splitTheta 732551295 (.covered .firstNegative ⟨42152755, 42178970⟩
    ⟨732527974, 732555183⟩) (.covered .firstNegative ⟨42152755, 42178970⟩ ⟨732555182,
    732578505⟩))))) (.splitPhi 42126540 (.splitTheta 732660130 (.splitTheta 732613486 .empty
    (.splitTheta 732636808 (.splitTheta 732625147 (.covered .secondNegative ⟨42126540, 42152756⟩
    ⟨732617373, 732629035⟩) (.covered .secondNegative ⟨42126540, 42152756⟩ ⟨732629034,
    732640696⟩)) (.splitTheta 732648469 (.covered .secondNegative ⟨42126540, 42152756⟩
    ⟨732640695, 732652357⟩) (.covered .secondNegative ⟨42126540, 42152756⟩ ⟨732652356,
    732664018⟩)))) (.splitTheta 732702886 (.splitTheta 732687338 (.splitTheta 732671790
    (.covered .secondNegative ⟨42126540, 42152756⟩ ⟨732664017, 732675678⟩) (.covered
    .secondNegative ⟨42126540, 42152756⟩ ⟨732675677, 732691226⟩)) (.covered .secondNegative
    ⟨42126540, 42152756⟩ ⟨732691225, 732706774⟩)) (.splitTheta 732718434 (.covered
    .secondNegative ⟨42126540, 42152756⟩ ⟨732706773, 732722322⟩) (.covered .secondNegative
    ⟨42126540, 42152756⟩ ⟨732722321, 732741756⟩)))) (.splitTheta 732656243 (.splitTheta
    732609599 (.splitTheta 732594052 (.covered .firstNegative ⟨42152755, 42178970⟩ ⟨732578504,
    732597940⟩) (.covered .firstNegative ⟨42152755, 42178970⟩ ⟨732597939, 732613487⟩))
    (.splitTheta 732625147 (.covered .firstNegative ⟨42152755, 42178970⟩ ⟨732613486, 732629035⟩)
    (.splitTheta 732640695 (.covered .secondNegative ⟨42152755, 42178970⟩ ⟨732629034,
    732644583⟩) (.covered .secondNegative ⟨42152755, 42178970⟩ ⟨732644582, 732660131⟩))))
    (.splitTheta 732695112 (.splitTheta 732675677 (.covered .secondNegative ⟨42152755, 42178970⟩
    ⟨732660130, 732679565⟩) (.covered .secondNegative ⟨42152755, 42178970⟩ ⟨732679564,
    732699000⟩)) (.splitTheta 732714547 (.covered .secondNegative ⟨42152755, 42178970⟩
    ⟨732698999, 732718435⟩) (.covered .secondNegative ⟨42152755, 42178970⟩ ⟨732718434,
    732741756⟩)))))) (.splitPhi 42126540 (.splitTheta 732850590 (.splitTheta 732800059
    (.splitTheta 732776738 (.splitTheta 732757303 (.covered .secondNegative ⟨42126540, 42152756⟩
    ⟨732741755, 732761191⟩) (.covered .secondNegative ⟨42126540, 42152756⟩ ⟨732761190,
    732780626⟩)) (.covered .secondNegative ⟨42126540, 42152756⟩ ⟨732780625, 732803947⟩))
    (.splitTheta 732823381 (.covered .secondNegative ⟨42126540, 42152756⟩ ⟨732803946,
    732827269⟩) (.covered .secondNegative ⟨42126540, 42152756⟩ ⟨732827268, 732854478⟩)))
    (.splitTheta 732908894 (.splitTheta 732877798 (.covered .secondNegative ⟨42126540, 42152756⟩
    ⟨732854477, 732881686⟩) (.covered .secondNegative ⟨42126540, 42152756⟩ ⟨732881685,
    732912782⟩)) (.splitTheta 732939989 (.covered .secondNegative ⟨42126540, 42152756⟩
    ⟨732912781, 732943877⟩) (.splitTheta 732974972 (.covered .secondNegative ⟨42126540,
    42152756⟩ ⟨732943876, 732978860⟩) (.covered .secondNegative ⟨42126540, 42152756⟩ ⟨732978859,
    732994407⟩))))) (.splitTheta 732877798 (.splitTheta 732815607 (.splitTheta 732788399
    (.splitTheta 732761190 (.covered .secondNegative ⟨42152755, 42178970⟩ ⟨732741755,
    732765078⟩) (.covered .secondNegative ⟨42152755, 42178970⟩ ⟨732765077, 732792287⟩))
    (.covered .secondNegative ⟨42152755, 42178970⟩ ⟨732792286, 732819495⟩)) (.splitTheta
    732846703 (.covered .secondNegative ⟨42152755, 42178970⟩ ⟨732819494, 732850591⟩) (.covered
    .secondNegative ⟨42152755, 42178970⟩ ⟨732850590, 732881686⟩))) (.splitTheta 732947763
    (.splitTheta 732912781 (.covered .secondNegative ⟨42152755, 42178970⟩ ⟨732881685,
    732916669⟩) (.covered .secondNegative ⟨42152755, 42178970⟩ ⟨732916668, 732951651⟩))
    (.splitTheta 732986633 (.covered .secondNegative ⟨42152755, 42178970⟩ ⟨732951650,
    732990521⟩) .empty))))) (.splitPhi 42178969 (.splitTheta 732749529 (.splitTheta 732590165
    (.covered .firstNegative ⟨42178969, 42205185⟩ ⟨732496878, 732594053⟩) (.splitTheta 732675677
    (.covered .firstNegative ⟨42178969, 42205185⟩ ⟨732594052, 732679565⟩) (.covered
    .firstNegative ⟨42178969, 42205185⟩ ⟨732679564, 732753417⟩))) (.splitTheta 732866137
    (.splitTheta 732811720 (.covered .firstNegative ⟨42178969, 42205185⟩ ⟨732753416, 732815608⟩)
    (.covered .firstNegative ⟨42178969, 42205185⟩ ⟨732815607, 732870025⟩)) (.splitTheta
    732912781 (.covered .firstNegative ⟨42178969, 42205185⟩ ⟨732870024, 732916669⟩) (.splitTheta
    732951650 (.covered .firstNegative ⟨42178969, 42205185⟩ ⟨732916668, 732955538⟩) (.covered
    .secondNegative ⟨42178969, 42205185⟩ ⟨732955537, 732994407⟩))))) (.splitPhi 42205184
    (.splitTheta 732768964 (.splitTheta 732597939 (.covered .firstNegative ⟨42205184, 42257613⟩
    ⟨732496878, 732605713⟩) (.splitTheta 732691225 (.covered .firstNegative ⟨42205184, 42257613⟩
    ⟨732605712, 732699000⟩) (.covered .firstNegative ⟨42205184, 42257613⟩ ⟨732698999,
    732776739⟩))) (.splitTheta 732901120 (.splitTheta 732838929 (.covered .firstNegative
    ⟨42205184, 42257613⟩ ⟨732776738, 732846704⟩) (.covered .firstNegative ⟨42205184, 42257613⟩
    ⟨732846703, 732908895⟩)) (.splitTheta 732955537 (.covered .firstNegative ⟨42205184,
    42257613⟩ ⟨732908894, 732963312⟩) (.covered .firstNegative ⟨42205184, 42257613⟩ ⟨732963311,
    732994407⟩)))) (.splitPhi 42257612 (.splitTheta 732714547 (.splitTheta 732605712 (.covered
    .firstNegative ⟨42257612, 42362471⟩ ⟨732496878, 732621261⟩) (.covered .firstNegative
    ⟨42257612, 42362471⟩ ⟨732621260, 732730096⟩)) (.splitTheta 732807833 (.covered
    .firstNegative ⟨42257612, 42362471⟩ ⟨732730095, 732823382⟩) (.splitTheta 732901120 (.covered
    .firstNegative ⟨42257612, 42362471⟩ ⟨732823381, 732916669⟩) (.covered .firstNegative
    ⟨42257612, 42362471⟩ ⟨732916668, 732994407⟩)))) (.splitPhi 42362470 (.splitTheta 732652356
    (.covered .firstNegative ⟨42362470, 42572186⟩ ⟨732496878, 732683452⟩) (.splitTheta 732807833
    (.covered .firstNegative ⟨42362470, 42572186⟩ ⟨732683451, 732838930⟩) (.splitTheta 732932215
    (.covered .firstNegative ⟨42362470, 42572186⟩ ⟨732838929, 732963312⟩) .empty))) (.splitPhi
    42572185 (.covered .firstNegative ⟨42572185, 42781901⟩ ⟨732496878, 732994407⟩) (.splitPhi
    42781900 (.covered .firstNegative ⟨42781900, 43201332⟩ ⟨732372496, 732870025⟩) (.covered
    .firstNegative ⟨43201331, 43620762⟩ ⟨732372496, 732870025⟩))))))))

/-- The kernel verifies the selected residual endpoint for every rectangle. -/
theorem coverChecked : cover.check = true := by
  gerver_kernel_decide

end GerverSofa.PartE.ReplayData.Bundle018

namespace GerverSofa.PartE.ReplayData.Bundle019

/-- Verified rectangles indexed by the lower endpoints of the subdivision cells. -/
def cover : RectangleCover :=
  .splitTheta 731265701 (.splitPhi 42034790 (.splitPhi 42008576 (.splitPhi 41982361 (.splitTheta
    730398040 (.splitTheta 730174847 (.splitPhi 41943040 (.splitTheta 730040931 (.splitTheta
    729951654 (.covered .secondPositive ⟨41943040, 41969255⟩ ⟨729929335, 729973974⟩)
    (.splitTheta 729996293 (.covered .secondPositive ⟨41943040, 41969255⟩ ⟨729973973,
    730018613⟩) (.covered .secondPositive ⟨41943040, 41969255⟩ ⟨730018612, 730063252⟩)))
    (.splitTheta 730107889 (.splitTheta 730085570 (.covered .secondPositive ⟨41943040, 41969255⟩
    ⟨730063251, 730107890⟩) .empty) .empty)) (.splitTheta 730040931 (.splitTheta 729951654
    (.covered .secondPositive ⟨41969254, 41995469⟩ ⟨729929335, 729973974⟩) (.splitTheta
    729996293 (.covered .secondPositive ⟨41969254, 41995469⟩ ⟨729973973, 730018613⟩) (.covered
    .secondPositive ⟨41969254, 41995469⟩ ⟨730018612, 730063252⟩))) .empty)) (.splitTheta
    730308762 .empty (.splitTheta 730375720 (.splitPhi 41943040 .empty (.splitTheta 730353401
    .empty (.covered .secondPositive ⟨41969254, 41995469⟩ ⟨730375720, 730386881⟩))) (.splitTheta
    730386880 (.covered .secondPositive ⟨41969254, 41995469⟩ ⟨730386880, 730398041⟩) (.splitPhi
    41943040 .empty (.covered .secondPositive ⟨41969254, 41995469⟩ ⟨730398040, 730409200⟩))))))
    (.splitTheta 730699350 (.splitTheta 730453838 (.splitTheta 730420359 (.splitTheta 730409199
    (.covered .secondPositive ⟨41969254, 41995469⟩ ⟨730409199, 730420360⟩) (.splitPhi 41943040
    .empty (.covered .secondPositive ⟨41969254, 41995469⟩ ⟨730420359, 730431519⟩))) (.splitTheta
    730431518 (.covered .secondPositive ⟨41969254, 41995469⟩ ⟨730431518, 730442679⟩)
    (.splitTheta 730442678 (.splitPhi 41943040 .empty (.covered .secondPositive ⟨41969254,
    41995469⟩ ⟨730442678, 730453839⟩)) (.covered .secondPositive ⟨41969254, 41995469⟩
    ⟨730453838, 730464998⟩)))) (.splitPhi 41969254 (.splitPhi 41943040 (.covered .firstPositive
    ⟨41943040, 41969255⟩ ⟨730643552, 730710510⟩) (.covered .firstPositive ⟨41969254, 41982362⟩
    ⟨730643552, 730710510⟩)) (.splitTheta 730665871 (.covered .secondPositive ⟨41982361,
    41995469⟩ ⟨730643552, 730677031⟩) (.covered .firstPositive ⟨41982361, 41995469⟩ ⟨730677030,
    730710510⟩)))) (.splitPhi 41943040 (.splitTheta 731112256 (.splitTheta 730710509 .empty
    (.covered .firstPositive ⟨41943040, 41969255⟩ ⟨731000660, 731134576⟩)) (.covered
    .firstPositive ⟨41943040, 41969255⟩ ⟨731134575, 731179215⟩)) (.splitTheta 731022979
    (.splitTheta 730710509 (.covered .firstPositive ⟨41969254, 41995469⟩ ⟨730710509, 730721670⟩)
    (.splitTheta 730721669 (.covered .firstPositive ⟨41969254, 41995469⟩ ⟨730721669, 730732830⟩)
    (.covered .firstPositive ⟨41969254, 41995469⟩ ⟨731000660, 731045299⟩))) (.splitTheta
    731067618 (.covered .firstPositive ⟨41969254, 41995469⟩ ⟨731045298, 731089938⟩) (.splitTheta
    731134575 (.covered .firstPositive ⟨41969254, 41995469⟩ ⟨731089937, 731156896⟩) .empty))))))
    (.splitTheta 730453838 (.splitTheta 730331082 (.splitTheta 730152528 (.splitTheta 730018612
    (.splitTheta 729951654 (.covered .secondPositive ⟨41995468, 42021684⟩ ⟨729929335,
    729973974⟩) .empty) .empty) (.splitTheta 730286443 .empty (.splitTheta 730308762 (.covered
    .secondPositive ⟨41995468, 42021684⟩ ⟨730308762, 730319923⟩) (.splitTheta 730319922
    (.covered .secondPositive ⟨41995468, 42021684⟩ ⟨730319922, 730331083⟩) (.covered
    .secondPositive ⟨41995468, 42021684⟩ ⟨730331082, 730342242⟩))))) (.splitTheta 730386880
    (.splitTheta 730353401 (.splitTheta 730342241 (.covered .secondPositive ⟨41995468, 42021684⟩
    ⟨730342241, 730353402⟩) (.covered .secondPositive ⟨41995468, 42021684⟩ ⟨730353401,
    730364562⟩)) (.splitTheta 730364561 (.covered .secondPositive ⟨41995468, 42021684⟩
    ⟨730364561, 730375721⟩) (.splitTheta 730375720 (.covered .secondPositive ⟨41995468,
    42021684⟩ ⟨730375720, 730386881⟩) (.covered .secondPositive ⟨41995468, 42021684⟩ ⟨730386880,
    730398041⟩)))) (.splitTheta 730420359 (.splitTheta 730398040 (.covered .secondPositive
    ⟨41995468, 42021684⟩ ⟨730398040, 730409200⟩) (.splitTheta 730409199 (.covered
    .secondPositive ⟨41995468, 42021684⟩ ⟨730409199, 730420360⟩) (.covered .secondPositive
    ⟨41995468, 42021684⟩ ⟨730420359, 730431519⟩))) (.splitTheta 730431518 (.covered
    .secondPositive ⟨41995468, 42021684⟩ ⟨730431518, 730442679⟩) (.splitTheta 730442678
    (.covered .secondPositive ⟨41995468, 42021684⟩ ⟨730442678, 730453839⟩) .empty)))))
    (.splitPhi 41995468 (.splitTheta 731034139 (.splitTheta 730688190 (.splitTheta 730665871
    (.covered .secondPositive ⟨41995468, 42008577⟩ ⟨730643552, 730677031⟩) (.covered
    .secondPositive ⟨41995468, 42008577⟩ ⟨730677030, 730699351⟩)) (.splitTheta 730721669
    (.splitTheta 730710509 (.covered .secondPositive ⟨41995468, 42008577⟩ ⟨730699350,
    730721670⟩) .empty) (.covered .firstPositive ⟨41995468, 42008577⟩ ⟨731000660, 731045299⟩)))
    (.splitTheta 731089937 (.covered .firstPositive ⟨41995468, 42008577⟩ ⟨731045298, 731101098⟩)
    (.splitTheta 731156895 (.covered .firstPositive ⟨41995468, 42008577⟩ ⟨731101097, 731168055⟩)
    .empty))) (.splitTheta 731034139 (.splitTheta 730699350 (.splitTheta 730654711 (.covered
    .secondPositive ⟨42008576, 42021684⟩ ⟨730643552, 730665872⟩) (.splitTheta 730677030
    (.covered .secondPositive ⟨42008576, 42021684⟩ ⟨730665871, 730688191⟩) (.covered
    .secondPositive ⟨42008576, 42021684⟩ ⟨730688190, 730710510⟩))) (.splitTheta 731000660
    (.splitTheta 730721669 (.covered .secondPositive ⟨42008576, 42021684⟩ ⟨730710509,
    730732830⟩) .empty) .empty)) (.splitTheta 731101097 (.splitTheta 731056458 .empty
    (.splitTheta 731078777 (.covered .firstPositive ⟨42008576, 42021684⟩ ⟨731067618, 731089938⟩)
    (.covered .firstPositive ⟨42008576, 42021684⟩ ⟨731089937, 731112257⟩))) (.splitTheta
    731123416 (.covered .firstPositive ⟨42008576, 42021684⟩ ⟨731112256, 731134576⟩) (.splitTheta
    731156895 (.covered .firstPositive ⟨42008576, 42021684⟩ ⟨731134575, 731168055⟩)
    .empty))))))) (.splitTheta 731022979 (.splitTheta 730375720 (.splitTheta 730264124
    (.splitTheta 730130208 (.splitTheta 730018612 (.splitTheta 729951654 (.covered
    .firstNegative ⟨42021683, 42047898⟩ ⟨729929335, 729973974⟩) (.splitTheta 729996293 (.covered
    .firstNegative ⟨42021683, 42047898⟩ ⟨729973973, 730018613⟩) .empty)) .empty) (.splitTheta
    730219485 .empty (.splitTheta 730241805 (.covered .firstNegative ⟨42021683, 42047898⟩
    ⟨730241805, 730252965⟩) (.splitTheta 730252964 (.covered .secondPositive ⟨42021683,
    42047898⟩ ⟨730252964, 730264125⟩) (.covered .secondPositive ⟨42021683, 42047898⟩ ⟨730264124,
    730275285⟩))))) (.splitTheta 730319922 (.splitTheta 730286443 (.splitTheta 730275284
    (.covered .secondPositive ⟨42021683, 42047898⟩ ⟨730275284, 730286444⟩) (.covered
    .secondPositive ⟨42021683, 42047898⟩ ⟨730286443, 730297604⟩)) (.splitTheta 730297603
    (.covered .secondPositive ⟨42021683, 42047898⟩ ⟨730297603, 730308763⟩) (.splitTheta
    730308762 (.covered .secondPositive ⟨42021683, 42047898⟩ ⟨730308762, 730319923⟩) (.covered
    .secondPositive ⟨42021683, 42047898⟩ ⟨730319922, 730331083⟩)))) (.splitTheta 730342241
    (.splitTheta 730331082 (.covered .secondPositive ⟨42021683, 42047898⟩ ⟨730331082,
    730342242⟩) (.covered .secondPositive ⟨42021683, 42047898⟩ ⟨730342241, 730353402⟩))
    (.splitTheta 730353401 (.covered .secondPositive ⟨42021683, 42047898⟩ ⟨730353401,
    730364562⟩) (.splitTheta 730364561 (.covered .secondPositive ⟨42021683, 42047898⟩
    ⟨730364561, 730375721⟩) (.covered .secondPositive ⟨42021683, 42047898⟩ ⟨730375720,
    730386881⟩)))))) (.splitTheta 730677030 (.splitPhi 42021683 (.splitTheta 730420359 (.covered
    .secondPositive ⟨42021683, 42034791⟩ ⟨730386880, 730431519⟩) (.splitTheta 730453838
    (.covered .secondPositive ⟨42021683, 42034791⟩ ⟨730431518, 730464998⟩) (.splitTheta
    730654711 (.covered .secondPositive ⟨42021683, 42034791⟩ ⟨730643552, 730665872⟩) (.covered
    .secondPositive ⟨42021683, 42034791⟩ ⟨730665871, 730688191⟩)))) (.splitTheta 730420359
    (.covered .firstNegative ⟨42034790, 42047898⟩ ⟨730386880, 730431519⟩) (.splitTheta 730453838
    (.covered .firstNegative ⟨42034790, 42047898⟩ ⟨730431518, 730464998⟩) (.splitTheta 730654711
    (.covered .secondPositive ⟨42034790, 42047898⟩ ⟨730643552, 730665872⟩) (.covered
    .secondPositive ⟨42034790, 42047898⟩ ⟨730665871, 730688191⟩))))) (.splitPhi 42028236
    (.splitTheta 731000660 (.splitTheta 730699350 (.covered .secondPositive ⟨42021683, 42034791⟩
    ⟨730688190, 730710510⟩) (.splitTheta 730721669 (.covered .secondPositive ⟨42021683,
    42034791⟩ ⟨730710509, 730732830⟩) (.covered .secondPositive ⟨42021683, 42034791⟩ ⟨731000660,
    731006241⟩))) (.splitPhi 42021683 (.covered .secondPositive ⟨42021683, 42028237⟩ ⟨731006240,
    731028560⟩) (.covered .secondPositive ⟨42028236, 42034791⟩ ⟨731006240, 731028560⟩)))
    (.splitTheta 730721669 (.splitTheta 730699350 (.covered .secondPositive ⟨42034790, 42047898⟩
    ⟨730688190, 730710510⟩) (.covered .secondPositive ⟨42034790, 42047898⟩ ⟨730710509,
    730732830⟩)) (.splitTheta 731017399 (.covered .secondPositive ⟨42034790, 42041345⟩
    ⟨731000660, 731022980⟩) (.covered .secondPositive ⟨42034790, 42041345⟩ ⟨731022979,
    731039720⟩)))))) (.splitPhi 42021683 (.splitTheta 731101097 (.splitTheta 731062038
    (.splitTheta 731045298 (.covered .secondPositive ⟨42021683, 42028237⟩ ⟨731028559,
    731050879⟩) (.covered .firstPositive ⟨42021683, 42028237⟩ ⟨731050878, 731067619⟩))
    (.splitTheta 731078777 (.covered .firstPositive ⟨42021683, 42028237⟩ ⟨731067618, 731084358⟩)
    (.covered .firstPositive ⟨42021683, 42028237⟩ ⟨731084357, 731106677⟩))) (.splitTheta
    731123416 (.covered .firstPositive ⟨42021683, 42028237⟩ ⟨731106676, 731128997⟩) (.splitTheta
    731151315 (.covered .firstPositive ⟨42021683, 42028237⟩ ⟨731128996, 731156896⟩) (.covered
    .firstPositive ⟨42021683, 42028237⟩ ⟨731156895, 731179215⟩)))) (.splitPhi 42028236
    (.splitTheta 731089937 (.splitTheta 731056458 (.splitTheta 731039719 (.covered
    .secondPositive ⟨42028236, 42034791⟩ ⟨731028559, 731045299⟩) (.covered .secondPositive
    ⟨42028236, 42034791⟩ ⟨731045298, 731062039⟩)) (.splitTheta 731073197 (.covered
    .secondPositive ⟨42028236, 42034791⟩ ⟨731062038, 731078778⟩) (.covered .secondPositive
    ⟨42028236, 42034791⟩ ⟨731078777, 731095518⟩))) (.splitTheta 731128996 (.splitTheta 731106676
    (.covered .secondPositive ⟨42028236, 42034791⟩ ⟨731095517, 731112257⟩) (.splitTheta
    731117836 (.covered .secondPositive ⟨42028236, 42034791⟩ ⟨731112256, 731123417⟩) (.covered
    .secondPositive ⟨42028236, 42034791⟩ ⟨731123416, 731134576⟩))) (.splitTheta 731151315
    (.splitTheta 731140155 (.covered .firstPositive ⟨42028236, 42034791⟩ ⟨731134575, 731145736⟩)
    (.covered .firstPositive ⟨42028236, 42034791⟩ ⟨731145735, 731156896⟩)) (.splitTheta
    731162474 (.covered .firstPositive ⟨42028236, 42034791⟩ ⟨731156895, 731168055⟩) (.covered
    .firstPositive ⟨42028236, 42034791⟩ ⟨731168054, 731179215⟩))))) (.splitTheta 731095517
    (.splitTheta 731050878 (.splitTheta 731034139 (.covered .secondPositive ⟨42034790, 42041345⟩
    ⟨731022979, 731039720⟩) (.covered .secondPositive ⟨42034790, 42041345⟩ ⟨731039719,
    731056459⟩)) (.splitTheta 731067618 (.covered .secondPositive ⟨42034790, 42041345⟩
    ⟨731056458, 731073198⟩) (.splitTheta 731084357 (.covered .secondPositive ⟨42034790,
    42041345⟩ ⟨731073197, 731089938⟩) (.covered .secondPositive ⟨42034790, 42041345⟩ ⟨731089937,
    731101098⟩)))) (.splitTheta 731128996 (.splitTheta 731106676 (.covered .secondPositive
    ⟨42034790, 42041345⟩ ⟨731101097, 731112257⟩) (.splitTheta 731117836 (.covered
    .secondPositive ⟨42034790, 42041345⟩ ⟨731112256, 731123417⟩) (.covered .secondPositive
    ⟨42034790, 42041345⟩ ⟨731123416, 731134576⟩))) (.splitTheta 731151315 (.splitTheta 731140155
    (.covered .secondPositive ⟨42034790, 42041345⟩ ⟨731134575, 731145736⟩) (.covered
    .secondPositive ⟨42034790, 42041345⟩ ⟨731145735, 731156896⟩)) (.splitTheta 731162474
    (.covered .secondPositive ⟨42034790, 42041345⟩ ⟨731156895, 731168055⟩) .empty))))))))
    (.splitTheta 731089937 (.splitTheta 730855585 (.splitPhi 42074112 (.splitTheta 730241805
    (.splitTheta 730130208 (.splitTheta 730063251 .empty (.splitTheta 730107889 (.covered
    .firstNegative ⟨42047897, 42100327⟩ ⟨730107889, 730130209⟩) (.covered .firstNegative
    ⟨42047897, 42100327⟩ ⟨730130208, 730152529⟩))) (.splitTheta 730174847 (.splitTheta 730152528
    (.covered .firstNegative ⟨42047897, 42100327⟩ ⟨730152528, 730174848⟩) (.covered
    .firstNegative ⟨42047897, 42100327⟩ ⟨730174847, 730197167⟩)) (.splitTheta 730197166
    (.covered .firstNegative ⟨42047897, 42100327⟩ ⟨730197166, 730219486⟩) (.splitTheta 730219485
    (.covered .firstNegative ⟨42047897, 42100327⟩ ⟨730219485, 730241806⟩) (.covered
    .firstNegative ⟨42047897, 42100327⟩ ⟨730241805, 730264125⟩))))) (.splitPhi 42047897
    (.splitTheta 730398040 (.splitTheta 730308762 (.covered .firstNegative ⟨42047897, 42074113⟩
    ⟨730264124, 730331083⟩) (.splitTheta 730353401 (.covered .firstNegative ⟨42047897, 42074113⟩
    ⟨730331082, 730375721⟩) (.covered .firstNegative ⟨42047897, 42074113⟩ ⟨730375720,
    730420360⟩))) (.splitTheta 730442678 (.covered .firstNegative ⟨42047897, 42074113⟩
    ⟨730420359, 730464998⟩) (.splitTheta 730833265 (.covered .firstNegative ⟨42047897, 42061005⟩
    ⟨730822106, 730844426⟩) .empty))) (.splitTheta 730375720 (.covered .firstNegative ⟨42074112,
    42100327⟩ ⟨730264124, 730398041⟩) (.splitPhi 42061004 (.covered .firstNegative ⟨42061004,
    42074113⟩ ⟨730822106, 730877905⟩) (.splitTheta 730442678 (.covered .firstNegative ⟨42074112,
    42100327⟩ ⟨730398040, 730464998⟩) (.covered .firstNegative ⟨42074112, 42100327⟩ ⟨730822106,
    730866745⟩)))))) (.splitPhi 42152755 (.splitTheta 730197166 (.splitTheta 730063251
    (.splitPhi 42100326 (.covered .firstNegative ⟨42100326, 42152756⟩ ⟨729929335, 730107890⟩)
    (.covered .firstNegative ⟨42152755, 42257613⟩ ⟨729929335, 730107890⟩)) (.splitPhi 42100326
    (.covered .firstNegative ⟨42100326, 42152756⟩ ⟨730107889, 730241806⟩) (.covered
    .firstNegative ⟨42152755, 42257613⟩ ⟨730107889, 730286444⟩))) (.splitTheta 730420359
    (.splitTheta 730331082 (.covered .firstNegative ⟨42100326, 42152756⟩ ⟨730241805, 730375721⟩)
    (.covered .firstNegative ⟨42100326, 42152756⟩ ⟨730375720, 730464998⟩)) .empty)) (.splitPhi
    42257612 (.splitTheta 730197166 (.covered .firstNegative ⟨42257612, 42362471⟩ ⟨729929335,
    730286444⟩) (.covered .firstNegative ⟨42257612, 42362471⟩ ⟨730464997, 730822107⟩))
    (.splitPhi 42572185 (.splitPhi 42362470 (.covered .firstNegative ⟨42362470, 42572186⟩
    ⟨730643552, 731000661⟩) (.covered .firstNegative ⟨42572185, 42781901⟩ ⟨730643552,
    731000661⟩)) (.splitPhi 42781900 (.covered .firstNegative ⟨42781900, 43201332⟩ ⟨729929335,
    730643553⟩) (.covered .firstNegative ⟨43201331, 43620762⟩ ⟨729929335, 730643553⟩))))))
    (.splitPhi 42047897 (.splitPhi 42041344 (.splitTheta 731045298 (.splitTheta 731011819
    (.covered .secondPositive ⟨42041344, 42047898⟩ ⟨731000660, 731017400⟩) (.splitTheta
    731028559 (.covered .secondPositive ⟨42041344, 42047898⟩ ⟨731017399, 731034140⟩) (.covered
    .secondPositive ⟨42041344, 42047898⟩ ⟨731034139, 731050879⟩))) (.splitTheta 731062038
    (.covered .secondPositive ⟨42041344, 42047898⟩ ⟨731050878, 731067619⟩) (.splitTheta
    731078777 (.covered .secondPositive ⟨42041344, 42047898⟩ ⟨731067618, 731084358⟩) (.covered
    .secondPositive ⟨42041344, 42047898⟩ ⟨731084357, 731095518⟩)))) (.splitTheta 731028559
    (.splitTheta 730900223 .empty (.splitTheta 731011819 (.covered .secondPositive ⟨42047897,
    42054452⟩ ⟨731000660, 731017400⟩) (.covered .secondPositive ⟨42047897, 42054452⟩ ⟨731017399,
    731034140⟩))) (.splitTheta 731062038 (.splitTheta 731045298 (.covered .secondPositive
    ⟨42047897, 42054452⟩ ⟨731034139, 731050879⟩) (.covered .secondPositive ⟨42047897, 42054452⟩
    ⟨731050878, 731067619⟩)) (.splitTheta 731073197 (.covered .secondPositive ⟨42047897,
    42054452⟩ ⟨731067618, 731078778⟩) (.covered .secondPositive ⟨42047897, 42054452⟩ ⟨731078777,
    731089938⟩))))) (.splitPhi 42061004 (.splitPhi 42054451 (.splitTheta 731045298 (.splitTheta
    731022979 (.covered .firstNegative ⟨42054451, 42061005⟩ ⟨731000660, 731028560⟩) (.covered
    .firstNegative ⟨42054451, 42061005⟩ ⟨731028559, 731050879⟩)) (.splitTheta 731067618
    (.covered .firstNegative ⟨42054451, 42061005⟩ ⟨731050878, 731073198⟩) (.covered
    .firstNegative ⟨42054451, 42061005⟩ ⟨731073197, 731089938⟩))) (.splitTheta 731022979
    (.splitTheta 730900223 (.splitTheta 730866744 (.covered .firstNegative ⟨42061004, 42074113⟩
    ⟨730822106, 730877905⟩) (.covered .firstNegative ⟨42061004, 42074113⟩ ⟨730877904,
    730911384⟩)) (.covered .firstNegative ⟨42061004, 42074113⟩ ⟨731000660, 731034140⟩))
    (.splitTheta 731045298 (.covered .firstNegative ⟨42061004, 42074113⟩ ⟨731034139, 731056459⟩)
    (.splitTheta 731067618 (.covered .firstNegative ⟨42061004, 42074113⟩ ⟨731056458, 731078778⟩)
    .empty)))) (.splitPhi 42100326 (.splitTheta 731000660 (.splitPhi 42074112 (.splitTheta
    730889063 (.covered .firstNegative ⟨42074112, 42100327⟩ ⟨730866744, 730911384⟩) .empty)
    .empty) .empty) (.splitPhi 42205184 (.splitTheta 731000660 (.covered .firstNegative
    ⟨42152755, 42257613⟩ ⟨731000660, 731045299⟩) (.splitTheta 731045298 (.covered .firstNegative
    ⟨42152755, 42257613⟩ ⟨731045298, 731089938⟩) (.covered .firstNegative ⟨42152755, 42257613⟩
    ⟨731089937, 731134576⟩))) (.covered .firstNegative ⟨42257612, 42362471⟩ ⟨731000660,
    731179215⟩)))))) (.splitPhi 42057728 (.splitTheta 731232222 (.splitTheta 731190374
    (.splitTheta 731145735 (.splitTheta 731112256 (.splitTheta 731101097 (.covered
    .secondPositive ⟨42041344, 42047898⟩ ⟨731095517, 731106677⟩) (.covered .secondPositive
    ⟨42041344, 42047898⟩ ⟨731106676, 731117837⟩)) (.splitTheta 731123416 (.covered
    .secondPositive ⟨42041344, 42047898⟩ ⟨731117836, 731128997⟩) (.splitTheta 731134575
    (.covered .secondPositive ⟨42041344, 42047898⟩ ⟨731128996, 731140156⟩) (.covered
    .secondPositive ⟨42041344, 42047898⟩ ⟨731140155, 731151316⟩)))) (.splitPhi 42041344
    (.splitTheta 731156895 (.covered .secondPositive ⟨42041344, 42047898⟩ ⟨731151315,
    731162475⟩) .empty) .empty)) (.splitTheta 731218273 (.splitPhi 42047897 .empty (.splitTheta
    731207113 .empty (.splitTheta 731212693 .empty (.covered .secondPositive ⟨42054451,
    42061005⟩ ⟨731218273, 731221064⟩)))) (.splitTheta 731223852 (.splitTheta 731221063 (.covered
    .secondPositive ⟨42054451, 42061005⟩ ⟨731221063, 731223853⟩) (.splitPhi 42047897 .empty
    (.covered .secondPositive ⟨42054451, 42061005⟩ ⟨731223852, 731226643⟩))) (.splitTheta
    731226642 (.covered .secondPositive ⟨42054451, 42061005⟩ ⟨731226642, 731229433⟩)
    (.splitTheta 731229432 (.splitPhi 42047897 .empty (.covered .secondPositive ⟨42054451,
    42061005⟩ ⟨731229432, 731232223⟩)) (.covered .secondPositive ⟨42054451, 42061005⟩
    ⟨731232222, 731235013⟩)))))) (.splitPhi 42051174 (.splitTheta 731248962 (.splitTheta
    731240592 (.splitTheta 731235012 (.covered .secondPositive ⟨42047897, 42054452⟩ ⟨731235012,
    731237803⟩) (.splitTheta 731237802 (.covered .secondPositive ⟨42047897, 42054452⟩
    ⟨731237802, 731240593⟩) (.covered .secondPositive ⟨42047897, 42054452⟩ ⟨731240592,
    731243383⟩))) (.splitTheta 731243382 (.covered .secondPositive ⟨42047897, 42054452⟩
    ⟨731243382, 731246173⟩) (.splitTheta 731246172 (.covered .secondPositive ⟨42047897,
    42054452⟩ ⟨731246172, 731248963⟩) (.covered .secondPositive ⟨42047897, 42054452⟩ ⟨731248962,
    731251753⟩)))) (.splitTheta 731257331 (.splitTheta 731251752 (.covered .secondPositive
    ⟨42047897, 42054452⟩ ⟨731251752, 731254542⟩) (.splitTheta 731254541 (.covered
    .secondPositive ⟨42047897, 42054452⟩ ⟨731254541, 731257332⟩) (.covered .secondPositive
    ⟨42047897, 42054452⟩ ⟨731257331, 731260122⟩))) (.splitPhi 42047897 (.covered .secondPositive
    ⟨42047897, 42051175⟩ ⟨731260121, 731268492⟩) (.covered .secondPositive ⟨42051174, 42054452⟩
    ⟨731260121, 731268492⟩)))) (.splitTheta 731251752 (.splitTheta 731240592 (.splitTheta
    731235012 (.covered .secondPositive ⟨42054451, 42061005⟩ ⟨731235012, 731237803⟩)
    (.splitTheta 731237802 (.covered .secondPositive ⟨42054451, 42061005⟩ ⟨731237802,
    731240593⟩) (.covered .secondPositive ⟨42054451, 42061005⟩ ⟨731240592, 731243383⟩)))
    (.splitPhi 42054451 (.covered .secondPositive ⟨42054451, 42057729⟩ ⟨731243382, 731254542⟩)
    (.covered .firstNegative ⟨42057728, 42061005⟩ ⟨731243382, 731254542⟩))) (.splitPhi 42054451
    (.splitTheta 731262911 (.covered .secondPositive ⟨42054451, 42057729⟩ ⟨731254541,
    731265702⟩) .empty) (.splitTheta 731260121 (.covered .firstNegative ⟨42057728, 42061005⟩
    ⟨731254541, 731262912⟩) (.covered .firstNegative ⟨42057728, 42061005⟩ ⟨731262911,
    731268492⟩)))))) (.splitPhi 42067558 (.splitTheta 731201533 (.splitTheta 731184794
    (.splitTheta 731179214 (.covered .firstNegative ⟨42061004, 42074113⟩ ⟨731179214, 731184795⟩)
    (.covered .firstNegative ⟨42061004, 42074113⟩ ⟨731184794, 731190375⟩)) (.splitTheta
    731190374 (.covered .firstNegative ⟨42061004, 42074113⟩ ⟨731190374, 731195954⟩) (.splitTheta
    731195953 (.covered .firstNegative ⟨42061004, 42074113⟩ ⟨731195953, 731201534⟩) (.covered
    .firstNegative ⟨42061004, 42074113⟩ ⟨731201533, 731207114⟩)))) (.splitPhi 42061004
    (.splitTheta 731229432 (.splitTheta 731218273 (.covered .firstNegative ⟨42061004, 42067559⟩
    ⟨731207113, 731223853⟩) (.covered .firstNegative ⟨42061004, 42067559⟩ ⟨731223852,
    731235013⟩)) (.splitTheta 731240592 (.covered .firstNegative ⟨42061004, 42067559⟩
    ⟨731235012, 731246173⟩) (.splitTheta 731251752 (.covered .firstNegative ⟨42061004, 42067559⟩
    ⟨731246172, 731257332⟩) (.covered .firstNegative ⟨42061004, 42067559⟩ ⟨731257331,
    731268492⟩)))) (.splitTheta 731235012 (.covered .firstNegative ⟨42067558, 42074113⟩
    ⟨731207113, 731240593⟩) (.covered .firstNegative ⟨42067558, 42074113⟩ ⟨731240592,
    731268492⟩)))) (.splitTheta 731201533 (.splitPhi 42087219 (.splitTheta 731179214 (.covered
    .firstNegative ⟨42074112, 42100327⟩ ⟨731179214, 731190375⟩) (.splitTheta 731190374 (.covered
    .firstNegative ⟨42074112, 42100327⟩ ⟨731190374, 731201534⟩) (.covered .firstNegative
    ⟨42074112, 42100327⟩ ⟨731201533, 731212694⟩))) (.splitPhi 42126540 (.splitTheta 731179214
    (.covered .firstNegative ⟨42100326, 42152756⟩ ⟨731179214, 731201534⟩) (.covered
    .firstNegative ⟨42100326, 42152756⟩ ⟨731201533, 731223853⟩)) (.covered .firstNegative
    ⟨42152755, 42257613⟩ ⟨731134575, 731179215⟩))) (.splitPhi 42074112 (.splitTheta 731235012
    (.covered .firstNegative ⟨42074112, 42087220⟩ ⟨731212693, 731246173⟩) (.covered
    .firstNegative ⟨42074112, 42087220⟩ ⟨731246172, 731268492⟩)) (.covered .firstNegative
    ⟨42087219, 42100327⟩ ⟨731212693, 731268492⟩))))))) (.splitPhi 42074112 (.splitPhi 42057728
    (.splitTheta 731354978 (.splitPhi 42051174 (.splitPhi 42047897 (.splitTheta 731332659
    (.splitTheta 731321499 (.splitTheta 731315919 (.covered .secondPositive ⟨42047897, 42051175⟩
    ⟨731313130, 731318710⟩) (.covered .secondPositive ⟨42047897, 42051175⟩ ⟨731318709,
    731324290⟩)) (.splitTheta 731327079 (.covered .secondPositive ⟨42047897, 42051175⟩
    ⟨731324289, 731329870⟩) (.covered .secondPositive ⟨42047897, 42051175⟩ ⟨731329869,
    731335450⟩))) (.splitTheta 731343819 (.splitTheta 731338239 (.covered .secondPositive
    ⟨42047897, 42051175⟩ ⟨731335449, 731341030⟩) (.covered .secondPositive ⟨42047897, 42051175⟩
    ⟨731341029, 731346609⟩)) (.splitTheta 731349398 (.covered .secondPositive ⟨42047897,
    42051175⟩ ⟨731346608, 731352189⟩) (.covered .firstPositive ⟨42047897, 42051175⟩ ⟨731352188,
    731357769⟩)))) (.splitTheta 731332659 (.splitTheta 731321499 (.splitTheta 731315919
    (.covered .secondPositive ⟨42051174, 42054452⟩ ⟨731313130, 731318710⟩) (.covered
    .secondPositive ⟨42051174, 42054452⟩ ⟨731318709, 731324290⟩)) (.splitTheta 731327079
    (.covered .secondPositive ⟨42051174, 42054452⟩ ⟨731324289, 731329870⟩) (.covered
    .secondPositive ⟨42051174, 42054452⟩ ⟨731329869, 731335450⟩))) (.splitTheta 731343819
    (.splitTheta 731338239 (.covered .secondPositive ⟨42051174, 42054452⟩ ⟨731335449,
    731341030⟩) (.covered .secondPositive ⟨42051174, 42054452⟩ ⟨731341029, 731346609⟩))
    .empty))) (.splitPhi 42054451 (.splitTheta 731332659 (.splitTheta 731321499 (.splitTheta
    731315919 (.covered .secondPositive ⟨42054451, 42057729⟩ ⟨731313130, 731318710⟩) (.covered
    .secondPositive ⟨42054451, 42057729⟩ ⟨731318709, 731324290⟩)) (.splitTheta 731327079
    (.covered .secondPositive ⟨42054451, 42057729⟩ ⟨731324289, 731329870⟩) (.covered
    .secondPositive ⟨42054451, 42057729⟩ ⟨731329869, 731335450⟩))) (.splitTheta 731343819
    (.splitTheta 731338239 (.covered .secondPositive ⟨42054451, 42057729⟩ ⟨731335449,
    731341030⟩) .empty) .empty)) (.splitTheta 731332659 (.splitTheta 731321499 (.splitTheta
    731315919 (.covered .secondPositive ⟨42057728, 42061005⟩ ⟨731313130, 731318710⟩) (.covered
    .secondPositive ⟨42057728, 42061005⟩ ⟨731318709, 731324290⟩)) (.splitTheta 731327079
    (.covered .secondPositive ⟨42057728, 42061005⟩ ⟨731324289, 731329870⟩) (.covered
    .secondPositive ⟨42057728, 42061005⟩ ⟨731329869, 731335450⟩))) .empty))) (.splitPhi 42021683
    (.splitPhi 41995468 (.splitPhi 41943040 (.splitTheta 731836098 (.covered .firstPositive
    ⟨41943040, 41995469⟩ ⟨731797229, 731843873⟩) (.covered .firstPositive ⟨41943040, 41995469⟩
    ⟨731859420, 731874969⟩)) (.splitTheta 731839985 (.covered .firstPositive ⟨41995468,
    42021684⟩ ⟨731797229, 731843873⟩) (.covered .firstPositive ⟨41995468, 42021684⟩ ⟨731859420,
    731874969⟩))) (.splitTheta 731824437 (.covered .firstPositive ⟨42021683, 42047898⟩
    ⟨731797229, 731828325⟩) (.splitTheta 731839985 (.covered .firstPositive ⟨42021683, 42047898⟩
    ⟨731828324, 731843873⟩) (.covered .firstPositive ⟨42021683, 42047898⟩ ⟨731859420,
    731874969⟩)))) (.splitTheta 731810833 (.covered .firstPositive ⟨42047897, 42061005⟩
    ⟨731789455, 731812778⟩) (.splitTheta 731855533 (.covered .firstPositive ⟨42047897, 42061005⟩
    ⟨731828324, 731857477⟩) .empty)))) (.splitTheta 731807918 (.splitPhi 42064281 (.splitTheta
    731349398 (.splitTheta 731318709 (.splitTheta 731313130 (.covered .firstNegative ⟨42061004,
    42067559⟩ ⟨731313130, 731315920⟩) (.splitTheta 731315919 (.covered .firstNegative ⟨42061004,
    42067559⟩ ⟨731315919, 731318710⟩) (.covered .firstNegative ⟨42061004, 42067559⟩ ⟨731318709,
    731321500⟩))) (.splitPhi 42061004 (.splitTheta 731332659 (.splitTheta 731327079 (.covered
    .firstNegative ⟨42061004, 42064282⟩ ⟨731321499, 731329870⟩) (.covered .firstNegative
    ⟨42061004, 42064282⟩ ⟨731329869, 731335450⟩)) (.splitTheta 731338239 (.covered
    .firstNegative ⟨42061004, 42064282⟩ ⟨731335449, 731341030⟩) (.splitTheta 731343819 (.covered
    .firstNegative ⟨42061004, 42064282⟩ ⟨731341029, 731346609⟩) (.covered .firstNegative
    ⟨42061004, 42064282⟩ ⟨731346608, 731352189⟩)))) (.splitTheta 731335449 (.covered
    .firstNegative ⟨42064281, 42067559⟩ ⟨731321499, 731338240⟩) (.covered .firstNegative
    ⟨42064281, 42067559⟩ ⟨731338239, 731352189⟩)))) (.splitTheta 731354978 (.splitPhi 42061004
    .empty (.covered .firstNegative ⟨42064281, 42067559⟩ ⟨731352188, 731357769⟩)) (.covered
    .firstPositive ⟨42061004, 42067559⟩ ⟨731789455, 731808891⟩))) (.splitPhi 42067558
    (.splitTheta 731794314 (.splitTheta 731341029 (.splitTheta 731324289 (.covered
    .firstNegative ⟨42067558, 42074113⟩ ⟨731313130, 731329870⟩) (.covered .firstNegative
    ⟨42067558, 42074113⟩ ⟨731329869, 731346609⟩)) (.splitTheta 731790427 (.splitTheta 731352188
    (.covered .firstNegative ⟨42067558, 42074113⟩ ⟨731346608, 731357769⟩) .empty) .empty))
    (.splitTheta 731801116 (.splitTheta 731797229 .empty (.splitTheta 731799172 .empty (.covered
    .firstPositive ⟨42067558, 42074113⟩ ⟨731800144, 731802089⟩))) (.splitTheta 731805003
    (.splitTheta 731803059 (.covered .firstPositive ⟨42067558, 42074113⟩ ⟨731802088, 731804032⟩)
    (.covered .firstPositive ⟨42067558, 42074113⟩ ⟨731804031, 731805976⟩)) (.covered
    .firstPositive ⟨42067558, 42074113⟩ ⟨731805975, 731808891⟩)))) (.splitTheta 731794800
    (.splitTheta 731346608 (.splitTheta 731324289 (.covered .firstNegative ⟨42074112, 42087220⟩
    ⟨731313130, 731335450⟩) .empty) (.covered .secondNegative ⟨42074112, 42077389⟩ ⟨731789455,
    731795286⟩)) .empty))) (.splitPhi 42061004 (.splitTheta 731852618 (.splitTheta 731811805
    (.covered .firstPositive ⟨42061004, 42067559⟩ ⟨731808890, 731812778⟩) (.covered
    .firstPositive ⟨42061004, 42067559⟩ ⟨731828324, 731853591⟩)) (.covered .firstPositive
    ⟨42061004, 42067559⟩ ⟨731853590, 731859421⟩)) (.splitPhi 42067558 (.splitTheta 731839985
    (.splitTheta 731833183 (.splitTheta 731811805 (.splitTheta 731810833 (.covered
    .firstPositive ⟨42067558, 42074113⟩ ⟨731808890, 731811806⟩) .empty) (.covered .firstPositive
    ⟨42067558, 42074113⟩ ⟨731828324, 731834156⟩)) (.covered .firstPositive ⟨42067558, 42074113⟩
    ⟨731834155, 731840958⟩)) (.splitTheta 731847759 (.covered .firstPositive ⟨42067558,
    42074113⟩ ⟨731840957, 731848732⟩) (.splitTheta 731857476 (.covered .firstPositive ⟨42067558,
    42074113⟩ ⟨731848731, 731858449⟩) .empty))) (.splitTheta 731839985 (.splitTheta 731831240
    (.splitTheta 731811805 .empty (.splitTheta 731829296 (.covered .secondNegative ⟨42074112,
    42080666⟩ ⟨731828324, 731830269⟩) (.covered .secondNegative ⟨42074112, 42080666⟩ ⟨731830268,
    731832212⟩))) (.splitTheta 731835127 (.splitTheta 731833183 (.covered .secondNegative
    ⟨42074112, 42080666⟩ ⟨731832211, 731834156⟩) (.covered .secondNegative ⟨42074112, 42080666⟩
    ⟨731834155, 731836099⟩)) (.splitTheta 731837070 (.covered .secondNegative ⟨42074112,
    42080666⟩ ⟨731836098, 731838043⟩) (.covered .secondNegative ⟨42074112, 42080666⟩ ⟨731838042,
    731840958⟩)))) (.splitTheta 731848731 (.splitTheta 731842900 (.covered .secondNegative
    ⟨42074112, 42080666⟩ ⟨731840957, 731843873⟩) (.splitTheta 731845816 (.covered
    .secondNegative ⟨42074112, 42080666⟩ ⟨731843872, 731846788⟩) (.covered .secondNegative
    ⟨42074112, 42080666⟩ ⟨731846787, 731849704⟩))) (.splitTheta 731852618 (.covered
    .secondNegative ⟨42074112, 42080666⟩ ⟨731849703, 731853591⟩) (.splitTheta 731856505
    (.covered .secondNegative ⟨42074112, 42080666⟩ ⟨731853590, 731857477⟩) (.covered
    .secondNegative ⟨42074112, 42080666⟩ ⟨731857476, 731859421⟩))))))))) (.splitPhi 42087219
    (.splitTheta 731811805 (.splitTheta 731796257 (.splitPhi 42077388 (.covered .secondNegative
    ⟨42077388, 42080666⟩ ⟨731789455, 731795286⟩) (.splitPhi 42080665 .empty (.splitTheta
    731346608 (.covered .firstNegative ⟨42087219, 42100327⟩ ⟨731313130, 731357769⟩) (.splitTheta
    731792370 (.covered .firstNegative ⟨42087219, 42093773⟩ ⟨731789455, 731793343⟩) (.covered
    .firstNegative ⟨42087219, 42093773⟩ ⟨731793342, 731797230⟩))))) (.splitPhi 42080665
    (.splitTheta 731804031 .empty (.splitTheta 731807918 .empty (.splitTheta 731808890 .empty
    (.splitTheta 731810833 (.covered .secondNegative ⟨42080665, 42087220⟩ ⟨731809861,
    731811806⟩) .empty)))) (.splitTheta 731804031 (.splitTheta 731799172 (.covered
    .firstNegative ⟨42087219, 42093773⟩ ⟨731797229, 731800145⟩) (.splitTheta 731802088 (.covered
    .firstNegative ⟨42087219, 42093773⟩ ⟨731800144, 731803060⟩) (.covered .firstNegative
    ⟨42087219, 42093773⟩ ⟨731803059, 731805004⟩))) (.splitTheta 731807918 (.splitTheta 731805975
    (.covered .firstNegative ⟨42087219, 42093773⟩ ⟨731805003, 731806947⟩) (.covered
    .firstNegative ⟨42087219, 42093773⟩ ⟨731806946, 731808891⟩)) (.splitTheta 731810833
    (.covered .secondNegative ⟨42087219, 42093773⟩ ⟨731808890, 731811806⟩) .empty)))))
    (.splitPhi 42080665 (.splitTheta 731843872 (.splitTheta 731836098 (.splitTheta 731830268
    (.covered .secondNegative ⟨42080665, 42087220⟩ ⟨731828324, 731831241⟩) (.splitTheta
    731833183 (.covered .secondNegative ⟨42080665, 42087220⟩ ⟨731831240, 731834156⟩) (.covered
    .secondNegative ⟨42080665, 42087220⟩ ⟨731834155, 731837071⟩))) (.splitTheta 731839985
    (.covered .secondNegative ⟨42080665, 42087220⟩ ⟨731837070, 731840958⟩) (.covered
    .secondNegative ⟨42080665, 42087220⟩ ⟨731840957, 731844845⟩))) (.splitTheta 731852618
    (.splitTheta 731847759 (.covered .secondNegative ⟨42080665, 42087220⟩ ⟨731844844,
    731848732⟩) (.covered .secondNegative ⟨42080665, 42087220⟩ ⟨731848731, 731853591⟩))
    (.splitTheta 731857476 (.covered .secondNegative ⟨42080665, 42087220⟩ ⟨731853590,
    731858449⟩) .empty))) (.splitTheta 731844844 (.splitTheta 731835127 (.splitTheta 731831240
    (.covered .secondNegative ⟨42087219, 42093773⟩ ⟨731828324, 731832212⟩) (.covered
    .secondNegative ⟨42087219, 42093773⟩ ⟨731832211, 731836099⟩)) (.splitTheta 731839985
    (.covered .secondNegative ⟨42087219, 42093773⟩ ⟨731836098, 731840958⟩) (.covered
    .secondNegative ⟨42087219, 42093773⟩ ⟨731840957, 731845817⟩))) (.splitTheta 731849703
    (.covered .secondNegative ⟨42087219, 42093773⟩ ⟨731845816, 731850675⟩) (.splitTheta
    731855533 (.covered .secondNegative ⟨42087219, 42093773⟩ ⟨731850674, 731856506⟩) (.covered
    .secondNegative ⟨42087219, 42093773⟩ ⟨731856505, 731859421⟩)))))) (.splitPhi 42093772
    (.splitTheta 731811805 (.splitTheta 731808890 (.covered .firstNegative ⟨42093772, 42100327⟩
    ⟨731789455, 731809862⟩) (.covered .firstNegative ⟨42093772, 42100327⟩ ⟨731809861,
    731812778⟩)) (.splitTheta 731842900 (.covered .firstNegative ⟨42093772, 42100327⟩
    ⟨731828324, 731843873⟩) (.splitTheta 731856505 (.covered .firstNegative ⟨42093772, 42100327⟩
    ⟨731843872, 731857477⟩) (.covered .firstNegative ⟨42093772, 42100327⟩ ⟨731857476,
    731859421⟩)))) (.splitPhi 42113433 (.splitTheta 731810833 (.splitTheta 731764190
    (.splitTheta 731756416 (.splitTheta 731752529 (.splitTheta 731750586 (.covered
    .firstNegative ⟨42100326, 42126541⟩ ⟨731750586, 731752530⟩) (.covered .firstNegative
    ⟨42100326, 42126541⟩ ⟨731752529, 731754474⟩)) (.splitTheta 731754473 (.covered
    .firstNegative ⟨42100326, 42126541⟩ ⟨731754473, 731756417⟩) (.covered .firstNegative
    ⟨42100326, 42126541⟩ ⟨731756416, 731758361⟩))) (.splitPhi 42100326 (.covered .firstNegative
    ⟨42100326, 42113434⟩ ⟨731758360, 731766134⟩) (.covered .firstNegative ⟨42113433, 42126541⟩
    ⟨731758360, 731766134⟩))) (.splitPhi 42100326 (.splitTheta 731805003 (.covered
    .firstNegative ⟨42100326, 42113434⟩ ⟨731781681, 731806947⟩) (.covered .firstNegative
    ⟨42100326, 42113434⟩ ⟨731806946, 731812778⟩)) (.covered .firstNegative ⟨42113433, 42126541⟩
    ⟨731781681, 731812778⟩))) (.splitPhi 42100326 (.splitTheta 731843872 (.covered
    .firstNegative ⟨42100326, 42113434⟩ ⟨731828324, 731845817⟩) (.covered .firstNegative
    ⟨42100326, 42113434⟩ ⟨731845816, 731859421⟩)) (.covered .firstNegative ⟨42113433, 42126541⟩
    ⟨731828324, 731859421⟩))) (.splitPhi 42126540 (.splitTheta 731808890 (.splitTheta 731762246
    (.covered .firstNegative ⟨42126540, 42152756⟩ ⟨731750586, 731766134⟩) (.covered
    .firstNegative ⟨42126540, 42152756⟩ ⟨731781681, 731812778⟩)) (.covered .firstNegative
    ⟨42126540, 42152756⟩ ⟨731828324, 731859421⟩)) (.splitPhi 42362470 (.covered .firstNegative
    ⟨42362470, 42572186⟩ ⟨731750586, 731874969⟩) (.covered .firstNegative ⟨42572185, 42781901⟩
    ⟨731750586, 731874969⟩)))))))

/-- The kernel verifies the selected residual endpoint for every rectangle. -/
theorem coverChecked : cover.check = true := by
  gerver_kernel_decide

end GerverSofa.PartE.ReplayData.Bundle019

namespace GerverSofa.PartE.ReplayData.Bundle020

/-- Verified rectangles indexed by the lower endpoints of the subdivision cells. -/
def cover : RectangleCover :=
  .splitPhi 42070835 (.splitTheta 731674061 (.splitTheta 731282441 (.splitTheta 730995080
    (.splitPhi 42028236 (.splitPhi 42015129 (.splitPhi 41995468 (.splitPhi 41969254 (.splitPhi
    41943040 (.covered .firstPositive ⟨41943040, 41969255⟩ ⟨730911383, 731000661⟩) (.splitTheta
    730933702 (.covered .firstPositive ⟨41969254, 41995469⟩ ⟨730911383, 730956022⟩) (.covered
    .firstPositive ⟨41969254, 41995469⟩ ⟨730956021, 731000661⟩))) (.splitTheta 730933702
    (.covered .firstPositive ⟨41995468, 42008577⟩ ⟨730911383, 730944863⟩) (.splitTheta 730967181
    (.covered .firstPositive ⟨41995468, 42008577⟩ ⟨730944862, 730978342⟩) (.covered
    .firstPositive ⟨41995468, 42008577⟩ ⟨730978341, 731000661⟩)))) (.splitTheta 730956021 .empty
    (.splitTheta 730978341 (.splitTheta 730967181 .empty (.covered .firstPositive ⟨42008576,
    42021684⟩ ⟨730978341, 730983921⟩)) (.splitTheta 730983920 (.covered .firstPositive
    ⟨42008576, 42021684⟩ ⟨730983920, 730989501⟩) .empty)))) (.splitTheta 730961601 (.splitTheta
    730944862 (.splitTheta 730922542 .empty (.splitTheta 730933702 .empty (.covered
    .secondPositive ⟨42021683, 42034791⟩ ⟨730944862, 730950442⟩))) (.splitTheta 730950441
    (.covered .secondPositive ⟨42021683, 42034791⟩ ⟨730950441, 730956022⟩) (.splitTheta
    730956021 (.covered .secondPositive ⟨42021683, 42034791⟩ ⟨730956021, 730961602⟩) (.covered
    .secondPositive ⟨42021683, 42034791⟩ ⟨730961601, 730967182⟩)))) (.splitTheta 730978341
    (.splitTheta 730967181 (.covered .secondPositive ⟨42021683, 42034791⟩ ⟨730967181,
    730972762⟩) (.splitTheta 730972761 (.covered .secondPositive ⟨42021683, 42034791⟩
    ⟨730972761, 730978342⟩) (.covered .secondPositive ⟨42021683, 42034791⟩ ⟨730978341,
    730983921⟩))) (.splitTheta 730983920 (.covered .secondPositive ⟨42021683, 42034791⟩
    ⟨730983920, 730989501⟩) (.splitTheta 730989500 (.covered .secondPositive ⟨42021683,
    42034791⟩ ⟨730989500, 730995081⟩) (.covered .secondPositive ⟨42021683, 42034791⟩ ⟨730995080,
    731000661⟩)))))) (.splitTheta 730950441 (.splitTheta 730928122 (.splitTheta 730916963
    (.splitTheta 730911383 (.covered .secondPositive ⟨42034790, 42047898⟩ ⟨730911383,
    730916964⟩) (.covered .secondPositive ⟨42034790, 42047898⟩ ⟨730916963, 730922543⟩))
    (.splitTheta 730922542 (.covered .secondPositive ⟨42034790, 42047898⟩ ⟨730922542,
    730928123⟩) (.covered .secondPositive ⟨42034790, 42047898⟩ ⟨730928122, 730933703⟩)))
    (.splitTheta 730939282 (.splitTheta 730933702 (.covered .secondPositive ⟨42034790, 42047898⟩
    ⟨730933702, 730939283⟩) (.covered .secondPositive ⟨42034790, 42047898⟩ ⟨730939282,
    730944863⟩)) (.splitTheta 730944862 (.covered .secondPositive ⟨42034790, 42047898⟩
    ⟨730944862, 730950442⟩) (.covered .secondPositive ⟨42034790, 42047898⟩ ⟨730950441,
    730956022⟩)))) (.splitTheta 730972761 (.splitTheta 730961601 (.splitTheta 730956021
    (.covered .secondPositive ⟨42034790, 42047898⟩ ⟨730956021, 730961602⟩) (.covered
    .secondPositive ⟨42034790, 42047898⟩ ⟨730961601, 730967182⟩)) (.splitTheta 730967181
    (.covered .secondPositive ⟨42034790, 42047898⟩ ⟨730967181, 730972762⟩) (.covered
    .secondPositive ⟨42034790, 42047898⟩ ⟨730972761, 730978342⟩))) (.splitPhi 42034790 (.covered
    .secondPositive ⟨42034790, 42041345⟩ ⟨730978341, 731000661⟩) (.covered .secondPositive
    ⟨42041344, 42047898⟩ ⟨730978341, 731000661⟩))))) (.splitTheta 731151315 (.splitPhi 42047897
    (.splitTheta 731117836 (.splitTheta 731095517 (.covered .secondPositive ⟨42047897, 42054452⟩
    ⟨731089937, 731101098⟩) (.splitTheta 731106676 (.covered .secondPositive ⟨42047897,
    42054452⟩ ⟨731101097, 731112257⟩) (.covered .secondPositive ⟨42047897, 42054452⟩ ⟨731112256,
    731123417⟩))) (.splitTheta 731128996 (.covered .secondPositive ⟨42047897, 42054452⟩
    ⟨731123416, 731134576⟩) (.splitTheta 731140155 (.covered .secondPositive ⟨42047897,
    42054452⟩ ⟨731134575, 731145736⟩) .empty))) (.splitTheta 731112256 (.splitPhi 42054451
    (.splitTheta 731101097 (.covered .firstNegative ⟨42054451, 42061005⟩ ⟨731089937, 731106677⟩)
    (.covered .firstNegative ⟨42054451, 42061005⟩ ⟨731106676, 731117837⟩)) .empty) (.splitTheta
    731134575 (.splitTheta 731123416 (.splitPhi 42054451 (.covered .firstNegative ⟨42054451,
    42061005⟩ ⟨731117836, 731128997⟩) .empty) (.splitPhi 42054451 (.covered .firstNegative
    ⟨42054451, 42061005⟩ ⟨731128996, 731140156⟩) .empty)) .empty))) (.splitPhi 42044620
    (.splitPhi 42034790 (.splitPhi 41995468 (.splitPhi 41969254 (.covered .firstPositive
    ⟨41943040, 41995469⟩ ⟨731268491, 731290811⟩) .empty) (.splitPhi 42021683 .empty (.splitTheta
    731274071 (.covered .firstPositive ⟨42034790, 42041345⟩ ⟨731268491, 731279652⟩) (.covered
    .firstPositive ⟨42034790, 42041345⟩ ⟨731279651, 731290811⟩)))) (.splitTheta 731271281
    (.splitTheta 731268491 (.covered .secondPositive ⟨42041344, 42047898⟩ ⟨731268491,
    731271282⟩) (.covered .secondPositive ⟨42041344, 42047898⟩ ⟨731271281, 731274072⟩))
    (.splitPhi 42041344 (.covered .firstPositive ⟨42041344, 42044621⟩ ⟨731274071, 731285231⟩)
    (.covered .secondPositive ⟨42044620, 42047898⟩ ⟨731274071, 731285231⟩)))) .empty)))
    (.splitPhi 42044620 (.splitPhi 42034790 (.splitPhi 42021683 (.splitPhi 41995468 (.splitPhi
    41969254 (.splitTheta 731290810 (.covered .firstPositive ⟨41943040, 41995469⟩ ⟨731290810,
    731313131⟩) .empty) .empty) (.splitTheta 731313130 (.splitTheta 731290810 .empty (.covered
    .firstPositive ⟨42021683, 42034791⟩ ⟨731301970, 731324290⟩)) (.splitTheta 731335449
    (.covered .firstPositive ⟨42021683, 42034791⟩ ⟨731324289, 731346609⟩) .empty))) (.splitTheta
    731318709 (.splitTheta 731301970 (.splitTheta 731285230 (.covered .firstPositive ⟨42034790,
    42041345⟩ ⟨731279651, 731290811⟩) (.covered .firstPositive ⟨42034790, 42041345⟩ ⟨731290810,
    731307551⟩)) (.covered .firstPositive ⟨42034790, 42041345⟩ ⟨731307550, 731324290⟩))
    (.splitTheta 731341029 (.covered .firstPositive ⟨42034790, 42041345⟩ ⟨731324289, 731346609⟩)
    (.covered .firstPositive ⟨42034790, 42041345⟩ ⟨731346608, 731357769⟩)))) (.splitTheta
    731321499 (.splitPhi 42041344 (.splitTheta 731296390 (.covered .firstPositive ⟨42041344,
    42044621⟩ ⟨731285230, 731299181⟩) (.splitTheta 731310340 (.covered .firstPositive ⟨42041344,
    42044621⟩ ⟨731299180, 731313131⟩) (.covered .firstPositive ⟨42041344, 42044621⟩ ⟨731313130,
    731324290⟩))) (.splitTheta 731299180 (.splitTheta 731290810 (.covered .secondPositive
    ⟨42044620, 42047898⟩ ⟨731285230, 731293601⟩) (.covered .secondPositive ⟨42044620, 42047898⟩
    ⟨731293600, 731301971⟩)) (.splitTheta 731307550 (.covered .secondPositive ⟨42044620,
    42047898⟩ ⟨731301970, 731310341⟩) (.splitTheta 731315919 (.covered .firstPositive ⟨42044620,
    42047898⟩ ⟨731310340, 731318710⟩) (.covered .firstPositive ⟨42044620, 42047898⟩ ⟨731318709,
    731324290⟩))))) (.splitTheta 731329869 (.splitTheta 731324289 (.covered .firstPositive
    ⟨42041344, 42047898⟩ ⟨731324289, 731327080⟩) (.splitTheta 731327079 (.covered .firstPositive
    ⟨42041344, 42047898⟩ ⟨731327079, 731329870⟩) (.covered .firstPositive ⟨42041344, 42047898⟩
    ⟨731329869, 731332660⟩))) (.splitTheta 731335449 (.splitTheta 731332659 (.covered
    .firstPositive ⟨42041344, 42047898⟩ ⟨731332659, 731335450⟩) .empty) .empty)))) (.splitPhi
    42067558 (.splitTheta 731668717 (.covered .firstPositive ⟨42067558, 42069197⟩ ⟨731667016,
    731668961⟩) (.covered .firstPositive ⟨42067558, 42069197⟩ ⟨731670417, 731674305⟩))
    (.splitTheta 731668717 (.covered .firstPositive ⟨42069196, 42070836⟩ ⟨731667016, 731668961⟩)
    (.covered .secondNegative ⟨42069196, 42070836⟩ ⟨731670417, 731674305⟩))))) (.splitPhi
    42067558 (.splitPhi 42061004 (.splitTheta 731716575 (.covered .firstPositive ⟨42061004,
    42067559⟩ ⟨731715603, 731717548⟩) (.splitPhi 42047897 (.covered .firstPositive ⟨42047897,
    42061005⟩ ⟨731766133, 731773908⟩) (.covered .firstPositive ⟨42061004, 42067559⟩ ⟨731766133,
    731773908⟩))) (.splitTheta 731719004 (.splitTheta 731717061 (.splitTheta 731716089
    (.splitTheta 731715603 (.covered .firstPositive ⟨42067558, 42070836⟩ ⟨731715603, 731719491⟩)
    (.covered .firstPositive ⟨42067558, 42070836⟩ ⟨731715603, 731719491⟩)) (.splitTheta
    731716575 (.covered .firstPositive ⟨42067558, 42070836⟩ ⟨731715603, 731719491⟩) (.covered
    .firstPositive ⟨42067558, 42070836⟩ ⟨731715603, 731719491⟩))) (.covered .firstPositive
    ⟨42067558, 42070836⟩ ⟨731715603, 731719491⟩)) (.covered .firstPositive ⟨42067558, 42070836⟩
    ⟨731766133, 731773908⟩))) (.splitTheta 731718032 (.covered .secondNegative ⟨42070835,
    42074113⟩ ⟨731715603, 731718519⟩) (.splitTheta 731719004 (.covered .secondNegative
    ⟨42070835, 42074113⟩ ⟨731718518, 731719491⟩) (.splitTheta 731771964 (.covered
    .secondNegative ⟨42070835, 42074113⟩ ⟨731766133, 731772451⟩) (.covered .firstPositive
    ⟨42070835, 42074113⟩ ⟨731772450, 731773908⟩)))))) (.splitPhi 42077388 (.splitPhi 42074112
    (.splitTheta 731718518 (.splitTheta 731659971 (.splitTheta 731168054 (.splitTheta 731112256
    .empty (.splitTheta 731134575 .empty (.splitTheta 731156895 (.covered .firstNegative
    ⟨42074112, 42100327⟩ ⟨731156895, 731168055⟩) (.covered .firstNegative ⟨42074112, 42100327⟩
    ⟨731168054, 731179215⟩)))) (.covered .secondNegative ⟨42074112, 42075751⟩ ⟨731657299,
    731660215⟩)) (.splitTheta 731716575 (.splitTheta 731715603 (.covered .secondNegative
    ⟨42074112, 42077389⟩ ⟨731715603, 731719005⟩) (.splitTheta 731716089 (.covered
    .secondNegative ⟨42074112, 42077389⟩ ⟨731715603, 731719005⟩) (.covered .secondNegative
    ⟨42074112, 42077389⟩ ⟨731715603, 731719005⟩))) (.splitTheta 731717547 (.splitTheta 731717061
    (.covered .secondNegative ⟨42074112, 42077389⟩ ⟨731715603, 731719005⟩) (.covered
    .secondNegative ⟨42074112, 42077389⟩ ⟨731715603, 731719005⟩)) (.splitTheta 731718032
    (.covered .secondNegative ⟨42074112, 42077389⟩ ⟨731715603, 731719005⟩) (.covered
    .secondNegative ⟨42074112, 42077389⟩ ⟨731715603, 731719005⟩))))) (.splitTheta 731719004
    (.covered .secondNegative ⟨42074112, 42077389⟩ ⟨731719004, 731719491⟩) (.splitTheta
    731772450 (.covered .secondNegative ⟨42074112, 42077389⟩ ⟨731766133, 731772937⟩) (.covered
    .secondNegative ⟨42074112, 42077389⟩ ⟨731772936, 731773908⟩)))) (.splitTheta 731719004
    (.splitPhi 42075750 (.covered .firstNegative ⟨42075750, 42077389⟩ ⟨731657299, 731660215⟩)
    (.covered .secondNegative ⟨42077388, 42080666⟩ ⟨731715603, 731719491⟩)) (.splitTheta
    731772936 (.covered .secondNegative ⟨42077388, 42080666⟩ ⟨731766133, 731773422⟩) .empty)))
    (.splitPhi 42083942 (.splitPhi 42080665 (.splitTheta 731719004 (.splitTheta 731717061
    (.splitTheta 731716089 (.splitTheta 731715603 .empty (.covered .firstNegative ⟨42080665,
    42083943⟩ ⟨731715603, 731719491⟩)) (.splitTheta 731716575 .empty (.covered .firstNegative
    ⟨42080665, 42083943⟩ ⟨731715603, 731719491⟩))) (.splitTheta 731718032 (.splitTheta 731717547
    .empty (.covered .firstNegative ⟨42080665, 42083943⟩ ⟨731715603, 731719491⟩)) (.splitTheta
    731718518 .empty (.covered .firstNegative ⟨42080665, 42083943⟩ ⟨731715603, 731719491⟩))))
    (.covered .secondNegative ⟨42080665, 42083943⟩ ⟨731766133, 731773908⟩)) (.splitTheta
    731719004 (.covered .firstNegative ⟨42083942, 42087220⟩ ⟨731715603, 731719491⟩) (.covered
    .secondNegative ⟨42083942, 42087220⟩ ⟨731766133, 731773908⟩))) (.splitTheta 731715603
    (.splitTheta 731313130 (.splitPhi 42126540 (.splitTheta 731156895 (.splitTheta 731112256
    (.splitTheta 731089937 (.covered .firstNegative ⟨42100326, 42152756⟩ ⟨731089937, 731112257⟩)
    (.covered .firstNegative ⟨42100326, 42152756⟩ ⟨731112256, 731134576⟩)) (.splitTheta
    731134575 (.covered .firstNegative ⟨42100326, 42152756⟩ ⟨731134575, 731156896⟩) (.splitPhi
    42087219 (.covered .firstNegative ⟨42074112, 42100327⟩ ⟨731156895, 731168055⟩) (.covered
    .firstNegative ⟨42100326, 42152756⟩ ⟨731156895, 731179215⟩)))) (.splitPhi 42100326
    (.splitPhi 42087219 (.covered .firstNegative ⟨42074112, 42100327⟩ ⟨731168054, 731179215⟩)
    (.splitTheta 731268491 (.covered .firstNegative ⟨42100326, 42126541⟩ ⟨731223852, 731290811⟩)
    .empty)) (.covered .firstNegative ⟨42126540, 42152756⟩ ⟨731223852, 731313131⟩))) (.splitPhi
    42205184 (.splitTheta 731223852 (.splitTheta 731179214 (.covered .firstNegative ⟨42152755,
    42257613⟩ ⟨731179214, 731223853⟩) (.covered .firstNegative ⟨42152755, 42257613⟩ ⟨731223852,
    731268492⟩)) (.splitPhi 42152755 (.covered .firstNegative ⟨42152755, 42205185⟩ ⟨731268491,
    731357769⟩) (.covered .firstNegative ⟨42205184, 42257613⟩ ⟨731268491, 731357769⟩)))
    (.covered .firstNegative ⟨42257612, 42362471⟩ ⟨731179214, 731357769⟩))) (.splitPhi 42100326
    (.covered .firstNegative ⟨42100326, 42126541⟩ ⟨731711716, 731719491⟩) (.covered
    .firstNegative ⟨42126540, 42152756⟩ ⟨731711716, 731719491⟩))) (.splitPhi 42087219
    (.splitTheta 731718518 (.covered .firstNegative ⟨42087219, 42093773⟩ ⟨731717547, 731719491⟩)
    (.splitTheta 731771964 (.covered .firstNegative ⟨42087219, 42093773⟩ ⟨731766133, 731772937⟩)
    .empty)) (.splitPhi 42093772 (.splitTheta 731718518 (.covered .firstNegative ⟨42093772,
    42100327⟩ ⟨731717547, 731719491⟩) (.covered .firstNegative ⟨42093772, 42100327⟩ ⟨731766133,
    731773908⟩)) (.splitPhi 42126540 (.splitPhi 42100326 (.covered .firstNegative ⟨42100326,
    42113434⟩ ⟨731766133, 731773908⟩) (.splitPhi 42113433 (.covered .firstNegative ⟨42113433,
    42126541⟩ ⟨731766133, 731773908⟩) (.covered .firstNegative ⟨42126540, 42152756⟩ ⟨731766133,
    731773908⟩))) (.splitPhi 42152755 (.covered .firstNegative ⟨42152755, 42205185⟩ ⟨731812777,
    731843873⟩) (.splitPhi 42205184 (.covered .firstNegative ⟨42205184, 42257613⟩ ⟨731812777,
    731843873⟩) (.covered .firstNegative ⟨42257612, 42362471⟩ ⟨731812777, 731843873⟩)))))))))

/-- The kernel verifies the selected residual endpoint for every rectangle. -/
theorem coverChecked : cover.check = true := by
  gerver_kernel_decide

end GerverSofa.PartE.ReplayData.Bundle020

namespace GerverSofa.PartE.ReplayData.Bundle021

/-- Verified rectangles indexed by the lower endpoints of the subdivision cells. -/
def cover : RectangleCover :=
  .splitPhi 42067558 (.splitTheta 731246172 (.splitPhi 42008576 (.splitTheta 730632392
    (.splitPhi 41982361 (.splitTheta 730543115 (.splitTheta 730498476 (.splitPhi 41943040
    (.covered .firstPositive ⟨41943040, 41969255⟩ ⟨730464997, 730509637⟩) (.splitTheta 730476157
    (.splitTheta 730464997 (.covered .secondPositive ⟨41969254, 41995469⟩ ⟨730464997,
    730476158⟩) (.covered .secondPositive ⟨41969254, 41995469⟩ ⟨730476157, 730487318⟩))
    (.splitTheta 730487317 (.covered .secondPositive ⟨41969254, 41995469⟩ ⟨730487317,
    730498477⟩) (.covered .secondPositive ⟨41969254, 41995469⟩ ⟨730498476, 730509637⟩))))
    (.splitPhi 41969254 (.splitPhi 41943040 (.covered .firstPositive ⟨41943040, 41969255⟩
    ⟨730509636, 730554275⟩) (.covered .firstPositive ⟨41969254, 41982362⟩ ⟨730509636,
    730554275⟩)) (.covered .secondPositive ⟨41982361, 41995469⟩ ⟨730509636, 730554275⟩)))
    (.splitPhi 41969254 (.splitPhi 41943040 (.splitTheta 730576594 (.covered .firstPositive
    ⟨41943040, 41969255⟩ ⟨730554274, 730598914⟩) (.covered .firstPositive ⟨41943040, 41969255⟩
    ⟨730598913, 730643553⟩)) (.splitTheta 730598913 (.covered .firstPositive ⟨41969254,
    41982362⟩ ⟨730554274, 730610074⟩) (.covered .firstPositive ⟨41969254, 41982362⟩ ⟨730610073,
    730643553⟩))) (.splitTheta 730576594 (.covered .secondPositive ⟨41982361, 41995469⟩
    ⟨730554274, 730587754⟩) (.splitTheta 730610073 (.covered .secondPositive ⟨41982361,
    41995469⟩ ⟨730587753, 730621233⟩) (.covered .firstPositive ⟨41982361, 41995469⟩ ⟨730621232,
    730643553⟩))))) (.splitPhi 41995468 (.splitTheta 730531955 (.splitTheta 730498476 (.covered
    .secondPositive ⟨41995468, 42008577⟩ ⟨730464997, 730509637⟩) (.covered .secondPositive
    ⟨41995468, 42008577⟩ ⟨730509636, 730543116⟩)) (.splitTheta 730565434 (.covered
    .secondPositive ⟨41995468, 42008577⟩ ⟨730543115, 730576595⟩) (.splitTheta 730598913
    (.covered .secondPositive ⟨41995468, 42008577⟩ ⟨730576594, 730610074⟩) (.covered
    .secondPositive ⟨41995468, 42008577⟩ ⟨730610073, 730643553⟩)))) (.splitTheta 730531955
    (.splitTheta 730498476 (.covered .secondPositive ⟨42008576, 42021684⟩ ⟨730464997,
    730509637⟩) (.covered .secondPositive ⟨42008576, 42021684⟩ ⟨730509636, 730543116⟩))
    (.splitTheta 730565434 (.covered .secondPositive ⟨42008576, 42021684⟩ ⟨730543115,
    730576595⟩) (.splitTheta 730598913 (.covered .secondPositive ⟨42008576, 42021684⟩
    ⟨730576594, 730610074⟩) (.covered .secondPositive ⟨42008576, 42021684⟩ ⟨730610073,
    730643553⟩)))))) (.splitPhi 41982361 (.splitTheta 730799786 (.splitPhi 41943040 (.covered
    .firstPositive ⟨41943040, 41969255⟩ ⟨730732829, 730822107⟩) (.splitTheta 730743988
    (.splitTheta 730732829 (.covered .firstPositive ⟨41969254, 41995469⟩ ⟨730732829, 730743989⟩)
    (.covered .firstPositive ⟨41969254, 41995469⟩ ⟨730743988, 730755149⟩)) (.splitTheta
    730755148 (.covered .firstPositive ⟨41969254, 41995469⟩ ⟨730755148, 730766308⟩) (.splitTheta
    730766307 (.covered .firstPositive ⟨41969254, 41995469⟩ ⟨730766307, 730777468⟩) .empty))))
    (.splitTheta 730889063 (.splitPhi 41943040 (.covered .firstPositive ⟨41943040, 41969255⟩
    ⟨730822106, 730911384⟩) .empty) (.splitTheta 731201533 (.splitTheta 731179214 (.covered
    .firstPositive ⟨41943040, 41995469⟩ ⟨731179214, 731201534⟩) (.covered .firstPositive
    ⟨41943040, 41995469⟩ ⟨731201533, 731223853⟩)) (.splitTheta 731223852 (.covered
    .firstPositive ⟨41943040, 41995469⟩ ⟨731223852, 731246173⟩) (.covered .firstPositive
    ⟨41943040, 41995469⟩ ⟨731246172, 731268492⟩))))) (.splitTheta 730855585 (.splitPhi 41995468
    (.splitTheta 730788627 (.splitTheta 730743988 (.covered .secondPositive ⟨41995468, 42008577⟩
    ⟨730732829, 730755149⟩) (.splitTheta 730766307 (.covered .secondPositive ⟨41995468,
    42008577⟩ ⟨730755148, 730777468⟩) (.covered .secondPositive ⟨41995468, 42008577⟩ ⟨730777467,
    730799787⟩))) (.splitTheta 730810946 (.covered .secondPositive ⟨41995468, 42008577⟩
    ⟨730799786, 730822107⟩) (.splitTheta 730833265 (.covered .firstPositive ⟨41995468, 42008577⟩
    ⟨730822106, 730844426⟩) (.covered .firstPositive ⟨41995468, 42008577⟩ ⟨730844425,
    730866745⟩)))) (.splitTheta 730788627 (.splitTheta 730743988 (.covered .secondPositive
    ⟨42008576, 42021684⟩ ⟨730732829, 730755149⟩) (.splitTheta 730766307 (.covered
    .secondPositive ⟨42008576, 42021684⟩ ⟨730755148, 730777468⟩) (.covered .secondPositive
    ⟨42008576, 42021684⟩ ⟨730777467, 730799787⟩))) .empty)) (.splitTheta 731179214 (.splitPhi
    41995468 (.splitTheta 730877904 (.covered .firstPositive ⟨41995468, 42008577⟩ ⟨730866744,
    730889064⟩) (.splitTheta 730900223 (.covered .firstPositive ⟨41995468, 42008577⟩ ⟨730889063,
    730911384⟩) .empty)) .empty) (.splitTheta 731212693 (.splitTheta 731190374 (.covered
    .firstPositive ⟨41995468, 42021684⟩ ⟨731190374, 731201534⟩) (.splitTheta 731201533 (.covered
    .firstPositive ⟨41995468, 42021684⟩ ⟨731201533, 731212694⟩) (.covered .firstPositive
    ⟨41995468, 42021684⟩ ⟨731212693, 731223853⟩))) (.splitTheta 731223852 (.covered
    .firstPositive ⟨41995468, 42021684⟩ ⟨731223852, 731235013⟩) (.splitTheta 731235012 (.covered
    .firstPositive ⟨41995468, 42021684⟩ ⟨731235012, 731246173⟩) (.covered .firstPositive
    ⟨41995468, 42021684⟩ ⟨731246172, 731257332⟩)))))))) (.splitTheta 730844425 (.splitTheta
    730677030 (.splitTheta 730554274 (.splitPhi 42021683 (.splitTheta 730487317 (.covered
    .secondPositive ⟨42021683, 42034791⟩ ⟨730464997, 730498477⟩) (.splitTheta 730520796
    (.covered .secondPositive ⟨42021683, 42034791⟩ ⟨730498476, 730531956⟩) (.covered
    .secondPositive ⟨42021683, 42034791⟩ ⟨730531955, 730565435⟩))) (.splitPhi 42034790
    (.splitTheta 730487317 (.covered .firstNegative ⟨42034790, 42047898⟩ ⟨730464997, 730498477⟩)
    (.splitTheta 730520796 (.covered .firstNegative ⟨42034790, 42047898⟩ ⟨730498476, 730531956⟩)
    (.covered .secondPositive ⟨42034790, 42047898⟩ ⟨730531955, 730565435⟩))) (.splitTheta
    730487317 (.covered .firstNegative ⟨42047897, 42074113⟩ ⟨730464997, 730509637⟩) .empty)))
    (.splitPhi 42034790 (.splitPhi 42021683 (.splitTheta 730587753 (.covered .secondPositive
    ⟨42021683, 42034791⟩ ⟨730565434, 730598914⟩) (.splitTheta 730621232 (.covered
    .secondPositive ⟨42021683, 42034791⟩ ⟨730598913, 730632393⟩) .empty)) (.splitTheta 730587753
    (.covered .secondPositive ⟨42034790, 42047898⟩ ⟨730565434, 730598914⟩) (.splitTheta
    730610073 (.covered .firstNegative ⟨42034790, 42047898⟩ ⟨730598913, 730621233⟩) (.covered
    .secondPositive ⟨42034790, 42047898⟩ ⟨730621232, 730643553⟩)))) (.splitTheta 730643552
    .empty (.splitTheta 730665871 (.covered .firstNegative ⟨42047897, 42074113⟩ ⟨730665871,
    730677031⟩) (.covered .firstNegative ⟨42047897, 42074113⟩ ⟨730677030, 730688191⟩)))))
    (.splitPhi 42034790 (.splitPhi 42021683 (.splitTheta 730777467 (.splitTheta 730743988
    (.covered .secondPositive ⟨42021683, 42034791⟩ ⟨730732829, 730755149⟩) (.splitTheta
    730766307 (.covered .secondPositive ⟨42021683, 42034791⟩ ⟨730755148, 730777468⟩) .empty))
    .empty) (.splitTheta 730777467 (.splitTheta 730743988 (.covered .secondPositive ⟨42034790,
    42047898⟩ ⟨730732829, 730755149⟩) .empty) .empty)) (.splitTheta 730721669 (.splitTheta
    730699350 (.splitTheta 730688190 (.covered .firstNegative ⟨42047897, 42074113⟩ ⟨730688190,
    730699351⟩) (.covered .firstNegative ⟨42047897, 42074113⟩ ⟨730699350, 730710510⟩))
    (.splitTheta 730710509 (.covered .firstNegative ⟨42047897, 42074113⟩ ⟨730710509, 730721670⟩)
    (.covered .firstNegative ⟨42047897, 42074113⟩ ⟨730721669, 730732830⟩))) (.splitPhi 42047897
    (.splitTheta 730755148 (.covered .firstNegative ⟨42047897, 42061005⟩ ⟨730732829, 730766308⟩)
    (.splitTheta 730777467 (.covered .firstNegative ⟨42047897, 42061005⟩ ⟨730766307, 730788628⟩)
    (.splitTheta 730799786 (.covered .firstNegative ⟨42047897, 42061005⟩ ⟨730788627, 730810947⟩)
    .empty))) (.splitTheta 730788627 (.covered .firstNegative ⟨42061004, 42074113⟩ ⟨730732829,
    730799787⟩) (.covered .firstNegative ⟨42061004, 42074113⟩ ⟨730799786, 730822107⟩))))))
    (.splitPhi 42034790 (.splitTheta 731195953 (.splitTheta 730900223 .empty (.splitPhi 42021683
    (.covered .firstPositive ⟨42021683, 42028237⟩ ⟨731179214, 731201534⟩) (.splitPhi 42028236
    (.splitTheta 731190374 (.covered .firstPositive ⟨42028236, 42034791⟩ ⟨731179214, 731195954⟩)
    .empty) .empty))) (.splitTheta 731218273 (.splitTheta 731207113 (.splitTheta 731201533
    (.splitPhi 42028236 (.covered .firstPositive ⟨42021683, 42034791⟩ ⟨731201533, 731207114⟩)
    .empty) (.splitPhi 42028236 (.covered .firstPositive ⟨42021683, 42034791⟩ ⟨731207113,
    731212694⟩) .empty)) (.splitTheta 731212693 (.splitPhi 42028236 (.covered .firstPositive
    ⟨42021683, 42034791⟩ ⟨731212693, 731218274⟩) .empty) (.splitPhi 42028236 (.covered
    .firstPositive ⟨42021683, 42034791⟩ ⟨731218273, 731223853⟩) .empty))) (.splitPhi 42028236
    (.splitTheta 731223852 (.covered .firstPositive ⟨42021683, 42034791⟩ ⟨731223852, 731229433⟩)
    (.splitTheta 731229432 (.covered .firstPositive ⟨42021683, 42034791⟩ ⟨731229432, 731235013⟩)
    .empty)) .empty))) (.splitPhi 42044620 (.splitTheta 731212693 .empty (.splitTheta 731229432
    .empty (.splitTheta 731240592 .empty (.covered .secondPositive ⟨42041344, 42047898⟩
    ⟨731246172, 731248963⟩)))) (.splitTheta 730950441 (.splitPhi 42054451 (.splitTheta 730933702
    (.splitTheta 730922542 .empty (.covered .firstNegative ⟨42047897, 42061005⟩ ⟨730933702,
    730939283⟩)) (.splitTheta 730939282 (.covered .firstNegative ⟨42047897, 42061005⟩
    ⟨730939282, 730944863⟩) (.splitTheta 730944862 (.covered .firstNegative ⟨42047897, 42061005⟩
    ⟨730944862, 730950442⟩) (.covered .firstNegative ⟨42047897, 42061005⟩ ⟨730950441,
    730956022⟩)))) (.covered .firstNegative ⟨42061004, 42074113⟩ ⟨730911383, 730956022⟩))
    (.splitPhi 42054451 (.splitTheta 730961601 (.splitTheta 730956021 (.covered .firstNegative
    ⟨42047897, 42061005⟩ ⟨730956021, 730961602⟩) (.covered .firstNegative ⟨42047897, 42061005⟩
    ⟨730961601, 730967182⟩)) (.splitPhi 42047897 (.splitTheta 730983920 (.covered
    .secondPositive ⟨42047897, 42054452⟩ ⟨730967181, 730989501⟩) (.covered .firstNegative
    ⟨42047897, 42054452⟩ ⟨730989500, 731000661⟩)) (.covered .firstNegative ⟨42054451, 42061005⟩
    ⟨730967181, 731000661⟩))) (.splitTheta 730978341 (.covered .firstNegative ⟨42061004,
    42074113⟩ ⟨730956021, 730989501⟩) .empty))))))) (.splitPhi 42057728 (.splitTheta 731310340
    (.splitPhi 42047897 (.splitTheta 731262911 (.splitTheta 731254541 (.splitTheta 731248962
    (.covered .secondPositive ⟨42041344, 42047898⟩ ⟨731248962, 731251753⟩) (.splitTheta
    731251752 (.splitPhi 42034790 .empty (.covered .secondPositive ⟨42041344, 42047898⟩
    ⟨731251752, 731254542⟩)) (.covered .secondPositive ⟨42041344, 42047898⟩ ⟨731254541,
    731257332⟩))) (.splitPhi 42034790 (.splitPhi 42008576 (.covered .firstPositive ⟨41995468,
    42021684⟩ ⟨731257331, 731268492⟩) (.splitPhi 42021683 .empty (.covered .firstPositive
    ⟨42034790, 42041345⟩ ⟨731257331, 731268492⟩))) (.splitTheta 731257331 (.covered
    .secondPositive ⟨42041344, 42047898⟩ ⟨731257331, 731260122⟩) (.splitTheta 731260121
    (.covered .secondPositive ⟨42041344, 42047898⟩ ⟨731260121, 731262912⟩) (.covered
    .secondPositive ⟨42041344, 42047898⟩ ⟨731262911, 731265702⟩))))) (.splitTheta 731285230
    (.splitTheta 731276861 (.splitPhi 42044620 (.covered .secondPositive ⟨42041344, 42047898⟩
    ⟨731265701, 731268492⟩) (.covered .secondPositive ⟨42047897, 42051175⟩ ⟨731268491,
    731279652⟩)) (.covered .secondPositive ⟨42047897, 42051175⟩ ⟨731279651, 731288021⟩))
    (.splitTheta 731293600 (.covered .secondPositive ⟨42047897, 42051175⟩ ⟨731288020,
    731296391⟩) (.splitTheta 731301970 (.covered .secondPositive ⟨42047897, 42051175⟩
    ⟨731296390, 731304761⟩) (.covered .secondPositive ⟨42047897, 42051175⟩ ⟨731304760,
    731313131⟩))))) (.splitTheta 731290810 (.splitPhi 42051174 (.splitTheta 731274071 (.covered
    .secondPositive ⟨42051174, 42054452⟩ ⟨731268491, 731276862⟩) (.splitTheta 731282441
    (.covered .secondPositive ⟨42051174, 42054452⟩ ⟨731276861, 731285231⟩) (.covered
    .secondPositive ⟨42051174, 42054452⟩ ⟨731285230, 731293601⟩))) (.splitPhi 42054451
    (.splitTheta 731274071 (.covered .secondPositive ⟨42054451, 42057729⟩ ⟨731268491,
    731276862⟩) (.splitTheta 731282441 (.covered .secondPositive ⟨42054451, 42057729⟩
    ⟨731276861, 731285231⟩) (.covered .secondPositive ⟨42054451, 42057729⟩ ⟨731285230,
    731293601⟩))) (.splitTheta 731274071 (.covered .firstNegative ⟨42057728, 42061005⟩
    ⟨731268491, 731276862⟩) (.splitTheta 731282441 (.covered .secondPositive ⟨42057728,
    42061005⟩ ⟨731276861, 731285231⟩) (.covered .secondPositive ⟨42057728, 42061005⟩ ⟨731285230,
    731293601⟩))))) (.splitPhi 42051174 (.splitTheta 731299180 (.covered .secondPositive
    ⟨42051174, 42054452⟩ ⟨731293600, 731301971⟩) (.splitTheta 731307550 (.covered
    .secondPositive ⟨42051174, 42054452⟩ ⟨731301970, 731310341⟩) .empty)) (.splitPhi 42054451
    (.splitTheta 731299180 (.covered .secondPositive ⟨42054451, 42057729⟩ ⟨731293600,
    731301971⟩) (.splitTheta 731304760 (.covered .secondPositive ⟨42054451, 42057729⟩
    ⟨731301970, 731307551⟩) (.covered .secondPositive ⟨42054451, 42057729⟩ ⟨731307550,
    731313131⟩))) (.splitTheta 731301970 (.splitTheta 731296390 (.covered .secondPositive
    ⟨42057728, 42061005⟩ ⟨731293600, 731299181⟩) (.covered .secondPositive ⟨42057728, 42061005⟩
    ⟨731299180, 731304761⟩)) (.splitTheta 731307550 (.covered .secondPositive ⟨42057728,
    42061005⟩ ⟨731304760, 731310341⟩) .empty)))))) (.splitPhi 42021683 (.splitPhi 41995468
    (.splitPhi 41943040 (.splitTheta 731789455 (.covered .firstPositive ⟨41943040, 41995469⟩
    ⟨731750586, 731797230⟩) (.covered .firstPositive ⟨41943040, 41995469⟩ ⟨731843872,
    731859421⟩)) (.splitTheta 731793342 (.covered .firstPositive ⟨41995468, 42021684⟩
    ⟨731750586, 731797230⟩) (.covered .firstPositive ⟨41995468, 42021684⟩ ⟨731843872,
    731859421⟩))) (.splitTheta 731770020 (.covered .firstPositive ⟨42021683, 42047898⟩
    ⟨731750586, 731773908⟩) (.splitTheta 731793342 (.covered .firstPositive ⟨42021683, 42047898⟩
    ⟨731773907, 731797230⟩) (.covered .firstPositive ⟨42021683, 42047898⟩ ⟨731843872,
    731859421⟩)))) (.splitTheta 731787512 (.splitTheta 731764190 (.covered .firstPositive
    ⟨42047897, 42061005⟩ ⟨731750586, 731766134⟩) (.covered .firstPositive ⟨42047897, 42061005⟩
    ⟨731773907, 731789456⟩)) (.splitTheta 731826381 (.covered .firstPositive ⟨42047897,
    42061005⟩ ⟨731812777, 731828325⟩) (.covered .firstPositive ⟨42047897, 42061005⟩ ⟨731859420,
    731874969⟩))))) (.splitPhi 42064281 (.splitTheta 731788483 (.splitTheta 731762246
    (.splitTheta 731310340 (.splitTheta 731290810 .empty (.splitTheta 731301970 .empty
    (.splitTheta 731307550 (.covered .firstNegative ⟨42061004, 42067559⟩ ⟨731307550, 731310341⟩)
    (.covered .firstNegative ⟨42061004, 42067559⟩ ⟨731310340, 731313131⟩)))) (.covered
    .firstPositive ⟨42061004, 42067559⟩ ⟨731750586, 731763219⟩)) (.splitTheta 731765162
    (.covered .firstPositive ⟨42061004, 42067559⟩ ⟨731763218, 731766134⟩) (.covered
    .firstPositive ⟨42061004, 42067559⟩ ⟨731773907, 731789456⟩))) (.splitTheta 731827353
    (.covered .firstPositive ⟨42061004, 42067559⟩ ⟨731812777, 731828325⟩) (.covered
    .firstPositive ⟨42061004, 42067559⟩ ⟨731859420, 731874969⟩))) (.splitTheta 731765648
    (.splitTheta 731761275 (.splitTheta 731307550 (.splitTheta 731285230 (.covered
    .firstNegative ⟨42067558, 42074113⟩ ⟨731268491, 731290811⟩) (.covered .firstNegative
    ⟨42067558, 42074113⟩ ⟨731290810, 731313131⟩)) (.covered .firstPositive ⟨42067558, 42070836⟩
    ⟨731750586, 731761762⟩)) (.covered .firstPositive ⟨42067558, 42070836⟩ ⟨731761761,
    731766134⟩)) (.splitTheta 731788483 (.splitTheta 731787997 (.covered .firstPositive
    ⟨42067558, 42070836⟩ ⟨731773907, 731788484⟩) .empty) (.splitTheta 731827353 (.splitTheta
    731819579 (.splitTheta 731815692 (.covered .firstPositive ⟨42067558, 42074113⟩ ⟨731812777,
    731816665⟩) (.covered .firstPositive ⟨42067558, 42074113⟩ ⟨731816664, 731820552⟩))
    (.splitTheta 731824437 (.covered .firstPositive ⟨42067558, 42074113⟩ ⟨731820551, 731825410⟩)
    (.covered .firstPositive ⟨42067558, 42074113⟩ ⟨731825409, 731828325⟩))) (.splitTheta
    731869137 (.covered .firstPositive ⟨42067558, 42074113⟩ ⟨731859420, 731870110⟩) (.covered
    .firstPositive ⟨42067558, 42074113⟩ ⟨731870109, 731874969⟩)))))))) (.splitPhi 42080665
    (.splitTheta 731765648 (.splitPhi 42074112 (.splitPhi 42070835 (.splitTheta 731755444
    (.covered .secondNegative ⟨42070835, 42074113⟩ ⟨731750586, 731755931⟩) (.splitTheta
    731761275 (.covered .secondNegative ⟨42070835, 42074113⟩ ⟨731755930, 731761762⟩) (.covered
    .secondNegative ⟨42070835, 42074113⟩ ⟨731761761, 731766134⟩))) (.splitTheta 731301970
    (.splitTheta 730710509 (.splitTheta 730554274 (.covered .firstNegative ⟨42074112, 42100327⟩
    ⟨730464997, 730576595⟩) (.splitTheta 730643552 (.covered .firstNegative ⟨42074112, 42100327⟩
    ⟨730576594, 730665872⟩) (.covered .firstNegative ⟨42074112, 42100327⟩ ⟨730665871,
    730732830⟩))) (.splitTheta 730933702 (.splitTheta 730777467 (.covered .firstNegative
    ⟨42074112, 42100327⟩ ⟨730732829, 730799787⟩) (.splitTheta 730799786 .empty (.covered
    .firstNegative ⟨42074112, 42100327⟩ ⟨730911383, 730956022⟩))) (.splitTheta 730978341
    (.covered .firstNegative ⟨42074112, 42100327⟩ ⟨730956021, 731000661⟩) (.splitTheta 731279651
    (.covered .firstNegative ⟨42074112, 42087220⟩ ⟨731268491, 731290811⟩) (.covered
    .firstNegative ⟨42074112, 42087220⟩ ⟨731290810, 731313131⟩))))) (.splitTheta 731755930
    (.covered .secondNegative ⟨42074112, 42077389⟩ ⟨731750586, 731756417⟩) (.splitTheta
    731762246 (.covered .secondNegative ⟨42074112, 42077389⟩ ⟨731756416, 731762733⟩) (.covered
    .secondNegative ⟨42074112, 42077389⟩ ⟨731762732, 731766134⟩))))) (.splitPhi 42077388
    (.splitTheta 731756416 (.covered .secondNegative ⟨42077388, 42080666⟩ ⟨731750586,
    731756903⟩) (.splitTheta 731763218 (.covered .secondNegative ⟨42077388, 42080666⟩
    ⟨731756902, 731763705⟩) (.covered .secondNegative ⟨42077388, 42080666⟩ ⟨731763704,
    731766134⟩))) (.splitTheta 731756902 (.covered .secondNegative ⟨42080665, 42083943⟩
    ⟨731750586, 731757389⟩) (.splitTheta 731764190 (.covered .secondNegative ⟨42080665,
    42083943⟩ ⟨731757388, 731764677⟩) (.covered .secondNegative ⟨42080665, 42083943⟩ ⟨731764676,
    731766134⟩))))) (.splitPhi 42074112 (.splitTheta 731788969 (.splitPhi 42070835 (.splitTheta
    731780224 (.covered .secondNegative ⟨42070835, 42074113⟩ ⟨731773907, 731780710⟩) (.covered
    .secondNegative ⟨42070835, 42074113⟩ ⟨731780709, 731788484⟩)) (.splitTheta 731781195
    (.covered .secondNegative ⟨42074112, 42077389⟩ ⟨731773907, 731781682⟩) (.covered
    .secondNegative ⟨42074112, 42077389⟩ ⟨731781681, 731789456⟩))) (.splitTheta 731827353
    (.splitTheta 731819579 .empty (.splitTheta 731823466 .empty (.splitTheta 731825409 (.covered
    .secondNegative ⟨42074112, 42080666⟩ ⟨731824437, 731826382⟩) (.covered .secondNegative
    ⟨42074112, 42080666⟩ ⟨731826381, 731828325⟩)))) (.splitTheta 731867194 (.splitTheta
    731862335 (.covered .secondNegative ⟨42074112, 42080666⟩ ⟨731859420, 731863308⟩) (.covered
    .secondNegative ⟨42074112, 42080666⟩ ⟨731863307, 731868167⟩)) (.splitTheta 731872053
    (.covered .secondNegative ⟨42074112, 42080666⟩ ⟨731868166, 731873025⟩) (.covered
    .secondNegative ⟨42074112, 42080666⟩ ⟨731873024, 731874969⟩))))) (.splitTheta 731781681
    (.splitPhi 42077388 (.covered .secondNegative ⟨42077388, 42080666⟩ ⟨731773907, 731782168⟩)
    (.splitTheta 731780224 (.covered .secondNegative ⟨42080665, 42083943⟩ ⟨731773907,
    731780710⟩) .empty)) (.splitTheta 731815692 (.splitPhi 42077388 (.covered .secondNegative
    ⟨42077388, 42080666⟩ ⟨731782167, 731789456⟩) (.splitTheta 731786540 .empty (.splitTheta
    731788483 .empty (.splitTheta 731813748 (.covered .secondNegative ⟨42080665, 42087220⟩
    ⟨731812777, 731814721⟩) (.covered .secondNegative ⟨42080665, 42087220⟩ ⟨731814720,
    731816665⟩))))) (.splitTheta 731827353 (.splitTheta 731821522 (.splitTheta 731817635
    (.covered .secondNegative ⟨42080665, 42087220⟩ ⟨731816664, 731818608⟩) (.splitTheta
    731819579 (.covered .secondNegative ⟨42080665, 42087220⟩ ⟨731818607, 731820552⟩) (.covered
    .secondNegative ⟨42080665, 42087220⟩ ⟨731820551, 731822495⟩))) (.splitTheta 731824437
    (.covered .secondNegative ⟨42080665, 42087220⟩ ⟨731822494, 731825410⟩) (.covered
    .secondNegative ⟨42080665, 42087220⟩ ⟨731825409, 731828325⟩))) (.splitTheta 731863307
    (.covered .secondNegative ⟨42080665, 42087220⟩ ⟨731859420, 731864280⟩) (.splitTheta
    731869137 (.covered .secondNegative ⟨42080665, 42087220⟩ ⟨731864279, 731870110⟩) (.covered
    .secondNegative ⟨42080665, 42087220⟩ ⟨731870109, 731874969⟩)))))))) (.splitPhi 42087219
    (.splitTheta 731765648 (.splitPhi 42083942 (.splitTheta 731758360 (.covered .firstNegative
    ⟨42083942, 42087220⟩ ⟨731750586, 731758846⟩) (.covered .secondNegative ⟨42083942, 42087220⟩
    ⟨731758845, 731766134⟩)) (.splitTheta 731759331 (.splitTheta 731301970 (.covered
    .firstNegative ⟨42087219, 42100327⟩ ⟨731268491, 731313131⟩) (.covered .firstNegative
    ⟨42087219, 42093773⟩ ⟨731750586, 731760304⟩)) (.covered .firstNegative ⟨42087219, 42093773⟩
    ⟨731760303, 731766134⟩))) (.splitTheta 731788483 (.splitPhi 42083942 (.covered
    .secondNegative ⟨42083942, 42087220⟩ ⟨731773907, 731780710⟩) (.splitTheta 731778766
    (.covered .firstNegative ⟨42087219, 42093773⟩ ⟨731773907, 731779739⟩) (.splitTheta 731784596
    (.covered .firstNegative ⟨42087219, 42093773⟩ ⟨731779738, 731785569⟩) (.covered
    .firstNegative ⟨42087219, 42093773⟩ ⟨731785568, 731789456⟩)))) (.splitTheta 731827353
    (.splitTheta 731820551 (.splitTheta 731814720 (.covered .secondNegative ⟨42087219, 42093773⟩
    ⟨731812777, 731815693⟩) (.splitTheta 731817635 (.covered .secondNegative ⟨42087219,
    42093773⟩ ⟨731815692, 731818608⟩) (.covered .secondNegative ⟨42087219, 42093773⟩ ⟨731818607,
    731821523⟩))) (.splitTheta 731824437 (.covered .secondNegative ⟨42087219, 42093773⟩
    ⟨731821522, 731825410⟩) (.covered .secondNegative ⟨42087219, 42093773⟩ ⟨731825409,
    731828325⟩))) (.splitTheta 731864279 (.covered .secondNegative ⟨42087219, 42093773⟩
    ⟨731859420, 731865251⟩) (.splitTheta 731871081 (.covered .secondNegative ⟨42087219,
    42093773⟩ ⟨731865250, 731872054⟩) (.covered .secondNegative ⟨42087219, 42093773⟩ ⟨731872053,
    731874969⟩)))))) (.splitTheta 731805003 (.splitPhi 42100326 (.splitTheta 731765162
    (.splitPhi 42093772 (.covered .firstNegative ⟨42093772, 42100327⟩ ⟨731750586, 731766134⟩)
    (.splitTheta 730688190 (.splitTheta 730509636 (.covered .firstNegative ⟨42100326, 42152756⟩
    ⟨730464997, 730554275⟩) (.splitTheta 730598913 (.covered .firstNegative ⟨42100326, 42152756⟩
    ⟨730554274, 730643553⟩) (.covered .firstNegative ⟨42100326, 42152756⟩ ⟨730643552,
    730732830⟩))) (.splitTheta 730911383 (.splitTheta 730777467 (.covered .firstNegative
    ⟨42100326, 42152756⟩ ⟨730732829, 730822107⟩) .empty) (.splitTheta 730956021 .empty (.covered
    .firstNegative ⟨42100326, 42126541⟩ ⟨731313130, 731357769⟩))))) (.covered .firstNegative
    ⟨42093772, 42100327⟩ ⟨731773907, 731789456⟩)) (.splitPhi 42205184 (.splitPhi 42152755
    (.splitTheta 731335449 (.splitTheta 730822106 .empty (.splitPhi 42126540 (.covered
    .firstNegative ⟨42126540, 42152756⟩ ⟨731313130, 731357769⟩) .empty)) (.covered
    .firstNegative ⟨42152755, 42205185⟩ ⟨731750586, 731812778⟩)) (.covered .firstNegative
    ⟨42205184, 42257613⟩ ⟨731750586, 731812778⟩)) (.splitPhi 42362470 (.splitPhi 42257612
    (.splitTheta 730911383 (.splitTheta 730375720 (.covered .firstNegative ⟨42257612, 42362471⟩
    ⟨730286443, 730464998⟩) (.covered .firstNegative ⟨42257612, 42362471⟩ ⟨730822106,
    731000661⟩)) (.covered .firstNegative ⟨42257612, 42362471⟩ ⟨731750586, 731812778⟩))
    (.splitTheta 730286443 (.covered .firstNegative ⟨42362470, 42572186⟩ ⟨729929335, 730464998⟩)
    (.splitTheta 730464997 .empty (.covered .firstNegative ⟨42362470, 42572186⟩ ⟨731000660,
    731357769⟩)))) (.splitPhi 42572185 (.splitTheta 730464997 (.covered .firstNegative
    ⟨42572185, 42781901⟩ ⟨729929335, 730643553⟩) (.covered .firstNegative ⟨42572185, 42781901⟩
    ⟨731000660, 731357769⟩)) (.splitPhi 42781900 (.covered .firstNegative ⟨42781900, 43201332⟩
    ⟨730643552, 731357769⟩) (.covered .firstNegative ⟨43201331, 43620762⟩ ⟨730643552,
    731357769⟩)))))) (.splitTheta 731827353 (.splitPhi 42093772 (.covered .firstNegative
    ⟨42093772, 42100327⟩ ⟨731812777, 731828325⟩) (.splitPhi 42100326 (.covered .firstNegative
    ⟨42100326, 42113434⟩ ⟨731812777, 731828325⟩) (.splitPhi 42113433 (.covered .firstNegative
    ⟨42113433, 42126541⟩ ⟨731812777, 731828325⟩) (.covered .firstNegative ⟨42126540, 42152756⟩
    ⟨731812777, 731828325⟩)))) (.splitPhi 42100326 (.splitPhi 42093772 (.splitTheta 731869137
    (.covered .firstNegative ⟨42093772, 42100327⟩ ⟨731859420, 731870110⟩) (.covered
    .firstNegative ⟨42093772, 42100327⟩ ⟨731870109, 731874969⟩)) (.splitTheta 731871081
    (.covered .firstNegative ⟨42100326, 42113434⟩ ⟨731859420, 731873025⟩) .empty)) (.splitPhi
    42126540 (.splitPhi 42113433 (.covered .firstNegative ⟨42113433, 42126541⟩ ⟨731859420,
    731874969⟩) (.covered .firstNegative ⟨42126540, 42152756⟩ ⟨731859420, 731874969⟩))
    (.splitPhi 42152755 (.covered .firstNegative ⟨42152755, 42205185⟩ ⟨731843872, 731874969⟩)
    (.splitPhi 42205184 (.covered .firstNegative ⟨42205184, 42257613⟩ ⟨731843872, 731874969⟩)
    (.covered .firstNegative ⟨42257612, 42362471⟩ ⟨731843872, 731874969⟩)))))))))

/-- The kernel verifies the selected residual endpoint for every rectangle. -/
theorem coverChecked : cover.check = true := by
  gerver_kernel_decide

end GerverSofa.PartE.ReplayData.Bundle021

namespace GerverSofa.PartE.ReplayData.Bundle022

/-- Verified rectangles indexed by the lower endpoints of the subdivision cells. -/
def cover : RectangleCover :=
  .splitPhi 42194223 (.splitTheta 733007052 (.splitPhi 42156830 (.splitTheta 732495872 .empty
    (.splitTheta 732640051 (.splitPhi 42144366 (.splitTheta 732561408 (.splitTheta 732535193
    (.covered .secondNegative ⟨42144366, 42156831⟩ ⟨732508979, 732548301⟩) .empty) .empty)
    (.splitTheta 732561408 (.splitTheta 732535193 (.covered .firstNegative ⟨42156830, 42169295⟩
    ⟨732508979, 732548301⟩) .empty) .empty)) .empty)) (.splitTheta 732377907 (.splitPhi 42169294
    (.splitTheta 732168192 (.splitTheta 732010905 .empty (.splitTheta 732037120 .empty (.covered
    .firstNegative ⟨42169294, 42194224⟩ ⟨732063334, 732194407⟩))) (.splitTheta 732273049
    (.covered .firstNegative ⟨42169294, 42194224⟩ ⟨732194406, 732299265⟩) (.covered
    .firstNegative ⟨42169294, 42194224⟩ ⟨732299264, 732404122⟩))) (.splitTheta 731958476
    (.splitTheta 731643904 (.covered .firstNegative ⟨42194223, 42244080⟩ ⟨731486617, 731696333⟩)
    (.splitTheta 731801190 (.covered .firstNegative ⟨42194223, 42244080⟩ ⟨731696332, 731853620⟩)
    (.covered .firstNegative ⟨42194223, 42244080⟩ ⟨731853619, 732010906⟩))) (.splitTheta
    732168192 (.splitTheta 732115763 (.covered .firstNegative ⟨42194223, 42244080⟩ ⟨732010905,
    732168193⟩) .empty) .empty))) (.splitTheta 732718694 (.splitTheta 732535193 (.splitTheta
    732456550 (.splitPhi 42169294 (.covered .firstNegative ⟨42169294, 42194224⟩ ⟨732404121,
    732482765⟩) .empty) (.splitPhi 42169294 (.covered .firstNegative ⟨42169294, 42194224⟩
    ⟨732482764, 732561409⟩) .empty)) .empty) .empty))) (.splitTheta 733714841 (.splitTheta
    733321625 .empty (.splitPhi 42144366 (.splitTheta 733505126 (.splitTheta 733400268 .empty
    (.splitTheta 733426483 .empty (.covered .secondNegative ⟨42144366, 42169295⟩ ⟨733452697,
    733531341⟩))) (.splitTheta 733583769 (.covered .secondNegative ⟨42144366, 42169295⟩
    ⟨733531340, 733609985⟩) (.splitTheta 733662412 (.covered .secondNegative ⟨42144366,
    42169295⟩ ⟨733609984, 733688628⟩) .empty))) (.splitPhi 42169294 (.splitTheta 733531340
    (.splitTheta 733452697 (.splitTheta 733374054 .empty (.covered .secondNegative ⟨42169294,
    42194224⟩ ⟨733400268, 733478913⟩)) (.covered .secondNegative ⟨42169294, 42194224⟩
    ⟨733478912, 733557556⟩)) (.splitTheta 733609984 (.covered .secondNegative ⟨42169294,
    42194224⟩ ⟨733557555, 733636199⟩) .empty)) (.splitTheta 733478912 (.splitTheta 733400268
    (.covered .secondNegative ⟨42194223, 42219152⟩ ⟨733347840, 733426484⟩) (.covered
    .secondNegative ⟨42194223, 42219152⟩ ⟨733426483, 733505127⟩)) (.splitTheta 733583769
    (.splitTheta 733557555 (.covered .secondNegative ⟨42194223, 42219152⟩ ⟨733505126,
    733583770⟩) .empty) .empty))))) .empty)) (.splitPhi 42293936 (.splitTheta 733583769
    (.splitPhi 42219151 (.splitTheta 733190553 (.splitTheta 732954624 .empty (.splitTheta
    733085696 (.covered .firstNegative ⟨42219151, 42244080⟩ ⟨732980838, 733111911⟩) (.covered
    .firstNegative ⟨42219151, 42244080⟩ ⟨733111910, 733216769⟩))) (.splitTheta 733374054
    (.splitTheta 733295411 (.covered .firstNegative ⟨42219151, 42244080⟩ ⟨733216768, 733321626⟩)
    (.covered .firstNegative ⟨42219151, 42244080⟩ ⟨733321625, 733400269⟩)) (.splitTheta
    733452697 (.covered .firstNegative ⟨42219151, 42244080⟩ ⟨733400268, 733478913⟩) (.splitTheta
    733531340 (.covered .secondNegative ⟨42219151, 42244080⟩ ⟨733478912, 733557556⟩) .empty))))
    (.splitTheta 732902195 .empty (.splitPhi 42244079 .empty (.splitTheta 733164339 (.covered
    .firstNegative ⟨42293936, 42343793⟩ ⟨732954624, 733216769⟩) (.splitTheta 733374054 (.covered
    .firstNegative ⟨42293936, 42343793⟩ ⟨733216768, 733426484⟩) (.covered .firstNegative
    ⟨42293936, 42343793⟩ ⟨733426483, 733636199⟩)))))) (.splitTheta 734160486 (.splitTheta
    733767270 (.splitPhi 42219151 .empty (.splitPhi 42244079 .empty (.splitPhi 42269007 .empty
    (.covered .firstNegative ⟨42293936, 42343793⟩ ⟨733636198, 733793485⟩)))) (.splitTheta
    733898342 (.splitPhi 42219151 .empty (.splitPhi 42244079 .empty (.splitPhi 42269007 .empty
    (.covered .firstNegative ⟨42293936, 42343793⟩ ⟨733793484, 733950772⟩)))) .empty)) .empty))
    (.splitPhi 42393649 (.splitTheta 734475059 .empty (.splitPhi 42343792 .empty (.splitTheta
    734789632 .empty (.splitTheta 735051776 (.covered .firstNegative ⟨42393649, 42443506⟩
    ⟨734842060, 735104205⟩) (.covered .firstNegative ⟨42393649, 42443506⟩ ⟨735104204,
    735261492⟩))))) (.splitPhi 42543218 (.splitTheta 733374054 (.splitPhi 42443505 (.splitTheta
    732744908 .empty (.splitTheta 732849766 .empty (.covered .firstNegative ⟨42443505, 42543219⟩
    ⟨732954624, 733478913⟩))) .empty) (.splitTheta 734212915 (.splitTheta 733793484 (.splitPhi
    42443505 (.covered .firstNegative ⟨42443505, 42543219⟩ ⟨733478912, 733898343⟩) .empty)
    (.splitPhi 42443505 (.covered .firstNegative ⟨42443505, 42543219⟩ ⟨733898342, 734317773⟩)
    .empty)) (.splitTheta 734527488 (.splitPhi 42443505 (.covered .firstNegative ⟨42443505,
    42543219⟩ ⟨734317772, 734632346⟩) .empty) (.splitTheta 734842060 (.splitPhi 42443505
    (.covered .firstNegative ⟨42443505, 42543219⟩ ⟨734632345, 734946919⟩) .empty) .empty))))
    (.splitPhi 42742644 (.splitTheta 732744908 .empty (.splitTheta 733793484 (.covered
    .firstNegative ⟨42742644, 42942071⟩ ⟨732954624, 734003201⟩) (.covered .firstNegative
    ⟨42742644, 42942071⟩ ⟨734003200, 734842061⟩))) (.splitTheta 732325478 .empty (.splitPhi
    42942070 .empty (.splitPhi 43340922 (.covered .firstNegative ⟨43340922, 43739775⟩
    ⟨732744908, 734842061⟩) .empty)))))))

/-- The kernel verifies the selected residual endpoint for every rectangle. -/
theorem coverChecked : cover.check = true := by
  gerver_kernel_decide

end GerverSofa.PartE.ReplayData.Bundle022

namespace GerverSofa.PartE.ReplayData.Bundle023

/-- Verified rectangles indexed by the lower endpoints of the subdivision cells. -/
def cover : RectangleCover :=
  .splitPhi 42443505 (.splitTheta 737568358 (.splitPhi 42244079 (.splitTheta 736100352
    (.splitPhi 42144366 (.splitTheta 735680921 (.splitTheta 735418777 .empty (.splitTheta
    735523635 .empty (.covered .secondNegative ⟨42144366, 42194224⟩ ⟨735576064, 735733351⟩)))
    (.splitTheta 735838208 (.covered .firstPositive ⟨42144366, 42194224⟩ ⟨735733350, 735890637⟩)
    (.splitTheta 735995494 (.covered .firstPositive ⟨42144366, 42194224⟩ ⟨735890636, 736047924⟩)
    .empty))) (.splitPhi 42194223 (.splitTheta 735576064 (.splitTheta 735366348 .empty
    (.splitTheta 735418777 .empty (.covered .secondNegative ⟨42194223, 42244080⟩ ⟨735471206,
    735628493⟩))) (.splitTheta 735890636 (.splitTheta 735733350 (.covered .secondNegative
    ⟨42194223, 42244080⟩ ⟨735628492, 735785780⟩) (.covered .secondNegative ⟨42194223, 42244080⟩
    ⟨735785779, 735943066⟩)) .empty)) (.splitTheta 735628492 (.splitTheta 735471206 (.splitTheta
    735313920 .empty (.covered .secondNegative ⟨42244079, 42293937⟩ ⟨735366348, 735523636⟩))
    (.covered .secondNegative ⟨42244079, 42293937⟩ ⟨735523635, 735680922⟩)) (.splitTheta
    735838208 (.splitTheta 735785779 (.covered .secondNegative ⟨42244079, 42293937⟩ ⟨735680921,
    735838209⟩) .empty) .empty)))) .empty) (.splitTheta 736047923 (.splitPhi 42343792 (.splitPhi
    42293936 (.splitTheta 735680921 (.splitTheta 735366348 (.covered .secondNegative ⟨42293936,
    42343793⟩ ⟨735261491, 735418778⟩) (.splitTheta 735523635 (.covered .secondNegative
    ⟨42293936, 42343793⟩ ⟨735418777, 735576065⟩) (.covered .secondNegative ⟨42293936, 42343793⟩
    ⟨735576064, 735733351⟩))) .empty) (.splitTheta 735628492 (.splitTheta 735366348 (.covered
    .secondNegative ⟨42343792, 42393650⟩ ⟨735261491, 735418778⟩) (.splitTheta 735523635
    (.covered .secondNegative ⟨42343792, 42393650⟩ ⟨735418777, 735576065⟩) .empty)) .empty))
    (.splitTheta 735628492 (.splitTheta 735418777 (.splitPhi 42393649 (.covered .firstNegative
    ⟨42393649, 42443506⟩ ⟨735261491, 735471207⟩) .empty) (.splitPhi 42393649 (.splitTheta
    735576064 (.covered .firstNegative ⟨42393649, 42443506⟩ ⟨735471206, 735628493⟩) .empty)
    .empty)) (.splitTheta 735838208 .empty (.splitPhi 42393649 (.splitTheta 735890636 .empty
    (.covered .secondNegative ⟨42393649, 42443506⟩ ⟨735943065, 736100353⟩)) .empty)))) .empty))
    (.splitTheta 740294656 (.splitPhi 42244079 (.splitPhi 42144366 (.splitTheta 738826649
    (.splitTheta 738197504 .empty (.splitTheta 738512076 (.covered .firstPositive ⟨42144366,
    42244080⟩ ⟨738302361, 738616935⟩) (.covered .firstPositive ⟨42144366, 42244080⟩ ⟨738616934,
    738931508⟩))) (.splitTheta 739560652 (.splitTheta 739141222 (.covered .firstPositive
    ⟨42144366, 42244080⟩ ⟨738931507, 739246081⟩) (.covered .firstPositive ⟨42144366, 42244080⟩
    ⟨739246080, 739665511⟩)) (.splitTheta 740084940 (.covered .firstPositive ⟨42144366,
    42244080⟩ ⟨739665510, 740189799⟩) .empty))) (.splitTheta 738931507 .empty (.splitTheta
    739455795 .empty (.splitTheta 739770368 (.covered .secondNegative ⟨42244079, 42343793⟩
    ⟨739560652, 739875226⟩) (.splitTheta 740084940 (.covered .secondNegative ⟨42244079,
    42343793⟩ ⟨739875225, 740189799⟩) .empty))))) (.splitPhi 42343792 (.splitTheta 738931507
    .empty (.splitTheta 739560652 (.splitTheta 739246080 .empty (.covered .secondNegative
    ⟨42343792, 42443506⟩ ⟨739350937, 739665511⟩)) (.splitTheta 739875225 (.covered
    .secondNegative ⟨42343792, 42443506⟩ ⟨739665510, 739980084⟩) (.splitTheta 740189798
    (.covered .secondNegative ⟨42343792, 42443506⟩ ⟨739980083, 740294657⟩) .empty))))
    (.splitTheta 738931507 .empty (.splitTheta 739560652 (.splitTheta 739246080 (.covered
    .secondNegative ⟨42443505, 42543219⟩ ⟨739036364, 739350938⟩) (.covered .secondNegative
    ⟨42443505, 42543219⟩ ⟨739350937, 739665511⟩)) (.splitTheta 739875225 (.covered
    .secondNegative ⟨42443505, 42543219⟩ ⟨739665510, 739980084⟩) .empty))))) (.splitTheta
    742391808 .empty (.splitPhi 42144366 (.splitTheta 745118105 (.splitTheta 743650099 .empty
    (.splitTheta 744488960 (.splitTheta 743859814 .empty (.covered .firstPositive ⟨42144366,
    42343793⟩ ⟨744069529, 744698676⟩)) (.covered .firstPositive ⟨42144366, 42343793⟩ ⟨744698675,
    745327821⟩))) (.splitTheta 746795827 (.splitTheta 745956966 (.covered .firstPositive
    ⟨42144366, 42343793⟩ ⟨745327820, 746166682⟩) (.covered .firstPositive ⟨42144366, 42343793⟩
    ⟨746166681, 747005543⟩)) (.splitTheta 747844403 (.covered .firstPositive ⟨42144366,
    42343793⟩ ⟨747005542, 748054119⟩) .empty))) .empty)))) (.splitPhi 42742644 (.splitTheta
    739875225 (.splitTheta 737463500 (.splitPhi 42543218 .empty (.splitPhi 42642931 (.splitTheta
    736519782 .empty (.splitTheta 737044070 (.covered .firstNegative ⟨42642931, 42742645⟩
    ⟨736624640, 737148929⟩) (.covered .firstNegative ⟨42642931, 42742645⟩ ⟨737148928,
    737568359⟩))) (.splitTheta 736100352 (.splitTheta 735471206 (.covered .firstNegative
    ⟨42742644, 42942071⟩ ⟨734842060, 735680922⟩) (.covered .firstNegative ⟨42742644, 42942071⟩
    ⟨735680921, 736310068⟩)) (.splitTheta 736729497 (.covered .firstNegative ⟨42742644,
    42942071⟩ ⟨736310067, 736939213⟩) .empty)))) (.splitTheta 738826649 (.splitTheta 738197504
    (.splitTheta 737882931 (.splitPhi 42543218 .empty (.splitPhi 42642931 (.covered
    .firstNegative ⟨42642931, 42742645⟩ ⟨737568358, 737987789⟩) .empty)) (.splitPhi 42543218
    .empty (.splitPhi 42642931 (.covered .firstNegative ⟨42642931, 42742645⟩ ⟨737987788,
    738302362⟩) .empty))) (.splitTheta 738512076 (.splitPhi 42543218 .empty (.splitPhi 42642931
    (.covered .firstNegative ⟨42642931, 42742645⟩ ⟨738302361, 738616935⟩) .empty)) (.splitPhi
    42543218 .empty (.splitPhi 42642931 (.covered .secondNegative ⟨42642931, 42742645⟩
    ⟨738616934, 738931508⟩) .empty)))) (.splitTheta 739455795 (.splitTheta 739141222 (.splitPhi
    42543218 (.covered .secondNegative ⟨42543218, 42642932⟩ ⟨738931507, 739246081⟩) (.splitPhi
    42642931 (.covered .secondNegative ⟨42642931, 42742645⟩ ⟨738931507, 739246081⟩) .empty))
    (.splitPhi 42543218 (.covered .secondNegative ⟨42543218, 42642932⟩ ⟨739246080, 739560653⟩)
    (.splitPhi 42642931 (.covered .secondNegative ⟨42642931, 42742645⟩ ⟨739246080, 739560653⟩)
    .empty))) (.splitPhi 42543218 (.splitTheta 739770368 (.covered .secondNegative ⟨42543218,
    42642932⟩ ⟨739560652, 739875226⟩) .empty) .empty)))) (.splitTheta 742391808 .empty
    (.splitPhi 42543218 .empty (.splitTheta 745118105 .empty (.splitTheta 746586112 .empty
    (.splitTheta 747215257 .empty (.splitTheta 747844403 (.covered .secondNegative ⟨42742644,
    42942071⟩ ⟨747424972, 748054119⟩) .empty))))))) (.splitTheta 742182092 (.splitPhi 43141496
    (.splitTheta 740084940 .empty (.splitPhi 42942070 (.splitPhi 42842357 (.splitTheta 740504371
    (.splitTheta 740399513 (.covered .firstNegative ⟨42842357, 42942071⟩ ⟨740189798, 740504372⟩)
    .empty) .empty) .empty) (.splitTheta 741343232 (.splitTheta 740294656 .empty (.covered
    .firstNegative ⟨43141496, 43340923⟩ ⟨740504371, 741552948⟩)) (.covered .firstNegative
    ⟨43141496, 43340923⟩ ⟨741552947, 742391809⟩)))) (.splitPhi 43739774 (.splitTheta 737778073
    (.splitTheta 736100352 (.splitPhi 43340922 (.covered .firstNegative ⟨43340922, 43739775⟩
    ⟨734842060, 736519783⟩) .empty) (.splitPhi 43340922 (.covered .firstNegative ⟨43340922,
    43739775⟩ ⟨736519782, 738197505⟩) .empty)) (.splitTheta 740294656 (.splitTheta 739036364
    (.splitPhi 43340922 (.covered .firstNegative ⟨43340922, 43739775⟩ ⟨738197504, 739455796⟩)
    .empty) (.splitPhi 43340922 (.covered .firstNegative ⟨43340922, 43739775⟩ ⟨739455795,
    740714087⟩) .empty)) .empty)) (.splitPhi 44537479 (.splitTheta 738197504 (.covered
    .firstNegative ⟨44537479, 45335184⟩ ⟨734842060, 739036365⟩) (.covered .firstNegative
    ⟨44537479, 45335184⟩ ⟨739036364, 742391809⟩)) (.splitPhi 45335183 .empty (.splitTheta
    731486617 .empty (.splitTheta 739875225 (.covered .firstNegative ⟨46930591, 48526001⟩
    ⟨733164339, 741552948⟩) .empty)))))) (.splitPhi 43141496 (.splitPhi 42942070 (.splitTheta
    745118105 .empty (.splitTheta 746586112 .empty (.splitTheta 747424972 (.splitTheta 746795827
    .empty (.covered .secondNegative ⟨42942070, 43141497⟩ ⟨747005542, 747634689⟩)) (.covered
    .secondNegative ⟨42942070, 43141497⟩ ⟨747634688, 748263834⟩)))) (.splitTheta 745118105
    (.splitTheta 743650099 (.splitTheta 743020953 (.covered .firstNegative ⟨43141496, 43340923⟩
    ⟨742391808, 743230669⟩) (.covered .firstNegative ⟨43141496, 43340923⟩ ⟨743230668,
    743859815⟩)) (.splitTheta 744279244 (.covered .firstNegative ⟨43141496, 43340923⟩
    ⟨743859814, 744488961⟩) .empty)) (.splitTheta 746376396 .empty (.splitTheta 747005542
    (.covered .secondNegative ⟨43141496, 43340923⟩ ⟨746586112, 747215258⟩) (.splitTheta
    747634688 (.covered .secondNegative ⟨43141496, 43340923⟩ ⟨747215257, 747844404⟩) .empty)))))
    (.splitPhi 43540348 .empty (.splitPhi 43739774 .empty (.splitPhi 44138627 .empty
    (.splitTheta 744069529 (.splitPhi 44537479 (.covered .firstNegative ⟨44537479, 45335184⟩
    ⟨742391808, 744908391⟩) .empty) (.splitTheta 746586112 (.covered .firstNegative ⟨44537479,
    45335184⟩ ⟨744908390, 747424973⟩) .empty))))))))

/-- The kernel verifies the selected residual endpoint for every rectangle. -/
theorem coverChecked : cover.check = true := by
  gerver_kernel_decide

end GerverSofa.PartE.ReplayData.Bundle023

namespace GerverSofa.PartE.ReplayData.Bundle024

/-- Verified rectangles indexed by the lower endpoints of the subdivision cells. -/
def cover : RectangleCover :=
  .splitPhi 42942070 (.splitPhi 40589328 (.splitTheta 689543577 (.splitTheta 681154969
    (.splitTheta 674444083 (.splitTheta 671088640 (.splitPhi 39195351 (.splitPhi 38539362
    (.covered .secondPositive ⟨38047370, 38703360⟩ ⟨671088640, 674444084⟩) (.covered
    .secondPositive ⟨38703359, 39359349⟩ ⟨671088640, 674444084⟩)) (.splitPhi 39851340 (.covered
    .secondPositive ⟨39359348, 40015338⟩ ⟨671088640, 674444084⟩) (.covered .secondPositive
    ⟨40015337, 40671328⟩ ⟨671088640, 674444084⟩))) (.splitPhi 39031354 (.splitPhi 38539362
    (.covered .secondPositive ⟨38047370, 38703360⟩ ⟨674444083, 677799527⟩) (.covered
    .secondPositive ⟨38703359, 39195352⟩ ⟨674444083, 677799527⟩)) (.splitPhi 39523346 (.covered
    .secondPositive ⟨39195351, 39687344⟩ ⟨674444083, 677799527⟩) (.splitPhi 40015337 (.covered
    .secondPositive ⟨39687343, 40179336⟩ ⟨674444083, 677799527⟩) (.covered .secondPositive
    ⟨40179335, 40671328⟩ ⟨674444083, 677799527⟩))))) (.splitTheta 677799526 (.splitPhi 39359348
    (.splitPhi 38375365 (.covered .secondPositive ⟨38047370, 38539363⟩ ⟨677799526, 681154970⟩)
    (.splitPhi 38867356 (.covered .secondPositive ⟨38539362, 39031355⟩ ⟨677799526, 681154970⟩)
    (.covered .secondPositive ⟨39031354, 39523347⟩ ⟨677799526, 681154970⟩))) .empty) .empty))
    (.splitPhi 39523346 .empty (.splitTheta 687865856 (.splitTheta 684510412 .empty (.splitPhi
    40343332 (.covered .secondPositive ⟨39687343, 40425332⟩ ⟨687865856, 689543578⟩) (.covered
    .firstNegative ⟨40425331, 40671328⟩ ⟨687865856, 689543578⟩))) (.splitPhi 40261333 (.covered
    .secondPositive ⟨39687343, 40343333⟩ ⟨689543577, 691221300⟩) (.covered .secondPositive
    ⟨40343332, 40671328⟩ ⟨689543577, 691221300⟩))))) (.splitTheta 692899020 (.splitTheta
    691221299 (.splitPhi 39605344 (.splitPhi 38949355 (.splitPhi 38211367 .empty (.covered
    .secondPositive ⟨38375365, 39031355⟩ ⟨691221299, 692899021⟩)) (.covered .secondPositive
    ⟨39031354, 39687344⟩ ⟨691221299, 692899021⟩)) (.splitPhi 40179335 (.covered .secondPositive
    ⟨39687343, 40261334⟩ ⟨691221299, 692899021⟩) (.covered .secondPositive ⟨40261333, 40671328⟩
    ⟨691221299, 692899021⟩))) (.splitPhi 39523346 (.splitPhi 38949355 (.covered .secondPositive
    ⟨38375365, 39031355⟩ ⟨692899020, 694576743⟩) (.covered .secondPositive ⟨39031354, 39605345⟩
    ⟨692899020, 694576743⟩)) (.splitPhi 40097336 (.covered .secondPositive ⟨39605344, 40179336⟩
    ⟨692899020, 694576743⟩) (.covered .secondPositive ⟨40179335, 40671328⟩ ⟨692899020,
    694576743⟩)))) (.splitTheta 694576742 (.splitPhi 39605344 (.splitPhi 39031354 (.splitPhi
    38375365 .empty (.covered .secondPositive ⟨38539362, 39113353⟩ ⟨694576742, 696254465⟩))
    (.covered .secondPositive ⟨39113352, 39687344⟩ ⟨694576742, 696254465⟩)) (.splitPhi 40097336
    (.covered .secondPositive ⟨39687343, 40179336⟩ ⟨694576742, 696254465⟩) (.covered
    .secondPositive ⟨40179335, 40671328⟩ ⟨694576742, 696254465⟩))) (.splitPhi 39441347
    (.splitPhi 38949355 (.covered .firstPositive ⟨38539362, 39031355⟩ ⟨696254464, 697932186⟩)
    (.covered .secondPositive ⟨39031354, 39523347⟩ ⟨696254464, 697932186⟩)) (.splitPhi 39933339
    (.covered .secondPositive ⟨39523346, 40015338⟩ ⟨696254464, 697932186⟩) (.splitPhi 40343332
    (.covered .secondPositive ⟨40015337, 40425332⟩ ⟨696254464, 697932186⟩) (.covered
    .secondPositive ⟨40425331, 40671328⟩ ⟨696254464, 697932186⟩))))))) (.splitTheta 756233011
    (.splitTheta 750990131 (.splitPhi 42543218 (.splitPhi 42343792 .empty (.splitTheta 749312409
    (.splitTheta 748683264 (.covered .secondNegative ⟨42543218, 42742645⟩ ⟨748263833,
    748892980⟩) (.covered .secondNegative ⟨42543218, 42742645⟩ ⟨748892979, 749522125⟩))
    (.splitTheta 750151270 (.splitTheta 749941555 (.covered .secondNegative ⟨42543218, 42742645⟩
    ⟨749522124, 750151271⟩) .empty) .empty))) (.splitPhi 42742644 (.splitTheta 749522124
    (.splitTheta 748683264 (.covered .secondNegative ⟨42742644, 42942071⟩ ⟨748263833,
    748892980⟩) (.splitTheta 749312409 (.covered .secondNegative ⟨42742644, 42942071⟩
    ⟨748892979, 749522125⟩) .empty)) .empty) (.splitTheta 749522124 (.splitTheta 748683264
    (.covered .secondNegative ⟨42942070, 43141497⟩ ⟨748263833, 748892980⟩) .empty) .empty)))
    (.splitTheta 752667852 .empty (.splitTheta 754135859 .empty (.splitTheta 754974720 .empty
    (.splitPhi 42144366 (.covered .firstPositive ⟨42144366, 42543219⟩ ⟨755394150, 756652442⟩)
    .empty))))) (.splitTheta 764202188 (.splitTheta 760846745 (.splitTheta 759169024
    (.splitTheta 757491302 (.splitPhi 42144366 (.covered .firstPositive ⟨42144366, 42543219⟩
    ⟨756652441, 757910733⟩) .empty) (.splitPhi 42144366 (.covered .firstPositive ⟨42144366,
    42543219⟩ ⟨757910732, 759588455⟩) .empty)) (.splitPhi 42144366 (.covered .firstPositive
    ⟨42144366, 42543219⟩ ⟨759588454, 761266177⟩) .empty)) (.splitTheta 762943897 (.splitPhi
    42144366 (.covered .firstPositive ⟨42144366, 42543219⟩ ⟨761266176, 763363329⟩) .empty)
    .empty)) (.splitTheta 770493644 (.splitPhi 42543218 .empty (.splitTheta 766718771
    (.splitTheta 765460480 .empty (.covered .secondNegative ⟨42942070, 43340923⟩ ⟨765879910,
    767138202⟩)) (.splitTheta 767977062 (.covered .secondNegative ⟨42942070, 43340923⟩
    ⟨767138201, 768396493⟩) (.splitTheta 769235353 (.covered .secondNegative ⟨42942070,
    43340923⟩ ⟨768396492, 769654785⟩) (.covered .secondNegative ⟨42942070, 43340923⟩ ⟨769654784,
    770913076⟩))))) .empty)))) (.splitPhi 43739774 (.splitTheta 757910732 (.splitTheta 750780416
    (.splitTheta 749312409 .empty (.splitPhi 43340922 .empty (.splitTheta 749941555 (.splitPhi
    43540348 (.covered .firstNegative ⟨43540348, 43739775⟩ ⟨749522124, 750151271⟩) .empty)
    .empty))) .empty) (.splitPhi 43340922 (.splitTheta 767557632 (.splitTheta 762524467 .empty
    (.splitTheta 765041049 .empty (.splitTheta 766299340 (.covered .secondNegative ⟨43340922,
    43739775⟩ ⟨765460480, 766718772⟩) (.covered .secondNegative ⟨43340922, 43739775⟩ ⟨766718771,
    767977063⟩)))) (.splitTheta 772590796 (.splitTheta 770074214 (.splitTheta 768815923
    (.covered .secondNegative ⟨43340922, 43739775⟩ ⟨767977062, 769235354⟩) (.covered
    .secondNegative ⟨43340922, 43739775⟩ ⟨769235353, 770493645⟩)) .empty) .empty)) (.splitTheta
    767138201 (.splitTheta 762524467 .empty (.splitTheta 764621619 (.splitTheta 763363328 .empty
    (.covered .secondNegative ⟨43739774, 44138628⟩ ⟨763782758, 765041050⟩)) (.splitTheta
    765879910 (.covered .secondNegative ⟨43739774, 44138628⟩ ⟨765041049, 766299341⟩) (.covered
    .secondNegative ⟨43739774, 44138628⟩ ⟨766299340, 767557633⟩)))) (.splitTheta 772171366
    (.splitTheta 769654784 (.splitTheta 768396492 (.covered .secondNegative ⟨43739774, 44138628⟩
    ⟨767557632, 768815924⟩) .empty) .empty) .empty)))) (.splitPhi 44537479 (.splitTheta
    762524467 (.splitTheta 755813580 (.splitTheta 751619276 (.splitTheta 749941555 (.splitPhi
    44138627 (.covered .firstNegative ⟨44138627, 44537480⟩ ⟨748263833, 750360986⟩) .empty)
    (.splitPhi 44138627 (.covered .firstNegative ⟨44138627, 44537480⟩ ⟨750360985, 752038708⟩)
    .empty)) (.splitTheta 753296998 (.splitPhi 44138627 (.covered .firstNegative ⟨44138627,
    44537480⟩ ⟨752038707, 753716429⟩) .empty) (.splitTheta 754555289 (.splitPhi 44138627
    (.covered .firstNegative ⟨44138627, 44537480⟩ ⟨753716428, 754974721⟩) .empty) (.splitPhi
    44138627 (.covered .firstNegative ⟨44138627, 44537480⟩ ⟨754974720, 756233012⟩) .empty))))
    .empty) (.splitPhi 44138627 (.splitTheta 769235353 (.splitTheta 766299340 (.splitTheta
    763782758 (.covered .secondNegative ⟨44138627, 44537480⟩ ⟨762943897, 764202189⟩)
    (.splitTheta 765041049 (.covered .secondNegative ⟨44138627, 44537480⟩ ⟨764202188,
    765460481⟩) (.covered .secondNegative ⟨44138627, 44537480⟩ ⟨765460480, 766718772⟩)))
    (.splitTheta 767557632 (.covered .secondNegative ⟨44138627, 44537480⟩ ⟨766718771,
    767977063⟩) .empty)) .empty) (.splitTheta 769235353 (.splitTheta 765879910 (.splitTheta
    764621619 (.splitTheta 763363328 .empty (.covered .secondNegative ⟨44537479, 44936332⟩
    ⟨763782758, 765041050⟩)) (.covered .secondNegative ⟨44537479, 44936332⟩ ⟨765041049,
    766299341⟩)) (.splitTheta 767557632 (.splitTheta 767138201 (.covered .secondNegative
    ⟨44537479, 44936332⟩ ⟨766299340, 767557633⟩) .empty) .empty)) .empty))) (.splitTheta
    767138201 (.splitTheta 761266176 (.splitPhi 45335183 .empty (.splitTheta 754974720
    (.splitTheta 749941555 (.covered .firstNegative ⟨46930591, 48526001⟩ ⟨744908390, 751619277⟩)
    (.covered .firstNegative ⟨46930591, 48526001⟩ ⟨751619276, 756652442⟩)) (.splitPhi 46132887
    .empty (.covered .firstNegative ⟨46930591, 48526001⟩ ⟨756652441, 761685607⟩)))) (.splitPhi
    44936331 (.splitTheta 763363328 .empty (.splitTheta 765460480 (.covered .firstNegative
    ⟨44936331, 45335184⟩ ⟨763782758, 765879911⟩) (.covered .firstNegative ⟨44936331, 45335184⟩
    ⟨765879910, 767557633⟩))) (.splitPhi 45335183 (.splitTheta 762524467 .empty (.splitTheta
    765041049 (.covered .firstNegative ⟨45335183, 46132888⟩ ⟨763363328, 765879911⟩) .empty))
    (.splitPhi 46132887 (.splitTheta 762524467 .empty (.covered .firstNegative ⟨46132887,
    46930592⟩ ⟨763363328, 767557633⟩)) (.splitTheta 765041049 (.covered .firstNegative
    ⟨46930591, 48526001⟩ ⟨761685606, 766718772⟩) .empty))))) (.splitPhi 45335183 .empty
    (.splitTheta 773429657 (.splitTheta 770074214 (.splitPhi 46132887 (.covered .firstNegative
    ⟨46132887, 46930592⟩ ⟨767557632, 770913076⟩) .empty) (.splitPhi 46132887 (.covered
    .firstNegative ⟨46132887, 46930592⟩ ⟨770913075, 774268519⟩) .empty)) (.splitTheta 775946240
    (.splitPhi 46132887 (.covered .firstNegative ⟨46132887, 46930592⟩ ⟨774268518, 776785101⟩)
    .empty) .empty))))))

/-- The kernel verifies the selected residual endpoint for every rectangle. -/
theorem coverChecked : cover.check = true := by
  gerver_kernel_decide

end GerverSofa.PartE.ReplayData.Bundle024

namespace GerverSofa.PartE.ReplayData.Bundle025

/-- Verified rectangles indexed by the lower endpoints of the subdivision cells. -/
def cover : RectangleCover :=
  .splitTheta 712192819 (.splitTheta 704643072 (.splitTheta 697932185 (.splitTheta 691221299
    (.splitTheta 681154969 (.splitTheta 674444083 (.splitTheta 671088640 (.splitPhi 41491313
    (.covered .firstNegative ⟨40671327, 41655311⟩ ⟨671088640, 674444084⟩) .empty) (.splitPhi
    41163318 (.covered .firstNegative ⟨40671327, 41327317⟩ ⟨674444083, 677799527⟩) .empty))
    (.splitTheta 677799526 (.splitPhi 40999321 (.covered .firstNegative ⟨40671327, 41163319⟩
    ⟨677799526, 681154970⟩) (.covered .firstNegative ⟨41163318, 41983306⟩ ⟨677799526,
    681154970⟩)) (.splitPhi 40999321 .empty (.covered .firstNegative ⟨41163318, 41983306⟩
    ⟨681154969, 684510413⟩)))) (.splitTheta 687865856 (.splitPhi 41081320 (.splitTheta 684510412
    .empty (.covered .firstNegative ⟨40671327, 41163319⟩ ⟨687865856, 689543578⟩)) (.splitTheta
    684510412 (.splitPhi 41163318 .empty (.covered .firstNegative ⟨41327316, 41983306⟩
    ⟨684510412, 687865857⟩)) (.splitPhi 41327316 .empty (.covered .firstNegative ⟨41491313,
    41983306⟩ ⟨687865856, 691221300⟩)))) (.splitTheta 689543577 (.covered .secondPositive
    ⟨40671327, 41163319⟩ ⟨689543577, 691221300⟩) (.splitPhi 41163318 (.covered .secondPositive
    ⟨40671327, 41245318⟩ ⟨691221299, 692899021⟩) (.splitPhi 41327316 .empty (.covered
    .firstNegative ⟨41491313, 41983306⟩ ⟨691221299, 694576743⟩)))))) (.splitTheta 696254464
    (.splitTheta 694576742 (.splitTheta 692899020 (.splitPhi 41081320 (.covered .secondPositive
    ⟨40671327, 41163319⟩ ⟨692899020, 694576743⟩) .empty) (.splitPhi 40999321 (.covered
    .secondPositive ⟨40671327, 41081321⟩ ⟨694576742, 696254465⟩) (.splitPhi 41409314 (.covered
    .firstNegative ⟨41081320, 41491314⟩ ⟨694576742, 696254465⟩) .empty))) (.splitPhi 40999321
    (.covered .secondPositive ⟨40671327, 41081321⟩ ⟨696254464, 697932186⟩) (.covered
    .firstNegative ⟨41081320, 41491314⟩ ⟨696254464, 697932186⟩))) (.splitPhi 40507329 (.splitPhi
    39687343 (.covered .secondPositive ⟨39359348, 39769342⟩ ⟨697932185, 699609908⟩) (.splitPhi
    40097336 (.covered .secondPositive ⟨39769341, 40179336⟩ ⟨697932185, 699609908⟩) (.covered
    .secondPositive ⟨40179335, 40589329⟩ ⟨697932185, 699609908⟩))) (.splitPhi 41163318
    (.splitPhi 40835324 (.covered .secondPositive ⟨40589328, 40917323⟩ ⟨697932185, 699609908⟩)
    (.covered .secondPositive ⟨40917322, 41245318⟩ ⟨697932185, 699609908⟩)) (.splitPhi 41573312
    (.covered .firstNegative ⟨41245317, 41655311⟩ ⟨697932185, 699609908⟩) .empty)))))
    (.splitTheta 701287628 (.splitTheta 699609907 (.splitPhi 40343332 (.splitPhi 39687343
    (.covered .secondPositive ⟨39359348, 39769342⟩ ⟨699609907, 701287629⟩) (.splitPhi 40015337
    (.covered .secondPositive ⟨39769341, 40097337⟩ ⟨699609907, 701287629⟩) (.covered
    .secondPositive ⟨40097336, 40425332⟩ ⟨699609907, 701287629⟩))) (.splitPhi 40999321
    (.splitPhi 40671327 (.covered .secondPositive ⟨40425331, 40753326⟩ ⟨699609907, 701287629⟩)
    (.covered .secondPositive ⟨40753325, 41081321⟩ ⟨699609907, 701287629⟩)) (.splitPhi 41245317
    (.covered .secondPositive ⟨41081320, 41327317⟩ ⟨699609907, 701287629⟩) (.covered
    .firstNegative ⟨41327316, 41655311⟩ ⟨699609907, 701287629⟩)))) (.splitPhi 40507329
    (.splitPhi 39933339 (.splitPhi 39605344 (.covered .secondPositive ⟨39359348, 39687344⟩
    ⟨701287628, 702965351⟩) (.covered .secondPositive ⟨39687343, 40015338⟩ ⟨701287628,
    702965351⟩)) (.splitPhi 40261333 (.covered .secondPositive ⟨40015337, 40343333⟩ ⟨701287628,
    702965351⟩) (.covered .secondPositive ⟨40343332, 40589329⟩ ⟨701287628, 702965351⟩)))
    (.splitPhi 41245317 (.splitPhi 40753325 (.covered .secondPositive ⟨40589328, 40835325⟩
    ⟨701287628, 702965351⟩) (.splitPhi 40999321 (.covered .secondPositive ⟨40835324, 41081321⟩
    ⟨701287628, 702965351⟩) (.covered .secondPositive ⟨41081320, 41327317⟩ ⟨701287628,
    702965351⟩))) (.splitPhi 41573312 (.covered .firstNegative ⟨41327316, 41655311⟩ ⟨701287628,
    702965351⟩) .empty)))) (.splitPhi 40507329 (.splitTheta 702965350 (.splitPhi 39769341
    (.splitPhi 39523346 (.covered .firstPositive ⟨39359348, 39605345⟩ ⟨702965350, 704643073⟩)
    (.covered .secondPositive ⟨39605344, 39851341⟩ ⟨702965350, 704643073⟩)) (.splitPhi 40015337
    (.covered .secondPositive ⟨39851340, 40097337⟩ ⟨702965350, 704643073⟩) (.splitPhi 40261333
    (.covered .secondPositive ⟨40097336, 40343333⟩ ⟨702965350, 704643073⟩) (.covered
    .secondPositive ⟨40343332, 40589329⟩ ⟨702965350, 704643073⟩)))) (.splitPhi 39851340
    (.splitPhi 39605344 (.covered .firstPositive ⟨39359348, 39687344⟩ ⟨704643072, 706320794⟩)
    (.covered .secondPositive ⟨39687343, 39933340⟩ ⟨704643072, 706320794⟩)) .empty)) (.splitPhi
    41163318 (.splitPhi 40835324 (.splitTheta 702965350 (.splitPhi 40753325 (.covered
    .secondPositive ⟨40589328, 40835325⟩ ⟨702965350, 704643073⟩) .empty) .empty) .empty)
    (.splitPhi 41491313 (.splitTheta 702965350 (.splitPhi 41245317 .empty (.covered
    .firstNegative ⟨41327316, 41573313⟩ ⟨702965350, 704643073⟩)) .empty) (.splitTheta 702965350
    (.covered .firstNegative ⟨41573312, 41819309⟩ ⟨702965350, 704643073⟩) (.covered
    .firstNegative ⟨41573312, 41983306⟩ ⟨704643072, 706320794⟩))))))) (.splitTheta 709676236
    (.splitPhi 40917322 (.splitPhi 40179335 (.splitPhi 39769341 (.splitTheta 706320793
    (.splitPhi 39605344 (.covered .firstPositive ⟨39359348, 39687344⟩ ⟨706320793, 707998516⟩)
    .empty) (.splitTheta 707998515 (.splitPhi 39687343 (.covered .firstPositive ⟨39359348,
    39769342⟩ ⟨707998515, 709676237⟩) .empty) (.covered .firstPositive ⟨39359348, 39851341⟩
    ⟨709676236, 711353959⟩))) .empty) (.splitTheta 707998515 .empty (.splitPhi 40589328
    (.covered .secondPositive ⟨40261333, 40630328⟩ ⟨709676236, 710515098⟩) (.covered
    .secondPositive ⟨40630327, 40958323⟩ ⟨709676236, 710515098⟩)))) (.splitTheta 707998515
    (.splitPhi 41409314 (.splitTheta 706320793 .empty (.splitPhi 40999321 .empty (.covered
    .secondPositive ⟨41081320, 41450315⟩ ⟨707998515, 708837377⟩))) (.splitTheta 706320793
    (.splitPhi 41573312 .empty (.covered .firstNegative ⟨41655310, 41983306⟩ ⟨706320793,
    707998516⟩)) (.splitPhi 41573312 .empty (.splitPhi 41655310 .empty (.covered .firstNegative
    ⟨41737309, 41983306⟩ ⟨707998515, 709676237⟩))))) (.splitTheta 708837376 (.splitPhi 41368315
    (.covered .secondPositive ⟨41081320, 41409315⟩ ⟨708837376, 709676237⟩) .empty) (.splitPhi
    41245317 (.covered .secondPositive ⟨40958322, 41286317⟩ ⟨709676236, 710515098⟩) (.splitPhi
    41532312 (.covered .secondPositive ⟨41286316, 41573313⟩ ⟨709676236, 710515098⟩) .empty)))))
    (.splitTheta 711353958 (.splitTheta 710515097 (.splitPhi 40876323 (.splitPhi 40548329
    (.covered .secondPositive ⟨40261333, 40589329⟩ ⟨710515097, 711353959⟩) (.covered
    .secondPositive ⟨40589328, 40917323⟩ ⟨710515097, 711353959⟩)) (.splitPhi 41163318 (.covered
    .secondPositive ⟨40917322, 41204319⟩ ⟨710515097, 711353959⟩) (.splitPhi 41450314 (.covered
    .secondPositive ⟨41204318, 41491314⟩ ⟨710515097, 711353959⟩) .empty))) (.splitPhi 40794324
    (.splitPhi 40179335 (.splitPhi 39851340 (.splitPhi 39359348 .empty (.covered .firstPositive
    ⟨39523346, 39933340⟩ ⟨711353958, 713031681⟩)) .empty) (.splitPhi 40507329 (.covered
    .secondPositive ⟨40261333, 40548330⟩ ⟨711353958, 712192820⟩) (.covered .secondPositive
    ⟨40548329, 40835325⟩ ⟨711353958, 712192820⟩))) (.splitPhi 41081320 (.covered .secondPositive
    ⟨40835324, 41122320⟩ ⟨711353958, 712192820⟩) (.splitPhi 41327316 (.covered .secondPositive
    ⟨41122319, 41368316⟩ ⟨711353958, 712192820⟩) (.splitPhi 41573312 (.covered .secondPositive
    ⟨41368315, 41614312⟩ ⟨711353958, 712192820⟩) .empty))))) (.splitPhi 40999321 (.splitPhi
    40507329 (.covered .secondPositive ⟨40261333, 40548330⟩ ⟨712192819, 713031681⟩) (.splitPhi
    40753325 (.covered .secondPositive ⟨40548329, 40794325⟩ ⟨712192819, 713031681⟩) (.covered
    .secondPositive ⟨40794324, 41040321⟩ ⟨712192819, 713031681⟩))) (.splitPhi 41245317 (.covered
    .secondPositive ⟨41040320, 41286317⟩ ⟨712192819, 713031681⟩) (.splitPhi 41450314 (.covered
    .secondPositive ⟨41286316, 41491314⟩ ⟨712192819, 713031681⟩) (.covered .firstNegative
    ⟨41491313, 41655311⟩ ⟨712192819, 713031681⟩))))))) (.splitTheta 718064844 (.splitTheta
    714709401 (.splitTheta 713031680 (.splitPhi 40794324 (.splitPhi 40261333 (.splitPhi 39933339
    (.covered .firstPositive ⟨39523346, 40015338⟩ ⟨713031680, 714709402⟩) (.splitPhi 40179335
    (.covered .firstPositive ⟨40015337, 40261334⟩ ⟨713031680, 714709402⟩) .empty)) (.splitPhi
    40548329 (.covered .secondPositive ⟨40343332, 40589329⟩ ⟨713031680, 713870541⟩) (.covered
    .secondPositive ⟨40589328, 40835325⟩ ⟨713031680, 713870541⟩))) (.splitPhi 41245317
    (.splitPhi 41040320 (.covered .secondPositive ⟨40835324, 41081321⟩ ⟨713031680, 713870541⟩)
    (.covered .secondPositive ⟨41081320, 41286317⟩ ⟨713031680, 713870541⟩)) (.splitPhi 41450314
    (.covered .secondPositive ⟨41286316, 41491314⟩ ⟨713031680, 713870541⟩) (.covered
    .secondPositive ⟨41491313, 41655311⟩ ⟨713031680, 713870541⟩)))) (.splitPhi 40958322
    (.splitTheta 713870540 (.splitPhi 40548329 (.covered .firstPositive ⟨40343332, 40589329⟩
    ⟨713870540, 714709402⟩) (.splitPhi 40753325 (.covered .secondPositive ⟨40589328, 40794325⟩
    ⟨713870540, 714709402⟩) (.covered .secondPositive ⟨40794324, 40999322⟩ ⟨713870540,
    714709402⟩))) (.splitPhi 40343332 (.splitPhi 39687343 .empty (.splitPhi 40097336 (.covered
    .firstPositive ⟨39851340, 40179336⟩ ⟨714709401, 716387124⟩) .empty)) (.splitPhi 40589328
    (.covered .firstPositive ⟨40425331, 40630328⟩ ⟨714709401, 715548263⟩) (.splitPhi 40794324
    (.covered .secondPositive ⟨40630327, 40835325⟩ ⟨714709401, 715548263⟩) (.covered
    .secondPositive ⟨40835324, 40999322⟩ ⟨714709401, 715548263⟩))))) (.splitTheta 713870540
    (.splitPhi 41327316 (.splitPhi 41163318 (.covered .secondPositive ⟨40999321, 41204319⟩
    ⟨713870540, 714709402⟩) (.covered .secondPositive ⟨41204318, 41368316⟩ ⟨713870540,
    714709402⟩)) (.splitPhi 41491313 (.covered .secondPositive ⟨41368315, 41532313⟩ ⟨713870540,
    714709402⟩) (.covered .firstNegative ⟨41532312, 41655311⟩ ⟨713870540, 714709402⟩)))
    (.splitPhi 41286316 (.splitPhi 41122319 (.covered .secondPositive ⟨40999321, 41163319⟩
    ⟨714709401, 715548263⟩) (.covered .secondPositive ⟨41163318, 41327317⟩ ⟨714709401,
    715548263⟩)) (.splitPhi 41450314 (.covered .secondPositive ⟨41327316, 41491314⟩ ⟨714709401,
    715548263⟩) (.covered .secondPositive ⟨41491313, 41655311⟩ ⟨714709401, 715548263⟩))))))
    (.splitTheta 716387123 (.splitPhi 40958322 (.splitTheta 715548262 (.splitPhi 40630327
    (.covered .firstPositive ⟨40425331, 40671328⟩ ⟨715548262, 716387124⟩) (.splitPhi 40794324
    (.covered .secondPositive ⟨40671327, 40835325⟩ ⟨715548262, 716387124⟩) (.covered
    .secondPositive ⟨40835324, 40999322⟩ ⟨715548262, 716387124⟩))) (.splitPhi 40507329
    (.splitPhi 40179335 (.covered .firstPositive ⟨39851340, 40261334⟩ ⟨716387123, 718064845⟩)
    .empty) (.splitPhi 40712326 (.covered .firstPositive ⟨40589328, 40753326⟩ ⟨716387123,
    717225985⟩) (.splitPhi 40835324 (.covered .secondPositive ⟨40753325, 40876324⟩ ⟨716387123,
    717225985⟩) (.covered .secondPositive ⟨40876323, 40999322⟩ ⟨716387123, 717225985⟩)))))
    (.splitTheta 715548262 (.splitPhi 41245317 (.splitPhi 41122319 (.covered .secondPositive
    ⟨40999321, 41163319⟩ ⟨715548262, 716387124⟩) (.covered .secondPositive ⟨41163318, 41286317⟩
    ⟨715548262, 716387124⟩)) (.splitPhi 41368315 (.covered .secondPositive ⟨41286316, 41409315⟩
    ⟨715548262, 716387124⟩) (.splitPhi 41491313 (.covered .secondPositive ⟨41409314, 41532313⟩
    ⟨715548262, 716387124⟩) (.covered .secondPositive ⟨41532312, 41655311⟩ ⟨715548262,
    716387124⟩)))) (.splitPhi 41327316 (.splitPhi 41081320 (.covered .secondPositive ⟨40999321,
    41122320⟩ ⟨716387123, 717225985⟩) (.splitPhi 41204318 (.covered .secondPositive ⟨41122319,
    41245318⟩ ⟨716387123, 717225985⟩) (.covered .secondPositive ⟨41245317, 41368316⟩ ⟨716387123,
    717225985⟩))) (.splitPhi 41450314 (.covered .secondPositive ⟨41368315, 41491314⟩ ⟨716387123,
    717225985⟩) .empty)))) (.splitPhi 40876323 (.splitPhi 40507329 (.splitPhi 39851340 .empty
    (.splitPhi 40261333 (.covered .firstPositive ⟨40015337, 40343333⟩ ⟨718064844, 719742567⟩)
    .empty)) (.splitTheta 717225984 (.splitPhi 40753325 (.covered .firstPositive ⟨40589328,
    40794325⟩ ⟨717225984, 718064845⟩) (.covered .secondPositive ⟨40794324, 40917323⟩ ⟨717225984,
    718064845⟩)) (.splitPhi 40794324 (.splitPhi 40589328 .empty (.covered .firstPositive
    ⟨40671327, 40835325⟩ ⟨718064844, 718903706⟩)) .empty))) (.splitPhi 41204318 (.splitTheta
    717225984 (.splitPhi 40999321 (.covered .secondPositive ⟨40917322, 41040321⟩ ⟨717225984,
    718064845⟩) (.splitPhi 41122319 (.covered .secondPositive ⟨41040320, 41163319⟩ ⟨717225984,
    718064845⟩) .empty)) .empty) .empty)))) (.splitTheta 721000857 (.splitTheta 719742566
    (.splitPhi 40999321 (.splitTheta 718903705 (.splitPhi 40835324 (.covered .firstPositive
    ⟨40671327, 40876324⟩ ⟨718903705, 719742567⟩) .empty) (.splitPhi 40589328 (.splitPhi 40343332
    (.covered .firstPositive ⟨40015337, 40425332⟩ ⟨719742566, 721420289⟩) .empty) (.splitPhi
    40917322 (.splitPhi 40671327 .empty (.covered .firstPositive ⟨40753325, 40958323⟩
    ⟨719742566, 720581428⟩)) .empty))) (.splitPhi 41245317 .empty (.splitPhi 41368315 .empty
    (.splitTheta 718903705 .empty (.covered .secondPositive ⟨41409314, 41491314⟩ ⟨719742566,
    720161997⟩))))) (.splitPhi 41265817 (.splitPhi 41081320 (.splitPhi 40917322 (.covered
    .firstPositive ⟨40753325, 40958323⟩ ⟨720581427, 721420289⟩) .empty) (.splitTheta 720581427
    (.covered .secondPositive ⟨41122319, 41286317⟩ ⟨720581427, 721000858⟩) (.covered
    .secondPositive ⟨41122319, 41286317⟩ ⟨721000857, 721420289⟩))) (.splitTheta 720581427
    (.splitTheta 720161996 (.covered .secondPositive ⟨41409314, 41491314⟩ ⟨720161996,
    720581428⟩) (.splitPhi 41429814 (.covered .secondPositive ⟨41286316, 41450315⟩ ⟨720581427,
    721000858⟩) .empty)) (.splitPhi 41409314 (.covered .secondPositive ⟨41286316, 41429815⟩
    ⟨721000857, 721420289⟩) (.covered .secondPositive ⟨41429814, 41491314⟩ ⟨721000857,
    721420289⟩))))) (.splitTheta 722259148 (.splitTheta 721420288 (.splitPhi 40999321 (.splitPhi
    40507329 (.splitPhi 40015337 (.splitPhi 39687343 (.covered .firstPositive ⟨39359348,
    39851341⟩ ⟨721420288, 724775732⟩) .empty) (.covered .firstPositive ⟨40179335, 40589329⟩
    ⟨721420288, 723098010⟩)) (.splitPhi 40753325 .empty (.covered .firstPositive ⟨40835324,
    41040321⟩ ⟨721420288, 722259149⟩))) (.splitPhi 41286316 (.splitPhi 41122319 .empty (.covered
    .secondPositive ⟨41163318, 41306817⟩ ⟨721420288, 721839719⟩)) (.covered .secondPositive
    ⟨41306816, 41409315⟩ ⟨721420288, 721839719⟩))) (.splitTheta 721839718 (.splitPhi 41286316
    (.covered .secondPositive ⟨41163318, 41306817⟩ ⟨721839718, 722259149⟩) (.covered
    .secondPositive ⟨41306816, 41409315⟩ ⟨721839718, 722259149⟩)) (.splitPhi 41163318 (.splitPhi
    40999321 (.covered .firstPositive ⟨40835324, 41040321⟩ ⟨722259148, 723098010⟩) (.splitPhi
    41122319 (.covered .firstPositive ⟨41040320, 41163319⟩ ⟨722259148, 723098010⟩) .empty))
    (.splitPhi 41306816 (.covered .secondPositive ⟨41204318, 41327317⟩ ⟨722259148, 722678580⟩)
    (.covered .secondPositive ⟨41327316, 41409315⟩ ⟨722259148, 722678580⟩))))) (.splitTheta
    723098009 (.splitPhi 41163318 (.splitPhi 40753325 (.splitPhi 40507329 (.covered
    .firstPositive ⟨40179335, 40589329⟩ ⟨723098009, 724775732⟩) (.covered .firstPositive
    ⟨40589328, 40835325⟩ ⟨723098009, 724775732⟩)) (.splitPhi 41081320 (.splitPhi 40835324 .empty
    (.covered .firstPositive ⟨40917322, 41122320⟩ ⟨723098009, 723936871⟩)) .empty)) (.splitTheta
    722678579 (.splitPhi 41306816 (.covered .firstPositive ⟨41204318, 41327317⟩ ⟨722678579,
    723098010⟩) (.covered .secondPositive ⟨41327316, 41409315⟩ ⟨722678579, 723098010⟩))
    (.splitPhi 41327316 (.splitPhi 41204318 .empty (.covered .firstPositive ⟨41245317, 41347816⟩
    ⟨723098009, 723517441⟩)) (.covered .firstPositive ⟨41347815, 41409315⟩ ⟨723098009,
    723517441⟩)))) (.splitPhi 41204318 (.splitPhi 41122319 (.covered .firstPositive ⟨40917322,
    41163319⟩ ⟨723936870, 724775732⟩) .empty) (.splitTheta 723517440 (.splitPhi 41347815
    (.covered .firstPositive ⟨41245317, 41368316⟩ ⟨723517440, 723936871⟩) .empty) (.splitTheta
    723936870 (.splitPhi 41286316 .empty (.covered .firstPositive ⟨41327316, 41409315⟩
    ⟨723936870, 724356301⟩)) (.covered .firstPositive ⟨41327316, 41409315⟩ ⟨724356300,
    724775732⟩))))))))

/-- The kernel verifies the selected residual endpoint for every rectangle. -/
theorem coverChecked : cover.check = true := by
  gerver_kernel_decide

end GerverSofa.PartE.ReplayData.Bundle025

namespace GerverSofa.PartE.ReplayData.Bundle026

/-- Verified rectangles indexed by the lower endpoints of the subdivision cells. -/
def cover : RectangleCover :=
  .splitTheta 725614592 (.splitTheta 722259148 (.splitTheta 720161996 (.splitTheta 717225984
    (.splitTheta 714709401 (.splitTheta 713031680 (.splitTheta 712192819 .empty (.splitPhi
    41778308 (.covered .firstNegative ⟨41655310, 41819309⟩ ⟨713031680, 713870541⟩) .empty))
    (.splitTheta 713870540 (.covered .firstNegative ⟨41655310, 41819309⟩ ⟨713870540, 714709402⟩)
    (.splitPhi 41819308 (.covered .firstNegative ⟨41655310, 41860308⟩ ⟨714709401, 715548263⟩)
    .empty))) (.splitTheta 716387123 (.splitTheta 715548262 (.splitPhi 41778308 (.covered
    .firstNegative ⟨41655310, 41819309⟩ ⟨715548262, 716387124⟩) .empty) (.splitPhi 41737309
    (.covered .firstNegative ⟨41655310, 41778309⟩ ⟨716387123, 717225985⟩) (.covered
    .firstNegative ⟨41778308, 41983306⟩ ⟨716387123, 717225985⟩))) (.splitPhi 41696310 .empty
    (.splitPhi 41860307 (.covered .firstNegative ⟨41737309, 41901307⟩ ⟨717225984, 718064845⟩)
    .empty)))) (.splitPhi 41634811 (.splitTheta 718903705 .empty (.splitTheta 719742566
    (.covered .secondPositive ⟨41491313, 41655311⟩ ⟨719742566, 720161997⟩) (.covered
    .secondPositive ⟨41491313, 41655311⟩ ⟨720161996, 720581428⟩))) (.splitTheta 718903705
    (.splitPhi 41778308 .empty (.splitTheta 718064844 (.covered .firstNegative ⟨41819308,
    41983306⟩ ⟨718064844, 718903706⟩) (.splitPhi 41819308 .empty (.covered .firstNegative
    ⟨41860307, 41983306⟩ ⟨718903705, 719742567⟩)))) (.splitTheta 719742566 (.splitPhi 41757809
    (.covered .secondPositive ⟨41655310, 41778309⟩ ⟨719742566, 720161997⟩) .empty) (.covered
    .secondPositive ⟨41655310, 41778309⟩ ⟨720161996, 720581428⟩))))) (.splitTheta 721420288
    (.splitTheta 721000857 (.splitTheta 720581427 (.splitPhi 41614311 (.covered .secondPositive
    ⟨41491313, 41634812⟩ ⟨720581427, 721000858⟩) (.splitPhi 41757809 (.covered .secondPositive
    ⟨41634811, 41778309⟩ ⟨720581427, 721000858⟩) (.splitPhi 41839807 (.covered .firstNegative
    ⟨41778308, 41860308⟩ ⟨720581427, 721000858⟩) .empty))) (.splitPhi 41614311 (.covered
    .secondPositive ⟨41491313, 41634812⟩ ⟨721000857, 721420289⟩) (.splitPhi 41737309 (.covered
    .secondPositive ⟨41634811, 41757810⟩ ⟨721000857, 721420289⟩) (.covered .firstNegative
    ⟨41757809, 41860308⟩ ⟨721000857, 721420289⟩)))) (.splitPhi 41634811 (.splitPhi 41511813
    (.covered .secondPositive ⟨41409314, 41532313⟩ ⟨721420288, 721839719⟩) (.covered
    .secondPositive ⟨41532312, 41655311⟩ ⟨721420288, 721839719⟩)) (.splitPhi 41757809 (.covered
    .secondPositive ⟨41655310, 41778309⟩ ⟨721420288, 721839719⟩) (.splitPhi 41880807 (.covered
    .firstNegative ⟨41778308, 41901307⟩ ⟨721420288, 721839719⟩) .empty)))) (.splitTheta
    721839718 (.splitPhi 41634811 (.splitPhi 41511813 (.covered .secondPositive ⟨41409314,
    41532313⟩ ⟨721839718, 722259149⟩) (.covered .secondPositive ⟨41532312, 41655311⟩ ⟨721839718,
    722259149⟩)) (.splitPhi 41737309 (.covered .secondPositive ⟨41655310, 41757810⟩ ⟨721839718,
    722259149⟩) (.splitPhi 41839807 (.covered .secondPositive ⟨41757809, 41860308⟩ ⟨721839718,
    722259149⟩) .empty))) (.splitPhi 41696310 (.splitPhi 41491313 (.covered .secondPositive
    ⟨41409314, 41511814⟩ ⟨722259148, 722678580⟩) (.splitPhi 41593811 (.covered .secondPositive
    ⟨41511813, 41614312⟩ ⟨722259148, 722678580⟩) (.covered .secondPositive ⟨41614311, 41716810⟩
    ⟨722259148, 722678580⟩))) (.splitPhi 41798808 (.covered .secondPositive ⟨41716809, 41819309⟩
    ⟨722259148, 722678580⟩) (.splitPhi 41921806 (.covered .firstNegative ⟨41819308, 41942306⟩
    ⟨722259148, 722678580⟩) .empty)))))) (.splitTheta 723936870 (.splitTheta 723098009
    (.splitTheta 722678579 (.splitPhi 41675810 (.splitPhi 41491313 (.covered .secondPositive
    ⟨41409314, 41511814⟩ ⟨722678579, 723098010⟩) (.splitPhi 41593811 (.covered .secondPositive
    ⟨41511813, 41614312⟩ ⟨722678579, 723098010⟩) (.covered .secondPositive ⟨41614311, 41696311⟩
    ⟨722678579, 723098010⟩))) (.splitPhi 41757809 (.covered .secondPositive ⟨41696310, 41778309⟩
    ⟨722678579, 723098010⟩) (.splitPhi 41839807 (.covered .secondPositive ⟨41778308, 41860308⟩
    ⟨722678579, 723098010⟩) (.covered .firstNegative ⟨41860307, 41942306⟩ ⟨722678579,
    723098010⟩)))) (.splitPhi 41634811 (.splitPhi 41470813 (.covered .secondPositive ⟨41409314,
    41491314⟩ ⟨723098009, 723517441⟩) (.splitPhi 41552812 (.covered .secondPositive ⟨41491313,
    41573313⟩ ⟨723098009, 723517441⟩) (.covered .secondPositive ⟨41573312, 41655311⟩ ⟨723098009,
    723517441⟩))) (.splitPhi 41778308 (.splitPhi 41716809 (.covered .secondPositive ⟨41655310,
    41737310⟩ ⟨723098009, 723517441⟩) (.covered .secondPositive ⟨41737309, 41798809⟩ ⟨723098009,
    723517441⟩)) (.splitPhi 41839807 (.covered .secondPositive ⟨41798808, 41860308⟩ ⟨723098009,
    723517441⟩) (.splitPhi 41942305 (.covered .firstNegative ⟨41860307, 41962806⟩ ⟨723098009,
    723517441⟩) .empty))))) (.splitTheta 723517440 (.splitPhi 41675810 (.splitPhi 41552812
    (.splitPhi 41470813 (.covered .secondPositive ⟨41409314, 41491314⟩ ⟨723517440, 723936871⟩)
    (.covered .secondPositive ⟨41491313, 41573313⟩ ⟨723517440, 723936871⟩)) (.splitPhi 41614311
    (.covered .secondPositive ⟨41573312, 41634812⟩ ⟨723517440, 723936871⟩) (.covered
    .secondPositive ⟨41634811, 41696311⟩ ⟨723517440, 723936871⟩))) (.splitPhi 41798808
    (.splitPhi 41737309 (.covered .secondPositive ⟨41696310, 41757810⟩ ⟨723517440, 723936871⟩)
    (.covered .secondPositive ⟨41757809, 41819309⟩ ⟨723517440, 723936871⟩)) (.splitPhi 41860307
    (.covered .secondPositive ⟨41819308, 41880808⟩ ⟨723517440, 723936871⟩) (.covered
    .firstNegative ⟨41880807, 41983306⟩ ⟨723517440, 723936871⟩)))) (.splitPhi 41696310
    (.splitPhi 41511813 (.splitPhi 41450314 (.covered .secondPositive ⟨41409314, 41470814⟩
    ⟨723936870, 724356301⟩) (.covered .secondPositive ⟨41470813, 41532313⟩ ⟨723936870,
    724356301⟩)) (.splitPhi 41573312 (.covered .secondPositive ⟨41532312, 41593812⟩ ⟨723936870,
    724356301⟩) (.splitPhi 41634811 (.covered .secondPositive ⟨41593811, 41655311⟩ ⟨723936870,
    724356301⟩) (.covered .secondPositive ⟨41655310, 41716810⟩ ⟨723936870, 724356301⟩))))
    (.splitPhi 41819308 .empty (.splitPhi 41860307 .empty (.splitPhi 41942305 (.covered
    .firstNegative ⟨41880807, 41962806⟩ ⟨723936870, 724356301⟩) .empty)))))) (.splitPhi 41552812
    (.splitTheta 724775731 (.splitPhi 41327316 (.splitPhi 40917322 (.splitPhi 40835324 (.covered
    .firstPositive ⟨40671327, 40917323⟩ ⟨724775731, 726453453⟩) .empty) (.splitPhi 41163318
    (.covered .firstPositive ⟨40999321, 41204319⟩ ⟨724775731, 725614593⟩) .empty)) (.splitPhi
    41450314 (.splitTheta 724356300 (.covered .firstPositive ⟨41409314, 41470814⟩ ⟨724356300,
    724775732⟩) (.splitPhi 41429814 (.covered .firstPositive ⟨41368315, 41450315⟩ ⟨724775731,
    725195162⟩) .empty)) (.splitTheta 724356300 (.splitPhi 41511813 (.covered .secondPositive
    ⟨41470813, 41532313⟩ ⟨724356300, 724775732⟩) .empty) .empty))) (.splitTheta 725195161
    (.splitPhi 41450314 (.covered .firstPositive ⟨41368315, 41470814⟩ ⟨725195161, 725614593⟩)
    .empty) (.splitPhi 41327316 (.splitPhi 41204318 (.covered .firstPositive ⟨40999321,
    41245318⟩ ⟨725614592, 726453453⟩) .empty) (.splitPhi 41491313 (.splitPhi 41368315 .empty
    (.covered .firstPositive ⟨41409314, 41511814⟩ ⟨725614592, 726034023⟩)) .empty))))
    (.splitTheta 724775731 (.splitPhi 41716809 .empty (.splitPhi 41798808 .empty (.splitPhi
    41880807 .empty (.splitPhi 41942305 (.covered .firstNegative ⟨41901306, 41962806⟩
    ⟨724356300, 724775732⟩) .empty)))) (.splitPhi 41675810 .empty (.splitTheta 725195161 .empty
    (.splitPhi 41778308 (.covered .secondPositive ⟨41696310, 41788559⟩ ⟨725614592, 725824308⟩)
    (.covered .secondPositive ⟨41788558, 41819309⟩ ⟨725614592, 725824308⟩)))))))) (.splitTheta
    727502028 (.splitTheta 726453452 (.splitTheta 726034022 (.splitPhi 41665560 (.splitPhi
    41552812 (.splitPhi 41491313 (.covered .firstPositive ⟨41409314, 41511814⟩ ⟨726034022,
    726453453⟩) .empty) (.splitPhi 41573312 .empty (.covered .secondPositive ⟨41593811,
    41675811⟩ ⟨726034022, 726243738⟩))) (.splitTheta 725824307 (.splitPhi 41768058 (.covered
    .secondPositive ⟨41696310, 41778309⟩ ⟨725824307, 726034023⟩) (.covered .secondPositive
    ⟨41778308, 41819309⟩ ⟨725824307, 726034023⟩)) (.splitPhi 41747559 (.covered .secondPositive
    ⟨41675810, 41757810⟩ ⟨726034022, 726243738⟩) (.covered .secondPositive ⟨41757809, 41819309⟩
    ⟨726034022, 726243738⟩)))) (.splitTheta 726243737 (.splitPhi 41665560 (.covered
    .secondPositive ⟨41593811, 41675811⟩ ⟨726243737, 726453453⟩) (.splitPhi 41737309 (.covered
    .secondPositive ⟨41675810, 41747560⟩ ⟨726243737, 726453453⟩) (.covered .secondPositive
    ⟨41747559, 41819309⟩ ⟨726243737, 726453453⟩))) (.splitPhi 41573312 (.splitPhi 41245317
    (.splitPhi 40999321 (.splitPhi 40835324 (.covered .firstPositive ⟨40671327, 40917323⟩
    ⟨726453452, 728131175⟩) .empty) (.covered .firstPositive ⟨41081320, 41286317⟩ ⟨726453452,
    727292314⟩)) (.splitPhi 41409314 .empty (.splitPhi 41532312 (.covered .firstPositive
    ⟨41450314, 41552813⟩ ⟨726453452, 726872884⟩) .empty))) (.splitPhi 41675810 (.splitPhi
    41593811 .empty (.covered .secondPositive ⟨41614311, 41686061⟩ ⟨726453452, 726663169⟩))
    (.splitPhi 41747559 (.covered .secondPositive ⟨41686060, 41757810⟩ ⟨726453452, 726663169⟩)
    (.covered .secondPositive ⟨41757809, 41819309⟩ ⟨726453452, 726663169⟩)))))) (.splitTheta
    726872883 (.splitTheta 726663168 (.splitPhi 41727059 (.splitPhi 41665560 (.covered
    .firstPositive ⟨41614311, 41675811⟩ ⟨726663168, 726872884⟩) (.covered .secondPositive
    ⟨41675810, 41737310⟩ ⟨726663168, 726872884⟩)) (.splitPhi 41788558 (.covered .secondPositive
    ⟨41737309, 41798809⟩ ⟨726663168, 726872884⟩) .empty)) (.splitPhi 41686060 (.splitPhi
    41593811 (.splitPhi 41532312 (.covered .firstPositive ⟨41450314, 41552813⟩ ⟨726872883,
    727292314⟩) (.covered .firstPositive ⟨41552812, 41614312⟩ ⟨726872883, 727292314⟩))
    (.splitPhi 41614311 .empty (.covered .secondPositive ⟨41634811, 41696311⟩ ⟨726872883,
    727082599⟩))) (.splitPhi 41737309 (.covered .secondPositive ⟨41696310, 41747560⟩ ⟨726872883,
    727082599⟩) (.splitPhi 41788558 (.covered .secondPositive ⟨41747559, 41798809⟩ ⟨726872883,
    727082599⟩) .empty)))) (.splitTheta 727082598 (.splitPhi 41737309 (.splitPhi 41686060
    (.covered .firstPositive ⟨41634811, 41696311⟩ ⟨727082598, 727292314⟩) (.covered
    .secondPositive ⟨41696310, 41747560⟩ ⟨727082598, 727292314⟩)) (.splitPhi 41788558 (.covered
    .secondPositive ⟨41747559, 41798809⟩ ⟨727082598, 727292314⟩) .empty)) (.splitPhi 41655310
    (.splitPhi 41409314 (.splitPhi 41286316 (.covered .firstPositive ⟨41081320, 41327317⟩
    ⟨727292313, 728131175⟩) (.covered .firstPositive ⟨41327316, 41450315⟩ ⟨727292313,
    728131175⟩)) (.splitPhi 41573312 (.splitPhi 41450314 .empty (.covered .firstPositive
    ⟨41491313, 41593812⟩ ⟨727292313, 727711745⟩)) .empty)) (.splitTheta 727292313 (.splitPhi
    41716809 (.covered .secondPositive ⟨41675810, 41727060⟩ ⟨727292313, 727502029⟩) (.splitPhi
    41757809 (.covered .secondPositive ⟨41727059, 41768059⟩ ⟨727292313, 727502029⟩) (.splitPhi
    41798808 (.covered .secondPositive ⟨41768058, 41809059⟩ ⟨727292313, 727502029⟩) .empty)))
    (.splitPhi 41716809 (.covered .firstPositive ⟨41675810, 41727060⟩ ⟨727502028, 727711745⟩)
    (.splitPhi 41757809 (.covered .secondPositive ⟨41727059, 41768059⟩ ⟨727502028, 727711745⟩)
    (.splitPhi 41798808 (.covered .secondPositive ⟨41768058, 41809059⟩ ⟨727502028, 727711745⟩)
    .empty)))))))) (.splitTheta 729808896 (.splitTheta 728131174 (.splitPhi 41655310 (.splitPhi
    41450314 (.splitPhi 41081320 (.splitPhi 40917322 (.covered .firstPositive ⟨40671327,
    40999322⟩ ⟨728131174, 729808897⟩) .empty) (.splitPhi 41368315 (.splitPhi 41163318 .empty
    (.covered .firstPositive ⟨41245317, 41409315⟩ ⟨728131174, 728970036⟩)) .empty)) (.splitTheta
    727711744 (.splitPhi 41593811 (.covered .firstPositive ⟨41491313, 41614312⟩ ⟨727711744,
    728131175⟩) .empty) (.splitPhi 41614311 (.splitPhi 41491313 .empty (.covered .firstPositive
    ⟨41532312, 41634812⟩ ⟨728131174, 728550605⟩)) .empty))) (.splitTheta 727711744 (.splitPhi
    41727059 (.splitPhi 41675810 .empty (.covered .firstPositive ⟨41696310, 41737310⟩
    ⟨727711744, 727921460⟩)) (.splitPhi 41757809 (.covered .secondPositive ⟨41737309, 41768059⟩
    ⟨727711744, 727921460⟩) (.splitPhi 41788558 (.covered .secondPositive ⟨41768058, 41798809⟩
    ⟨727711744, 727921460⟩) .empty))) (.splitPhi 41737309 (.splitTheta 727921459 (.covered
    .firstPositive ⟨41696310, 41747560⟩ ⟨727921459, 728131175⟩) .empty) (.splitPhi 41768058
    (.covered .secondPositive ⟨41747559, 41778309⟩ ⟨727921459, 728131175⟩) .empty))))
    (.splitTheta 728970035 (.splitTheta 728550604 (.splitPhi 41634811 (.covered .firstPositive
    ⟨41532312, 41655311⟩ ⟨728550604, 728970036⟩) .empty) (.splitPhi 41532312 (.splitPhi 41409314
    (.covered .firstPositive ⟨41245317, 41450315⟩ ⟨728970035, 729808897⟩) .empty) (.splitPhi
    41655310 (.covered .firstPositive ⟨41573312, 41675811⟩ ⟨728970035, 729389466⟩) .empty)))
    (.splitPhi 41532312 (.splitPhi 41163318 (.splitPhi 40917322 (.covered .firstPositive
    ⟨40671327, 40999322⟩ ⟨729808896, 731486618⟩) .empty) (.splitPhi 41450314 (.splitPhi 41245317
    .empty (.covered .firstPositive ⟨41327316, 41491314⟩ ⟨729808896, 730647757⟩)) .empty))
    (.splitTheta 729389465 (.splitPhi 41675810 (.covered .firstPositive ⟨41573312, 41696311⟩
    ⟨729389465, 729808897⟩) .empty) (.splitPhi 41614311 .empty (.covered .firstPositive
    ⟨41655310, 41737310⟩ ⟨729808896, 730228327⟩)))))) (.splitPhi 41245317 (.splitTheta 734842060
    (.splitTheta 731486617 (.splitPhi 40999321 (.covered .firstPositive ⟨40671327, 41081321⟩
    ⟨731486617, 733164340⟩) .empty) (.splitTheta 733164339 (.splitPhi 41081320 (.covered
    .firstPositive ⟨40671327, 41163319⟩ ⟨733164339, 734842061⟩) .empty) (.splitPhi 40671327
    .empty (.splitPhi 41163318 (.covered .firstPositive ⟨40835324, 41245318⟩ ⟨734842060,
    736519783⟩) .empty)))) (.splitTheta 739875225 (.splitTheta 736519782 (.covered
    .firstPositive ⟨40835324, 41327317⟩ ⟨736519782, 738197505⟩) .empty) (.splitTheta 741552947
    .empty (.splitTheta 744908390 (.splitPhi 40999321 (.covered .firstPositive ⟨40671327,
    41163319⟩ ⟨744908390, 748263834⟩) .empty) (.splitPhi 40999321 (.covered .firstPositive
    ⟨40671327, 41163319⟩ ⟨748263833, 751619277⟩) .empty))))) (.splitTheta 731486617 (.splitPhi
    41573312 (.splitTheta 730647756 (.splitPhi 41491313 (.covered .firstPositive ⟨41327316,
    41532313⟩ ⟨730647756, 731486618⟩) .empty) (.splitPhi 41327316 .empty (.covered
    .firstPositive ⟨41409314, 41614312⟩ ⟨731486617, 732325479⟩))) (.splitTheta 730228326
    (.covered .firstPositive ⟨41655310, 41737310⟩ ⟨730228326, 730647757⟩) .empty)) (.splitTheta
    733164339 (.splitTheta 732325478 (.splitPhi 41573312 (.covered .firstPositive ⟨41409314,
    41614312⟩ ⟨732325478, 733164340⟩) .empty) (.splitPhi 41409314 .empty (.covered
    .firstPositive ⟨41491313, 41655311⟩ ⟨733164339, 734003201⟩))) (.splitTheta 734842060
    (.splitTheta 734003200 (.covered .firstPositive ⟨41491313, 41655311⟩ ⟨734003200, 734842061⟩)
    .empty) (.splitPhi 41491313 (.covered .firstPositive ⟨41327316, 41573313⟩ ⟨736519782,
    738197505⟩) .empty)))))))

/-- The kernel verifies the selected residual endpoint for every rectangle. -/
theorem coverChecked : cover.check = true := by
  gerver_kernel_decide

end GerverSofa.PartE.ReplayData.Bundle026

namespace GerverSofa.PartE.ReplayData.Bundle027

/-- Verified rectangles indexed by the lower endpoints of the subdivision cells. -/
def cover : RectangleCover :=
  .splitTheta 729074892 (.splitTheta 728131174 (.splitTheta 726663168 (.splitTheta 726034022
    (.splitTheta 725614592 (.splitTheta 725195161 .empty (.splitPhi 41891056 (.splitTheta
    725404876 .empty (.covered .secondPositive ⟨41819308, 41901307⟩ ⟨725614592, 725824308⟩))
    (.splitPhi 41932056 (.covered .firstNegative ⟨41901306, 41942306⟩ ⟨725614592, 725824308⟩)
    .empty))) (.splitPhi 41880807 (.splitTheta 725824307 (.covered .secondPositive ⟨41819308,
    41891057⟩ ⟨725824307, 726034023⟩) (.covered .secondPositive ⟨41819308, 41891057⟩ ⟨726034022,
    726243738⟩)) (.splitTheta 725824307 (.covered .firstNegative ⟨41891056, 41942306⟩
    ⟨725824307, 726034023⟩) (.splitPhi 41942305 (.covered .secondPositive ⟨41891056, 41952556⟩
    ⟨726034022, 726243738⟩) .empty)))) (.splitTheta 726453452 (.splitTheta 726243737 (.splitPhi
    41870557 (.covered .secondPositive ⟨41819308, 41880808⟩ ⟨726243737, 726453453⟩) (.splitPhi
    41932056 (.covered .secondPositive ⟨41880807, 41942306⟩ ⟨726243737, 726453453⟩) .empty))
    (.splitPhi 41870557 (.covered .secondPositive ⟨41819308, 41880808⟩ ⟨726453452, 726663169⟩)
    (.splitPhi 41932056 (.covered .secondPositive ⟨41880807, 41942306⟩ ⟨726453452, 726663169⟩)
    (.covered .firstNegative ⟨41942305, 41983306⟩ ⟨726453452, 726663169⟩)))) (.splitPhi 41911556
    (.splitPhi 41860307 (.covered .secondPositive ⟨41819308, 41870558⟩ ⟨726663168, 726872884⟩)
    (.covered .secondPositive ⟨41870557, 41921807⟩ ⟨726663168, 726872884⟩)) (.splitPhi 41962805
    (.covered .secondPositive ⟨41921806, 41973056⟩ ⟨726663168, 726872884⟩) .empty))))
    (.splitTheta 727502028 (.splitTheta 727082598 (.splitTheta 726872883 (.splitPhi 41911556
    (.splitPhi 41860307 (.covered .secondPositive ⟨41819308, 41870558⟩ ⟨726872883, 727082599⟩)
    (.covered .secondPositive ⟨41870557, 41921807⟩ ⟨726872883, 727082599⟩)) (.splitPhi 41952555
    (.covered .secondPositive ⟨41921806, 41962806⟩ ⟨726872883, 727082599⟩) .empty)) (.splitPhi
    41891056 (.splitPhi 41850057 (.covered .secondPositive ⟨41819308, 41860308⟩ ⟨727082598,
    727292314⟩) (.covered .secondPositive ⟨41860307, 41901307⟩ ⟨727082598, 727292314⟩))
    (.splitPhi 41932056 (.covered .secondPositive ⟨41901306, 41942306⟩ ⟨727082598, 727292314⟩)
    (.covered .firstNegative ⟨41942305, 41983306⟩ ⟨727082598, 727292314⟩)))) (.splitTheta
    727292313 (.splitPhi 41891056 (.splitPhi 41850057 (.covered .secondPositive ⟨41819308,
    41860308⟩ ⟨727292313, 727502029⟩) (.covered .secondPositive ⟨41860307, 41901307⟩ ⟨727292313,
    727502029⟩)) (.splitPhi 41921806 (.covered .secondPositive ⟨41901306, 41932057⟩ ⟨727292313,
    727502029⟩) (.splitPhi 41952555 (.covered .secondPositive ⟨41932056, 41962806⟩ ⟨727292313,
    727502029⟩) .empty))) (.splitPhi 41901306 (.splitPhi 41839807 (.covered .secondPositive
    ⟨41819308, 41850058⟩ ⟨727502028, 727711745⟩) (.splitPhi 41870557 (.covered .secondPositive
    ⟨41850057, 41880808⟩ ⟨727502028, 727711745⟩) (.covered .secondPositive ⟨41880807, 41911557⟩
    ⟨727502028, 727711745⟩))) (.splitPhi 41932056 (.covered .secondPositive ⟨41911556, 41942306⟩
    ⟨727502028, 727711745⟩) (.splitPhi 41962805 (.covered .secondPositive ⟨41942305, 41973056⟩
    ⟨727502028, 727711745⟩) .empty))))) (.splitPhi 41880807 (.splitTheta 727921459 (.splitTheta
    727711744 (.splitPhi 41839807 (.covered .secondPositive ⟨41819308, 41850058⟩ ⟨727711744,
    727921460⟩) (.splitPhi 41870557 (.covered .secondPositive ⟨41850057, 41880808⟩ ⟨727711744,
    727921460⟩) .empty)) .empty) (.splitPhi 41798808 (.splitPhi 41757809 (.covered
    .firstPositive ⟨41737309, 41768059⟩ ⟨728131174, 728340890⟩) .empty) .empty)) .empty)))
    (.splitTheta 728760320 (.splitTheta 728550604 (.splitPhi 41870557 (.splitPhi 41798808
    (.splitTheta 728340889 (.splitPhi 41768058 (.covered .firstPositive ⟨41737309, 41778309⟩
    ⟨728340889, 728550605⟩) .empty) (.splitPhi 41778308 (.covered .firstPositive ⟨41737309,
    41788559⟩ ⟨728550604, 728760321⟩) .empty)) .empty) (.splitTheta 728445747 .empty (.splitPhi
    41916681 (.covered .secondPositive ⟨41880807, 41921807⟩ ⟨728550604, 728655463⟩) (.splitPhi
    41957680 (.covered .secondPositive ⟨41921806, 41962806⟩ ⟨728550604, 728655463⟩) (.covered
    .firstNegative ⟨41962805, 41983306⟩ ⟨728550604, 728655463⟩))))) (.splitTheta 728655462
    (.splitPhi 41916681 (.covered .secondPositive ⟨41880807, 41921807⟩ ⟨728655462, 728760321⟩)
    (.splitPhi 41957680 (.covered .secondPositive ⟨41921806, 41962806⟩ ⟨728655462, 728760321⟩)
    (.covered .secondPositive ⟨41962805, 41983306⟩ ⟨728655462, 728760321⟩))) (.splitPhi 41865432
    (.splitPhi 41809058 (.splitPhi 41778308 (.covered .firstPositive ⟨41737309, 41788559⟩
    ⟨728760320, 728970036⟩) .empty) (.splitPhi 41819308 .empty (.covered .secondPositive
    ⟨41829557, 41870558⟩ ⟨728760320, 728865178⟩))) (.splitPhi 41906431 (.covered .secondPositive
    ⟨41870557, 41911557⟩ ⟨728760320, 728865178⟩) (.splitPhi 41942305 (.covered .secondPositive
    ⟨41911556, 41947431⟩ ⟨728760320, 728865178⟩) (.covered .secondPositive ⟨41947430, 41983306⟩
    ⟨728760320, 728865178⟩)))))) (.splitTheta 728865177 (.splitPhi 41901306 (.splitPhi 41865432
    (.covered .secondPositive ⟨41829557, 41870558⟩ ⟨728865177, 728970036⟩) (.covered
    .secondPositive ⟨41870557, 41906432⟩ ⟨728865177, 728970036⟩)) (.splitPhi 41937181 (.covered
    .secondPositive ⟨41906431, 41942306⟩ ⟨728865177, 728970036⟩) (.splitPhi 41967930 (.covered
    .secondPositive ⟨41942305, 41973056⟩ ⟨728865177, 728970036⟩) .empty))) (.splitTheta
    728970035 (.splitPhi 41870557 (.splitPhi 41819308 (.splitPhi 41798808 (.splitPhi 41737309
    .empty (.covered .firstPositive ⟨41757809, 41809059⟩ ⟨728970035, 729179751⟩)) .empty)
    (.splitPhi 41829557 .empty (.covered .secondPositive ⟨41839807, 41875683⟩ ⟨728970035,
    729074893⟩))) (.splitPhi 41916681 (.splitPhi 41906431 (.covered .secondPositive ⟨41875682,
    41911557⟩ ⟨728970035, 729074893⟩) .empty) (.splitPhi 41957680 (.covered .secondPositive
    ⟨41932056, 41962806⟩ ⟨728970035, 729074893⟩) (.covered .secondPositive ⟨41962805, 41983306⟩
    ⟨728970035, 729074893⟩)))) (.splitPhi 41896181 (.splitPhi 41865432 (.covered .firstPositive
    ⟨41839807, 41870558⟩ ⟨729074892, 729179751⟩) (.covered .secondPositive ⟨41870557, 41901307⟩
    ⟨729074892, 729179751⟩)) (.splitPhi 41952555 (.splitPhi 41916681 (.covered .secondPositive
    ⟨41901306, 41921807⟩ ⟨729074892, 729179751⟩) (.covered .secondPositive ⟨41932056, 41957681⟩
    ⟨729074892, 729179751⟩)) (.covered .secondPositive ⟨41957680, 41983306⟩ ⟨729074892,
    729179751⟩))))))) (.splitTheta 729913753 (.splitTheta 729494323 (.splitTheta 729284608
    (.splitPhi 41901306 (.splitTheta 729179750 (.splitPhi 41839807 (.splitPhi 41798808 (.covered
    .firstPositive ⟨41757809, 41809059⟩ ⟨729179750, 729389466⟩) (.splitPhi 41829557 (.covered
    .firstPositive ⟨41809058, 41839808⟩ ⟨729179750, 729389466⟩) .empty)) (.splitPhi 41875682
    (.covered .secondPositive ⟨41850057, 41880808⟩ ⟨729179750, 729284609⟩) (.covered
    .secondPositive ⟨41880807, 41906432⟩ ⟨729179750, 729284609⟩))) (.splitPhi 41875682 (.covered
    .firstPositive ⟨41850057, 41880808⟩ ⟨729284608, 729389466⟩) (.covered .secondPositive
    ⟨41880807, 41906432⟩ ⟨729284608, 729389466⟩))) (.splitTheta 729179750 (.splitPhi 41926931
    (.covered .secondPositive ⟨41906431, 41932057⟩ ⟨729179750, 729284609⟩) (.splitPhi 41952555
    (.covered .secondPositive ⟨41932056, 41957681⟩ ⟨729179750, 729284609⟩) (.covered
    .secondPositive ⟨41957680, 41983306⟩ ⟨729179750, 729284609⟩))) (.splitPhi 41947430
    (.splitPhi 41926931 (.covered .secondPositive ⟨41906431, 41932057⟩ ⟨729284608, 729389466⟩)
    (.covered .secondPositive ⟨41932056, 41952556⟩ ⟨729284608, 729389466⟩)) (.splitPhi 41967930
    (.covered .secondPositive ⟨41952555, 41973056⟩ ⟨729284608, 729389466⟩) .empty))))
    (.splitTheta 729389465 (.splitPhi 41880807 (.splitPhi 41819308 (.splitPhi 41757809 .empty
    (.covered .firstPositive ⟨41778308, 41829558⟩ ⟨729389465, 729599181⟩)) (.splitPhi 41850057
    .empty (.covered .firstPositive ⟨41860307, 41885932⟩ ⟨729389465, 729494324⟩))) (.splitPhi
    41921806 (.splitPhi 41901306 (.covered .secondPositive ⟨41885931, 41906432⟩ ⟨729389465,
    729494324⟩) (.covered .secondPositive ⟨41906431, 41926932⟩ ⟨729389465, 729494324⟩))
    (.splitPhi 41942305 (.covered .secondPositive ⟨41926931, 41947431⟩ ⟨729389465, 729494324⟩)
    (.splitPhi 41962805 (.covered .secondPositive ⟨41947430, 41967931⟩ ⟨729389465, 729494324⟩)
    (.covered .secondPositive ⟨41967930, 41983306⟩ ⟨729389465, 729494324⟩))))) (.splitPhi
    41906431 (.splitPhi 41885931 (.covered .firstPositive ⟨41860307, 41891057⟩ ⟨729494323,
    729599181⟩) (.covered .secondPositive ⟨41891056, 41911557⟩ ⟨729494323, 729599181⟩))
    (.splitPhi 41942305 (.splitPhi 41926931 (.covered .secondPositive ⟨41911556, 41932057⟩
    ⟨729494323, 729599181⟩) (.covered .secondPositive ⟨41932056, 41947431⟩ ⟨729494323,
    729599181⟩)) (.splitPhi 41957680 (.covered .secondPositive ⟨41947430, 41962806⟩ ⟨729494323,
    729599181⟩) (.splitPhi 41973055 (.covered .secondPositive ⟨41962805, 41978181⟩ ⟨729494323,
    729599181⟩) .empty)))))) (.splitTheta 729704038 (.splitTheta 729599180 (.splitPhi 41896181
    (.splitPhi 41850057 (.splitPhi 41819308 (.covered .firstPositive ⟨41778308, 41829558⟩
    ⟨729599180, 729808897⟩) (.covered .firstPositive ⟨41829557, 41860308⟩ ⟨729599180,
    729808897⟩)) (.splitPhi 41870557 .empty (.covered .firstPositive ⟨41880807, 41901307⟩
    ⟨729599180, 729704039⟩))) (.splitPhi 41942305 (.splitPhi 41911556 (.covered .secondPositive
    ⟨41901306, 41916682⟩ ⟨729599180, 729704039⟩) (.splitPhi 41926931 (.covered .secondPositive
    ⟨41916681, 41932057⟩ ⟨729599180, 729704039⟩) (.covered .secondPositive ⟨41932056, 41947431⟩
    ⟨729599180, 729704039⟩))) (.splitPhi 41957680 (.covered .secondPositive ⟨41947430, 41962806⟩
    ⟨729599180, 729704039⟩) (.splitPhi 41973055 (.covered .secondPositive ⟨41962805, 41978181⟩
    ⟨729599180, 729704039⟩) .empty)))) (.splitPhi 41932056 (.splitPhi 41901306 (.covered
    .firstPositive ⟨41880807, 41906432⟩ ⟨729704038, 729808897⟩) (.splitPhi 41916681 (.covered
    .secondPositive ⟨41906431, 41921807⟩ ⟨729704038, 729808897⟩) (.covered .secondPositive
    ⟨41921806, 41937182⟩ ⟨729704038, 729808897⟩))) .empty)) (.splitPhi 41916681 (.splitPhi
    41880807 (.splitPhi 41839807 (.splitPhi 41778308 .empty (.covered .firstPositive ⟨41798808,
    41850058⟩ ⟨729808896, 730018612⟩)) .empty) (.splitTheta 729808896 (.splitPhi 41906431
    (.covered .firstPositive ⟨41891056, 41911557⟩ ⟨729808896, 729913754⟩) .empty) (.splitPhi
    41911556 (.covered .firstPositive ⟨41891056, 41916682⟩ ⟨729913753, 730018612⟩) .empty)))
    .empty))) (.splitPhi 41942305 (.splitTheta 730333184 (.splitTheta 730123468 (.splitPhi
    41891056 (.splitPhi 41850057 (.covered .firstPositive ⟨41798808, 41860308⟩ ⟨730018611,
    730228327⟩) .empty) (.splitTheta 730018611 (.splitPhi 41921806 (.covered .firstPositive
    ⟨41901306, 41926932⟩ ⟨730018611, 730123469⟩) .empty) (.splitPhi 41921806 (.covered
    .firstPositive ⟨41901306, 41926932⟩ ⟨730123468, 730228327⟩) .empty))) (.splitPhi 41901306
    (.splitPhi 41798808 (.splitPhi 41778308 (.covered .firstPositive ⟨41737309, 41798809⟩
    ⟨730228326, 730647757⟩) .empty) (.splitPhi 41860307 (.covered .firstPositive ⟨41819308,
    41870558⟩ ⟨730228326, 730438042⟩) .empty)) (.splitTheta 730228326 (.splitPhi 41932056
    (.covered .firstPositive ⟨41911556, 41937182⟩ ⟨730228326, 730333185⟩) .empty) (.splitPhi
    41932056 (.covered .firstPositive ⟨41911556, 41937182⟩ ⟨730333184, 730438042⟩) .empty))))
    (.splitTheta 730647756 (.splitPhi 41880807 (.splitTheta 730438041 (.splitPhi 41870557
    (.covered .firstPositive ⟨41819308, 41880808⟩ ⟨730438041, 730647757⟩) .empty) (.splitPhi
    41819308 (.splitPhi 41778308 (.covered .firstPositive ⟨41737309, 41798809⟩ ⟨730647756,
    731067188⟩) .empty) (.covered .firstPositive ⟨41839807, 41891057⟩ ⟨730647756, 730857473⟩)))
    (.splitTheta 730438041 (.splitPhi 41911556 .empty (.covered .firstPositive ⟨41921806,
    41947431⟩ ⟨730438041, 730542900⟩)) (.splitTheta 730542899 (.covered .firstPositive
    ⟨41921806, 41947431⟩ ⟨730542899, 730647757⟩) (.splitPhi 41911556 (.covered .firstPositive
    ⟨41891056, 41921807⟩ ⟨730647756, 730857473⟩) .empty)))) (.splitTheta 730857472 (.splitPhi
    41891056 (.covered .firstPositive ⟨41839807, 41901307⟩ ⟨730857472, 731067188⟩) (.splitPhi
    41921806 (.covered .firstPositive ⟨41901306, 41932057⟩ ⟨730857472, 731067188⟩) .empty))
    (.splitPhi 41860307 (.splitPhi 41798808 (.covered .firstPositive ⟨41737309, 41819309⟩
    ⟨731067187, 731486618⟩) .empty) (.splitTheta 731067187 (.splitPhi 41911556 (.covered
    .firstPositive ⟨41880807, 41921807⟩ ⟨731067187, 731276903⟩) .empty) (.splitPhi 41921806
    (.covered .firstPositive ⟨41880807, 41932057⟩ ⟨731276902, 731486618⟩) .empty))))))
    (.splitTheta 730280755 (.splitTheta 730175897 (.splitPhi 41965368 (.splitTheta 730123468
    (.splitTheta 730018611 .empty (.covered .secondPositive ⟨41947430, 41967931⟩ ⟨730123468,
    730175898⟩)) (.covered .secondPositive ⟨41947430, 41967931⟩ ⟨730175897, 730228327⟩))
    (.splitTheta 730123468 (.splitTheta 730018611 .empty (.covered .secondPositive ⟨41967930,
    41983306⟩ ⟨730123468, 730175898⟩)) (.covered .secondPositive ⟨41967930, 41983306⟩
    ⟨730175897, 730228327⟩))) (.splitTheta 730228326 (.splitPhi 41967930 (.splitPhi 41947430
    .empty (.covered .secondPositive ⟨41952555, 41970494⟩ ⟨730228326, 730280756⟩)) (.covered
    .secondPositive ⟨41970493, 41983306⟩ ⟨730228326, 730280756⟩)) (.splitPhi 41967930 (.covered
    .secondPositive ⟨41952555, 41970494⟩ ⟨730280755, 730333185⟩) (.covered .secondPositive
    ⟨41970493, 41983306⟩ ⟨730280755, 730333185⟩)))) (.splitTheta 730438041 (.splitTheta
    730333184 (.splitPhi 41970493 (.splitPhi 41952555 .empty (.covered .secondPositive
    ⟨41957680, 41973056⟩ ⟨730333184, 730385613⟩)) (.covered .secondPositive ⟨41973055, 41983306⟩
    ⟨730333184, 730385613⟩)) (.splitTheta 730385612 (.splitPhi 41967930 (.covered .firstPositive
    ⟨41957680, 41970494⟩ ⟨730385612, 730438042⟩) (.covered .secondPositive ⟨41970493, 41983306⟩
    ⟨730385612, 730438042⟩)) (.splitPhi 41957680 .empty (.splitPhi 41973055 (.covered
    .firstPositive ⟨41962805, 41975618⟩ ⟨730438041, 730490471⟩) (.covered .secondPositive
    ⟨41975617, 41983306⟩ ⟨730438041, 730490471⟩))))) (.splitTheta 730490470 (.splitPhi 41975617
    (.covered .firstPositive ⟨41962805, 41978181⟩ ⟨730490470, 730542900⟩) .empty) (.splitTheta
    730542899 (.splitPhi 41962805 (.splitPhi 41957680 (.covered .firstPositive ⟨41947430,
    41962806⟩ ⟨730542899, 730647757⟩) .empty) (.splitPhi 41978180 (.covered .firstPositive
    ⟨41967930, 41980743⟩ ⟨730542899, 730595329⟩) .empty)) (.covered .firstPositive ⟨41967930,
    41983306⟩ ⟨730595328, 730647757⟩)))))))

/-- The kernel verifies the selected residual endpoint for every rectangle. -/
theorem coverChecked : cover.check = true := by
  gerver_kernel_decide

end GerverSofa.PartE.ReplayData.Bundle027

namespace GerverSofa.PartE.ReplayData.Bundle028

/-- Verified rectangles indexed by the lower endpoints of the subdivision cells. -/
def cover : RectangleCover :=
  .splitPhi 42064281 (.splitTheta 731749614 (.splitPhi 41995468 (.splitTheta 731172044
    (.splitTheta 730857472 (.splitPhi 41962805 (.splitTheta 730647756 (.splitPhi 41957680
    (.covered .firstPositive ⟨41942305, 41962806⟩ ⟨730647756, 730752615⟩) .empty) (.splitTheta
    730752614 (.splitPhi 41957680 (.covered .firstPositive ⟨41942305, 41962806⟩ ⟨730752614,
    730857473⟩) .empty) (.covered .firstPositive ⟨41942305, 41967931⟩ ⟨730857472, 730962330⟩)))
    .empty) (.splitTheta 730962329 (.splitPhi 41967930 (.covered .firstPositive ⟨41942305,
    41973056⟩ ⟨730962329, 731067188⟩) .empty) (.splitTheta 731067187 (.splitPhi 41942305 .empty
    (.splitPhi 41973055 (.covered .firstPositive ⟨41952555, 41978181⟩ ⟨731067187, 731172045⟩)
    .empty)) (.covered .firstPositive ⟨41952555, 41983306⟩ ⟨731172044, 731276903⟩)))) (.splitPhi
    41942305 (.splitPhi 41880807 (.splitPhi 41798808 (.splitPhi 41696310 .empty (.covered
    .firstPositive ⟨41737309, 41819309⟩ ⟨731486617, 731906049⟩)) .empty) (.splitTheta 731486617
    (.splitPhi 41932056 (.covered .firstPositive ⟨41901306, 41942306⟩ ⟨731486617, 731696333⟩)
    .empty) (.covered .firstPositive ⟨41901306, 41952556⟩ ⟨731696332, 731906049⟩))) (.splitPhi
    41962805 (.splitPhi 41943040 (.covered .firstPositive ⟨41943040, 41995469⟩ ⟨731626204,
    731657300⟩) .empty) (.splitPhi 41978180 .empty (.covered .firstPositive ⟨41995468, 42021684⟩
    ⟨731626204, 731657300⟩))))) (.splitPhi 42054451 (.splitPhi 42047897 (.splitPhi 42021683
    .empty (.splitTheta 731640780 (.covered .firstPositive ⟨42047897, 42054452⟩ ⟨731626204,
    731641752⟩) (.covered .firstPositive ⟨42047897, 42061005⟩ ⟨731742812, 731750587⟩)))
    (.splitTheta 731637864 (.covered .firstPositive ⟨42054451, 42061005⟩ ⟨731626204, 731638837⟩)
    (.covered .firstPositive ⟨42054451, 42061005⟩ ⟨731638836, 731641752⟩))) (.splitPhi 42061004
    (.splitTheta 731636407 (.covered .firstPositive ⟨42061004, 42064282⟩ ⟨731626204, 731636894⟩)
    (.splitTheta 731637378 .empty (.covered .firstPositive ⟨42061004, 42067559⟩ ⟨731742812,
    731750587⟩))) (.splitTheta 731630576 (.splitTheta 731627661 .empty (.splitTheta 731629119
    (.covered .firstPositive ⟨42064281, 42067559⟩ ⟨731628147, 731629606⟩) (.covered
    .firstPositive ⟨42064281, 42067559⟩ ⟨731629605, 731631063⟩))) (.splitTheta 731634463
    (.splitTheta 731632520 (.covered .firstPositive ⟨42064281, 42067559⟩ ⟨731631062, 731633007⟩)
    (.covered .firstPositive ⟨42064281, 42067559⟩ ⟨731633006, 731634950⟩)) (.splitTheta
    731636893 (.covered .firstPositive ⟨42064281, 42067559⟩ ⟨731634949, 731637379⟩) .empty))))))
    (.splitTheta 734842060 (.splitTheta 732744908 (.splitPhi 41901306 (.splitTheta 731906048
    (.splitPhi 41819308 (.covered .firstPositive ⟨41737309, 41839808⟩ ⟨731906048, 732325479⟩)
    .empty) (.splitTheta 732325478 (.splitPhi 41737309 .empty (.splitPhi 41860307 (.covered
    .firstPositive ⟨41778308, 41880808⟩ ⟨732325478, 732744909⟩) .empty)) (.splitPhi 41860307
    (.covered .firstPositive ⟨41778308, 41880808⟩ ⟨732744908, 733164340⟩) .empty))) (.splitTheta
    732115763 (.splitTheta 731906048 (.splitPhi 41962805 (.covered .firstPositive ⟨41921806,
    41973056⟩ ⟨731906048, 732115764⟩) .empty) (.splitPhi 41962805 (.covered .firstPositive
    ⟨41921806, 41973056⟩ ⟨732115763, 732325479⟩) .empty)) (.splitTheta 732325478 (.splitPhi
    41921806 .empty (.covered .firstPositive ⟨41942305, 41983306⟩ ⟨732325478, 732535194⟩))
    (.splitTheta 732535193 (.covered .firstPositive ⟨41942305, 41983306⟩ ⟨732535193, 732744909⟩)
    .empty)))) (.splitTheta 733583769 (.splitPhi 41901306 (.splitTheta 733164339 (.splitPhi
    41778308 .empty (.covered .firstPositive ⟨41819308, 41921807⟩ ⟨733164339, 733583770⟩))
    (.covered .firstPositive ⟨41819308, 41921807⟩ ⟨733583769, 734003201⟩)) (.splitTheta
    733164339 .empty (.covered .firstPositive ⟨41921806, 41983306⟩ ⟨733583769, 734003201⟩)))
    (.splitTheta 734003200 (.splitPhi 41819308 (.splitPhi 41737309 (.covered .firstPositive
    ⟨41655310, 41778309⟩ ⟨734003200, 734842061⟩) .empty) (.splitPhi 41942305 (.covered
    .firstPositive ⟨41860307, 41962806⟩ ⟨734003200, 734422631⟩) .empty)) (.splitTheta 734422630
    (.splitPhi 41942305 (.covered .firstPositive ⟨41860307, 41962806⟩ ⟨734422630, 734842061⟩)
    .empty) (.splitPhi 41819308 (.splitPhi 41778308 (.covered .firstPositive ⟨41655310,
    41819309⟩ ⟨734842060, 735680922⟩) .empty) (.splitPhi 41860307 .empty (.covered
    .firstPositive ⟨41901306, 41983306⟩ ⟨734842060, 735261492⟩))))))) (.splitTheta 739036364
    (.splitTheta 736519782 (.splitPhi 41860307 (.splitTheta 735680921 (.splitPhi 41778308
    (.covered .firstPositive ⟨41655310, 41819309⟩ ⟨735680921, 736519783⟩) .empty) (.splitPhi
    41819308 (.covered .firstPositive ⟨41655310, 41860308⟩ ⟨736519782, 737358644⟩) .empty))
    (.splitTheta 735261491 (.covered .firstPositive ⟨41901306, 41983306⟩ ⟨735261491, 735680922⟩)
    .empty)) (.splitTheta 737358643 (.splitPhi 41819308 (.covered .firstPositive ⟨41655310,
    41860308⟩ ⟨737358643, 738197505⟩) (.covered .firstPositive ⟨41860307, 41983306⟩ ⟨737358643,
    738197505⟩)) (.splitTheta 738197504 (.splitPhi 41655310 (.splitPhi 41491313 (.covered
    .firstPositive ⟨41327316, 41573313⟩ ⟨738197504, 739875226⟩) .empty) (.splitPhi 41901306
    (.covered .firstPositive ⟨41737309, 41942306⟩ ⟨738197504, 739036365⟩) .empty)) (.covered
    .firstPositive ⟨41737309, 41983306⟩ ⟨739036364, 739875226⟩)))) (.splitTheta 742391808
    (.splitPhi 41737309 (.splitTheta 739875225 (.splitPhi 41573312 (.covered .firstPositive
    ⟨41327316, 41655311⟩ ⟨739875225, 741552948⟩) .empty) (.splitPhi 41573312 (.covered
    .firstPositive ⟨41327316, 41655311⟩ ⟨741552947, 743230669⟩) .empty)) (.splitTheta 740714086
    (.splitTheta 739875225 (.covered .firstPositive ⟨41819308, 41983306⟩ ⟨739875225, 740714087⟩)
    (.covered .firstPositive ⟨41819308, 41983306⟩ ⟨740714086, 741552948⟩)) .empty)) (.splitTheta
    744908390 (.splitTheta 743230668 (.splitPhi 41655310 (.covered .firstPositive ⟨41327316,
    41737310⟩ ⟨743230668, 744908391⟩) .empty) (.splitPhi 41737309 (.splitPhi 41327316 .empty
    (.covered .firstPositive ⟨41491313, 41819309⟩ ⟨744908390, 746586113⟩)) .empty)) (.splitTheta
    746586112 (.splitPhi 41819308 (.covered .firstPositive ⟨41491313, 41901307⟩ ⟨746586112,
    748263834⟩) .empty) (.splitTheta 748263833 (.splitPhi 41491313 .empty (.covered
    .firstPositive ⟨41655310, 41983306⟩ ⟨748263833, 749941556⟩)) (.covered .firstPositive
    ⟨41655310, 41983306⟩ ⟨749941555, 751619277⟩)))))))) (.splitPhi 42070835 (.splitPhi 42067558
    (.splitTheta 731633492 (.splitTheta 731629605 (.splitTheta 731627661 .empty (.splitTheta
    731628633 .empty (.splitTheta 731628876 .empty (.covered .firstPositive ⟨42067558, 42069197⟩
    ⟨731629119, 731629849⟩)))) (.splitTheta 731631305 (.splitTheta 731630333 (.covered
    .firstPositive ⟨42067558, 42069197⟩ ⟨731629848, 731630577⟩) (.covered .firstPositive
    ⟨42067558, 42069197⟩ ⟨731630576, 731631549⟩)) (.splitTheta 731632277 (.covered
    .firstPositive ⟨42067558, 42069197⟩ ⟨731631548, 731632521⟩) (.covered .firstPositive
    ⟨42067558, 42069197⟩ ⟨731632520, 731633735⟩)))) (.splitTheta 731637621 (.splitTheta
    731634949 (.covered .firstPositive ⟨42067558, 42069197⟩ ⟨731633734, 731635193⟩) (.splitTheta
    731636650 (.covered .firstPositive ⟨42067558, 42069197⟩ ⟨731635192, 731636894⟩) (.covered
    .firstPositive ⟨42067558, 42069197⟩ ⟨731636893, 731637865⟩))) (.covered .firstPositive
    ⟨42067558, 42070836⟩ ⟨731742812, 731750587⟩))) (.splitPhi 42069196 (.splitTheta 731631791
    (.splitTheta 731628876 (.splitTheta 731627418 (.splitTheta 731626689 (.covered
    .secondNegative ⟨42069196, 42070836⟩ ⟨731626204, 731626933⟩) (.covered .secondNegative
    ⟨42069196, 42070836⟩ ⟨731626932, 731627662⟩)) (.splitTheta 731628147 (.covered
    .secondNegative ⟨42069196, 42070836⟩ ⟨731627661, 731628391⟩) (.covered .secondNegative
    ⟨42069196, 42070836⟩ ⟨731628390, 731629120⟩))) (.splitTheta 731629848 (.covered
    .secondNegative ⟨42069196, 42070836⟩ ⟨731629119, 731630091⟩) (.splitTheta 731630819
    (.covered .secondNegative ⟨42069196, 42070836⟩ ⟨731630090, 731631063⟩) (.covered
    .secondNegative ⟨42069196, 42070836⟩ ⟨731631062, 731632035⟩)))) (.splitTheta 731635192
    (.splitTheta 731633977 (.splitTheta 731632763 (.covered .secondNegative ⟨42069196, 42070836⟩
    ⟨731632034, 731633007⟩) (.covered .secondNegative ⟨42069196, 42070836⟩ ⟨731633006,
    731634221⟩)) (.covered .secondNegative ⟨42069196, 42070836⟩ ⟨731634220, 731635436⟩))
    (.splitTheta 731636407 (.covered .secondNegative ⟨42069196, 42070836⟩ ⟨731635435,
    731636651⟩) (.covered .secondNegative ⟨42069196, 42070836⟩ ⟨731636650, 731637865⟩))))
    (.splitTheta 731633977 (.splitTheta 731630090 (.splitTheta 731627904 (.splitTheta 731626932
    (.covered .secondNegative ⟨42070835, 42072474⟩ ⟨731626204, 731627176⟩) (.covered
    .secondNegative ⟨42070835, 42072474⟩ ⟨731627175, 731628148⟩)) (.splitTheta 731628876
    (.covered .secondNegative ⟨42070835, 42072474⟩ ⟨731628147, 731629120⟩) (.covered
    .secondNegative ⟨42070835, 42072474⟩ ⟨731629119, 731630334⟩))) (.splitTheta 731632520
    (.splitTheta 731631305 (.covered .secondNegative ⟨42070835, 42072474⟩ ⟨731630333,
    731631549⟩) (.covered .secondNegative ⟨42070835, 42072474⟩ ⟨731631548, 731632764⟩))
    (.covered .secondNegative ⟨42070835, 42072474⟩ ⟨731632763, 731634221⟩))) (.splitTheta
    731637621 (.splitTheta 731635435 (.covered .secondNegative ⟨42070835, 42072474⟩ ⟨731634220,
    731635679⟩) (.splitTheta 731637136 (.covered .secondNegative ⟨42070835, 42072474⟩
    ⟨731635678, 731637379⟩) .empty)) (.splitTheta 731747185 (.covered .secondNegative ⟨42070835,
    42074113⟩ ⟨731742812, 731747671⟩) (.covered .secondNegative ⟨42070835, 42074113⟩ ⟨731747670,
    731750587⟩)))))) (.splitTheta 731637621 (.splitPhi 42072473 (.splitTheta 731631305
    (.splitTheta 731628390 (.splitTheta 731627175 (.covered .secondNegative ⟨42072473, 42074113⟩
    ⟨731626204, 731627419⟩) (.covered .secondNegative ⟨42072473, 42074113⟩ ⟨731627418,
    731628634⟩)) (.splitTheta 731629848 (.covered .secondNegative ⟨42072473, 42074113⟩
    ⟨731628633, 731630091⟩) (.covered .secondNegative ⟨42072473, 42074113⟩ ⟨731630090,
    731631549⟩))) (.splitTheta 731634706 (.splitTheta 731633006 (.covered .secondNegative
    ⟨42072473, 42074113⟩ ⟨731631548, 731633250⟩) (.covered .secondNegative ⟨42072473, 42074113⟩
    ⟨731633249, 731634950⟩)) (.splitTheta 731636650 (.covered .secondNegative ⟨42072473,
    42074113⟩ ⟨731634949, 731636894⟩) (.covered .secondNegative ⟨42072473, 42074113⟩ ⟨731636893,
    731637865⟩)))) (.splitPhi 42075750 (.splitTheta 731631548 .empty (.splitPhi 42074112
    (.covered .firstNegative ⟨42074112, 42075751⟩ ⟨731632034, 731633978⟩) (.covered
    .firstNegative ⟨42075750, 42077389⟩ ⟨731632034, 731633978⟩))) (.splitPhi 42077388 (.covered
    .firstNegative ⟨42077388, 42080666⟩ ⟨731626204, 731633978⟩) (.splitPhi 42080665 (.covered
    .firstNegative ⟨42080665, 42087220⟩ ⟨731626204, 731633978⟩) (.covered .firstNegative
    ⟨42087219, 42100327⟩ ⟨731626204, 731633978⟩))))) (.splitPhi 42080665 (.splitPhi 42074112
    (.splitTheta 731747670 (.covered .secondNegative ⟨42074112, 42077389⟩ ⟨731742812,
    731748157⟩) (.covered .secondNegative ⟨42074112, 42077389⟩ ⟨731748156, 731750587⟩))
    (.splitPhi 42077388 (.splitTheta 731748156 (.covered .secondNegative ⟨42077388, 42080666⟩
    ⟨731742812, 731748643⟩) (.covered .secondNegative ⟨42077388, 42080666⟩ ⟨731748642,
    731750587⟩)) (.splitTheta 731748642 (.covered .secondNegative ⟨42080665, 42083943⟩
    ⟨731742812, 731749129⟩) (.covered .secondNegative ⟨42080665, 42083943⟩ ⟨731749128,
    731750587⟩)))) (.splitPhi 42093772 (.splitPhi 42083942 (.covered .firstNegative ⟨42083942,
    42087220⟩ ⟨731742812, 731750587⟩) (.splitPhi 42087219 (.covered .firstNegative ⟨42087219,
    42093773⟩ ⟨731742812, 731750587⟩) (.covered .firstNegative ⟨42093772, 42100327⟩ ⟨731742812,
    731750587⟩))) (.splitPhi 42152755 (.splitPhi 42126540 (.splitPhi 42100326 .empty (.covered
    .firstNegative ⟨42126540, 42152756⟩ ⟨731735038, 731750587⟩)) (.covered .firstNegative
    ⟨42152755, 42205185⟩ ⟨731688395, 731750587⟩)) (.splitPhi 42205184 (.covered .firstNegative
    ⟨42205184, 42257613⟩ ⟨731688395, 731750587⟩) (.covered .firstNegative ⟨42257612, 42362471⟩
    ⟨731688395, 731750587⟩)))))))

/-- The kernel verifies the selected residual endpoint for every rectangle. -/
theorem coverChecked : cover.check = true := by
  gerver_kernel_decide

end GerverSofa.PartE.ReplayData.Bundle028

namespace GerverSofa.PartE.ReplayData.Bundle029

/-- Verified rectangles indexed by the lower endpoints of the subdivision cells. -/
def cover : RectangleCover :=
  .splitPhi 42070835 (.splitPhi 42067558 (.splitPhi 42064281 (.splitPhi 42061004 (.splitTheta
    731650011 (.splitPhi 42054451 (.splitPhi 42047897 (.covered .firstPositive ⟨42047897,
    42054452⟩ ⟨731641751, 731650498⟩) (.covered .firstPositive ⟨42054451, 42061005⟩ ⟨731641751,
    731650498⟩)) (.covered .firstPositive ⟨42061004, 42064282⟩ ⟨731637864, 731650498⟩))
    (.splitPhi 42054451 (.splitPhi 41995468 (.splitPhi 41943040 (.covered .firstPositive
    ⟨41943040, 41995469⟩ ⟨731657299, 731688396⟩) (.covered .firstPositive ⟨41995468, 42021684⟩
    ⟨731657299, 731688396⟩)) (.splitTheta 731665073 .empty (.splitTheta 731668960 .empty
    (.splitTheta 731680621 (.covered .firstPositive ⟨42021683, 42047898⟩ ⟨731672847, 731684509⟩)
    .empty)))) (.covered .firstPositive ⟨42061004, 42064282⟩ ⟨731650497, 731665074⟩)))
    (.splitTheta 731651955 (.splitTheta 731643695 (.splitTheta 731640294 (.covered
    .firstPositive ⟨42064281, 42067559⟩ ⟨731637864, 731640781⟩) (.covered .firstPositive
    ⟨42064281, 42067559⟩ ⟨731640780, 731644182⟩)) (.splitTheta 731647582 (.covered
    .firstPositive ⟨42064281, 42067559⟩ ⟨731644181, 731648069⟩) (.covered .firstPositive
    ⟨42064281, 42067559⟩ ⟨731648068, 731652441⟩))) (.splitTheta 731657299 (.covered
    .firstPositive ⟨42064281, 42067559⟩ ⟨731652440, 731657786⟩) (.splitTheta 731663615 (.covered
    .firstPositive ⟨42064281, 42067559⟩ ⟨731657785, 731664102⟩) .empty)))) (.splitTheta
    731652440 (.splitTheta 731645152 (.splitTheta 731642237 (.splitTheta 731639808 (.covered
    .firstPositive ⟨42067558, 42069197⟩ ⟨731637864, 731640052⟩) (.covered .firstPositive
    ⟨42067558, 42069197⟩ ⟨731640051, 731642481⟩)) (.covered .firstPositive ⟨42067558, 42069197⟩
    ⟨731642480, 731645396⟩)) (.splitTheta 731648553 (.covered .firstPositive ⟨42067558,
    42069197⟩ ⟨731645395, 731648797⟩) (.covered .firstPositive ⟨42067558, 42069197⟩ ⟨731648796,
    731652684⟩))) (.splitTheta 731656813 (.covered .firstPositive ⟨42067558, 42069197⟩
    ⟨731652683, 731657057⟩) (.splitTheta 731661915 (.covered .firstPositive ⟨42067558, 42069197⟩
    ⟨731657056, 731662159⟩) (.covered .firstPositive ⟨42067558, 42069197⟩ ⟨731662158,
    731665074⟩))))) (.splitPhi 42069196 (.splitTheta 731650983 (.splitTheta 731644424
    (.splitTheta 731640780 (.splitTheta 731639079 (.covered .secondNegative ⟨42069196, 42070836⟩
    ⟨731637864, 731639323⟩) (.covered .secondNegative ⟨42069196, 42070836⟩ ⟨731639322,
    731641023⟩)) (.splitTheta 731642480 (.covered .secondNegative ⟨42069196, 42070836⟩
    ⟨731641022, 731642724⟩) (.covered .secondNegative ⟨42069196, 42070836⟩ ⟨731642723,
    731644668⟩))) (.splitTheta 731648553 (.splitTheta 731646367 (.covered .secondNegative
    ⟨42069196, 42070836⟩ ⟨731644667, 731646611⟩) (.covered .secondNegative ⟨42069196, 42070836⟩
    ⟨731646610, 731648797⟩)) (.covered .secondNegative ⟨42069196, 42070836⟩ ⟨731648796,
    731651227⟩))) (.splitTheta 731659000 (.splitTheta 731656084 (.splitTheta 731653412 (.covered
    .secondNegative ⟨42069196, 42070836⟩ ⟨731651226, 731653656⟩) (.covered .secondNegative
    ⟨42069196, 42070836⟩ ⟨731653655, 731656328⟩)) (.covered .secondNegative ⟨42069196, 42070836⟩
    ⟨731656327, 731659244⟩)) (.splitTheta 731662158 (.covered .secondNegative ⟨42069196,
    42070836⟩ ⟨731659243, 731662402⟩) (.covered .secondNegative ⟨42069196, 42070836⟩ ⟨731662401,
    731665074⟩)))) (.splitTheta 731650497 (.splitTheta 731643209 (.splitTheta 731641265
    (.splitTheta 731639322 (.covered .secondNegative ⟨42070835, 42072474⟩ ⟨731637864,
    731639566⟩) (.covered .secondNegative ⟨42070835, 42072474⟩ ⟨731639565, 731641509⟩))
    (.covered .secondNegative ⟨42070835, 42072474⟩ ⟨731641508, 731643453⟩)) (.splitTheta
    731647825 (.splitTheta 731645395 (.covered .secondNegative ⟨42070835, 42072474⟩ ⟨731643452,
    731645639⟩) (.covered .secondNegative ⟨42070835, 42072474⟩ ⟨731645638, 731648069⟩))
    (.covered .secondNegative ⟨42070835, 42072474⟩ ⟨731648068, 731650741⟩))) (.splitTheta
    731656084 (.splitTheta 731653169 (.covered .secondNegative ⟨42070835, 42072474⟩ ⟨731650740,
    731653413⟩) (.covered .secondNegative ⟨42070835, 42072474⟩ ⟨731653412, 731656328⟩))
    (.splitTheta 731659243 (.covered .secondNegative ⟨42070835, 42072474⟩ ⟨731656327,
    731659486⟩) (.splitTheta 731662644 (.covered .secondNegative ⟨42070835, 42072474⟩
    ⟨731659485, 731662888⟩) (.covered .secondNegative ⟨42070835, 42072474⟩ ⟨731662887,
    731665074⟩))))))) (.splitPhi 42074112 (.splitPhi 42072473 (.splitTheta 731652197
    (.splitTheta 731644181 (.splitTheta 731641751 (.splitTheta 731639565 (.covered
    .secondNegative ⟨42072473, 42074113⟩ ⟨731637864, 731639809⟩) (.covered .secondNegative
    ⟨42072473, 42074113⟩ ⟨731639808, 731641995⟩)) (.covered .secondNegative ⟨42072473, 42074113⟩
    ⟨731641994, 731644425⟩)) (.splitTheta 731649282 (.splitTheta 731646610 (.covered
    .secondNegative ⟨42072473, 42074113⟩ ⟨731644424, 731646854⟩) (.covered .secondNegative
    ⟨42072473, 42074113⟩ ⟨731646853, 731649526⟩)) (.covered .secondNegative ⟨42072473, 42074113⟩
    ⟨731649525, 731652441⟩))) (.splitTheta 731658757 (.splitTheta 731655356 (.covered
    .secondNegative ⟨42072473, 42074113⟩ ⟨731652440, 731655600⟩) (.covered .secondNegative
    ⟨42072473, 42074113⟩ ⟨731655599, 731659001⟩)) (.splitTheta 731662401 (.covered
    .secondNegative ⟨42072473, 42074113⟩ ⟨731659000, 731662645⟩) (.covered .secondNegative
    ⟨42072473, 42074113⟩ ⟨731662644, 731665074⟩)))) (.splitTheta 731646367 (.splitTheta
    731641022 (.splitTheta 731636407 (.covered .firstNegative ⟨42074112, 42075751⟩ ⟨731633977,
    731636651⟩) (.splitTheta 731638593 (.covered .firstNegative ⟨42074112, 42075751⟩ ⟨731636650,
    731638837⟩) (.covered .secondNegative ⟨42074112, 42075751⟩ ⟨731638836, 731641266⟩)))
    (.splitTheta 731643695 (.covered .secondNegative ⟨42074112, 42075751⟩ ⟨731641265,
    731643939⟩) (.covered .secondNegative ⟨42074112, 42075751⟩ ⟨731643938, 731646611⟩)))
    (.splitTheta 731652440 (.splitTheta 731649282 (.covered .secondNegative ⟨42074112, 42075751⟩
    ⟨731646610, 731649526⟩) (.covered .secondNegative ⟨42074112, 42075751⟩ ⟨731649525,
    731652684⟩)) (.splitTheta 731655841 (.covered .secondNegative ⟨42074112, 42075751⟩
    ⟨731652683, 731656085⟩) (.covered .secondNegative ⟨42074112, 42075751⟩ ⟨731656084,
    731657300⟩))))) (.splitPhi 42075750 (.splitTheta 731646367 (.splitTheta 731640537 (.covered
    .firstNegative ⟨42075750, 42077389⟩ ⟨731633977, 731640781⟩) (.covered .firstNegative
    ⟨42075750, 42077389⟩ ⟨731640780, 731646611⟩)) (.splitTheta 731651469 (.covered
    .firstNegative ⟨42075750, 42077389⟩ ⟨731646610, 731651713⟩) (.splitTheta 731655841 (.covered
    .firstNegative ⟨42075750, 42077389⟩ ⟨731651712, 731656085⟩) (.covered .firstNegative
    ⟨42075750, 42077389⟩ ⟨731656084, 731657300⟩)))) (.splitPhi 42077388 (.splitTheta 731647582
    (.splitTheta 731641265 (.covered .firstNegative ⟨42077388, 42080666⟩ ⟨731633977, 731641752⟩)
    (.covered .firstNegative ⟨42077388, 42080666⟩ ⟨731641751, 731648069⟩)) (.splitTheta
    731652926 (.covered .firstNegative ⟨42077388, 42080666⟩ ⟨731648068, 731653413⟩) (.covered
    .firstNegative ⟨42077388, 42080666⟩ ⟨731653412, 731657300⟩))) (.splitPhi 42080665
    (.splitTheta 731641751 (.covered .firstNegative ⟨42080665, 42087220⟩ ⟨731633977, 731642724⟩)
    (.splitTheta 731649525 (.covered .firstNegative ⟨42080665, 42087220⟩ ⟨731642723, 731650498⟩)
    (.covered .firstNegative ⟨42080665, 42087220⟩ ⟨731650497, 731657300⟩))) (.splitPhi 42087219
    (.splitTheta 731643695 (.covered .firstNegative ⟨42087219, 42100327⟩ ⟨731633977, 731645639⟩)
    (.splitTheta 731653412 (.covered .firstNegative ⟨42087219, 42100327⟩ ⟨731645638, 731655357⟩)
    .empty)) (.splitPhi 42100326 (.splitTheta 731641751 (.covered .firstNegative ⟨42100326,
    42126541⟩ ⟨731626204, 731645639⟩) (.covered .firstNegative ⟨42100326, 42126541⟩ ⟨731645638,
    731657300⟩)) (.covered .firstNegative ⟨42126540, 42152756⟩ ⟨731626204, 731657300⟩)))))))

/-- The kernel verifies the selected residual endpoint for every rectangle. -/
theorem coverChecked : cover.check = true := by
  gerver_kernel_decide

end GerverSofa.PartE.ReplayData.Bundle029
