/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RouteLiteral
public import LeanPool.ErdosNesetril.Replay.RouteScan338345
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteValidation

/-! Check the stored routes for rows 264 through 275 of block 345. -/

@[expose] public section

namespace EN.Certificate.ReplayFlagActions.Block345

open EN.Certificate.ReplayGluingRows.Block345 VerifiedFlagAction

/-- The flag-action routes for row index 264. -/
def RouteRow264 : Array (Route 1) := singleRoutes% "31598:;31599:;31600:;31601:;31602:;31603:;3160\
    4:;31605:;31606:;31607:;31608:;31609:;31610:;31611:;31612:;31613:;31614:;31615:;31616:;31617:;\
    31618:;31619:;31620:;31621:;31622:;31623:;31624:;31625:;31626:;31627:;31628:;31629:;31630:;316\
    31:;31632:;31633:;31634:;31635:;31636:;31637:;31638:;31639:;31640:;31641:;31642:;31643:;31644:;\
    31645:;31646:;31647:;31648:;31649:;31650:;31651:;31652:;31653:;31654:;31655:;31656:;31657:;31\
    658:;31659:;31660:;31661:;31662:;31663:;31664:;31665:;31666:;31667:;31668:;31669:;31670:;31671\
    :;31672:"

/-- The route validity condition for a column of row 264. -/
abbrev RouteRow264Check (j : Fin 75) : Prop :=
  let route := (RouteRow264[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (264, 264 + j.val) = true

theorem RouteRow264OK : ∀ j : Fin 75, RouteRow264Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 75) RouteRow264 (fun k route =>
    routeWithLookup 264 (264 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 264 (264 + j.val) (RouteRow264[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 265. -/
def RouteRow265 : Array (Route 1) := singleRoutes% "31598:0;31601:0;31600:0;31602:0;31603:0;31605:\
    0;31604:0;31607:0;31606:0;31630:0;31629:0;31632:0;31631:0;31633:0;31635:0;31636:0;31634:0;3163\
    8:0;31637:0;31640:0;31639:0;31642:0;31641:0;31643:0;31644:0;31646:0;31647:0;31645:0;31649:0;31\
    648:0;31609:0;31608:0;31611:0;31610:0;31612:0;31615:0;31613:0;31614:0;31617:0;31616:0;31619:0;\
    31618:0;31621:0;31620:0;31622:0;31623:0;31626:0;31624:0;31625:0;31628:0;31627:0;31651:0;31650:\
    0;31653:0;31652:0;31654:0;31657:0;31658:0;31655:0;31656:0;31660:0;31659:0;31662:0;31661:0;3166\
    4:0;31663:0;31665:0;31666:0;31669:0;31670:0;31667:0;31668:0;31672:0;31671:0"

/-- The route validity condition for a column of row 265. -/
abbrev RouteRow265Check (j : Fin 74) : Prop :=
  let route := (RouteRow265[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (265, 265 + j.val) = true

theorem RouteRow265OK : ∀ j : Fin 74, RouteRow265Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 74) RouteRow265 (fun k route =>
    routeWithLookup 265 (265 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 265 (265 + j.val) (RouteRow265[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 266. -/
def RouteRow266 : Array (Route 1) := singleRoutes% "31673:;31674:;31675:;31676:;31677:;31678:;3167\
    9:;31680:;31681:;31682:;31683:;31684:;31685:;31686:;31687:;31688:;31689:;31690:;31691:;31692:;\
    31693:;31694:;31695:;31696:;31697:;31698:;31699:;31700:;31701:;31702:;31703:;31704:;31705:;317\
    06:;31707:;31708:;31709:;31710:;31711:;31712:;31713:;31714:;31715:;31716:;31717:;31718:;31719:;\
    31720:;31721:;31722:;31723:;31724:;31725:;31726:;31727:;31728:;31729:;31730:;31731:;31732:;31\
    733:;31734:;31735:;31736:;31737:;31738:;31739:;31740:;31741:;31742:;31743:;31744:;31745:"

/-- The route validity condition for a column of row 266. -/
abbrev RouteRow266Check (j : Fin 73) : Prop :=
  let route := (RouteRow266[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (266, 266 + j.val) = true

theorem RouteRow266OK : ∀ j : Fin 73, RouteRow266Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 73) RouteRow266 (fun k route =>
    routeWithLookup 266 (266 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 266 (266 + j.val) (RouteRow266[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 267. -/
def RouteRow267 : Array (Route 1) := singleRoutes% "31673:0;31675:0;31676:0;31678:0;31677:0;31680:\
    0;31679:0;31703:0;31702:0;31705:0;31704:0;31706:0;31708:0;31709:0;31707:0;31711:0;31710:0;3171\
    3:0;31712:0;31715:0;31714:0;31716:0;31717:0;31719:0;31720:0;31718:0;31722:0;31721:0;31682:0;31\
    681:0;31684:0;31683:0;31685:0;31688:0;31686:0;31687:0;31690:0;31689:0;31692:0;31691:0;31694:0;\
    31693:0;31695:0;31696:0;31699:0;31697:0;31698:0;31701:0;31700:0;31724:0;31723:0;31726:0;31725:\
    0;31727:0;31730:0;31731:0;31728:0;31729:0;31733:0;31732:0;31735:0;31734:0;31737:0;31736:0;3173\
    8:0;31739:0;31742:0;31743:0;31740:0;31741:0;31745:0;31744:0"

/-- The route validity condition for a column of row 267. -/
abbrev RouteRow267Check (j : Fin 72) : Prop :=
  let route := (RouteRow267[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (267, 267 + j.val) = true

theorem RouteRow267OK : ∀ j : Fin 72, RouteRow267Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 72) RouteRow267 (fun k route =>
    routeWithLookup 267 (267 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 267 (267 + j.val) (RouteRow267[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 268. -/
def RouteRow268 : Array (Route 1) := singleRoutes% "31746:;31747:;31748:;31748:0;31749:;31749:0;31\
    750:;31751:;31752:;31753:;31754:;31755:;31756:;31757:;31758:;31759:;31760:;31761:;31762:;31763\
    :;31764:;31765:;31766:;31767:;31768:;31769:;31770:;31751:0;31750:0;31753:0;31752:0;31754:0;317\
    57:0;31755:0;31756:0;31759:0;31758:0;31761:0;31760:0;31763:0;31762:0;31764:0;31765:0;31768:0;3\
    1766:0;31767:0;31770:0;31769:0;31771:;31771:0;31772:;31772:0;31773:;31774:;31775:;31774:0;3177\
    5:0;31776:;31776:0;31777:;31777:0;31778:;31778:0;31779:;31780:;31781:;31782:;31781:0;31782:0;3\
    1783:;31783:0"

/-- The route validity condition for a column of row 268. -/
abbrev RouteRow268Check (j : Fin 71) : Prop :=
  let route := (RouteRow268[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (268, 268 + j.val) = true

theorem RouteRow268OK : ∀ j : Fin 71, RouteRow268Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 71) RouteRow268 (fun k route =>
    routeWithLookup 268 (268 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 268 (268 + j.val) (RouteRow268[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 269. -/
def RouteRow269 : Array (Route 1) := singleRoutes% "31784:;31785:;31785:0;31786:;31786:0;31787:;31\
    788:;31789:;31790:;31791:;31792:;31793:;31794:;31795:;31796:;31797:;31798:;31799:;31800:;31801\
    :;31802:;31803:;31804:;31805:;31806:;31807:;31788:0;31787:0;31790:0;31789:0;31791:0;31794:0;31\
    792:0;31793:0;31796:0;31795:0;31798:0;31797:0;31800:0;31799:0;31801:0;31802:0;31805:0;31803:0;\
    31804:0;31807:0;31806:0;31808:;31808:0;31809:;31809:0;31810:;31811:;31812:;31811:0;31812:0;318\
    13:;31813:0;31814:;31814:0;31815:;31815:0;31816:;31817:;31818:;31819:;31818:0;31819:0;31820:;3\
    1820:0"

/-- The route validity condition for a column of row 269. -/
abbrev RouteRow269Check (j : Fin 70) : Prop :=
  let route := (RouteRow269[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (269, 269 + j.val) = true

theorem RouteRow269OK : ∀ j : Fin 70, RouteRow269Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 70) RouteRow269 (fun k route =>
    routeWithLookup 269 (269 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 269 (269 + j.val) (RouteRow269[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 270. -/
def RouteRow270 : Array (Route 1) := singleRoutes% "31821:;31822:;31823:;31824:;31825:;31826:;3182\
    7:;31828:;31829:;31830:;31831:;31832:;31833:;31834:;31835:;31836:;31837:;31838:;31839:;31840:;\
    31841:;31842:;31843:;31844:;31845:;31846:;31847:;31848:;31849:;31850:;31851:;31852:;31853:;318\
    54:;31855:;31856:;31857:;31858:;31859:;31860:;31861:;31862:;31863:;31864:;31865:;31866:;31867:;\
    31868:;31869:;31870:;31871:;31872:;31873:;31874:;31875:;31876:;31877:;31878:;31879:;31880:;31\
    881:;31882:;31883:;31884:;31885:;31886:;31887:;31888:;31889:"

/-- The route validity condition for a column of row 270. -/
abbrev RouteRow270Check (j : Fin 69) : Prop :=
  let route := (RouteRow270[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (270, 270 + j.val) = true

theorem RouteRow270OK : ∀ j : Fin 69, RouteRow270Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 69) RouteRow270 (fun k route =>
    routeWithLookup 270 (270 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 270 (270 + j.val) (RouteRow270[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 271. -/
def RouteRow271 : Array (Route 1) := singleRoutes% "31821:0;31824:0;31823:0;31847:0;31846:0;31849:\
    0;31848:0;31850:0;31852:0;31853:0;31851:0;31855:0;31854:0;31857:0;31856:0;31859:0;31858:0;3186\
    0:0;31861:0;31863:0;31864:0;31862:0;31866:0;31865:0;31826:0;31825:0;31828:0;31827:0;31829:0;31\
    832:0;31830:0;31831:0;31834:0;31833:0;31836:0;31835:0;31838:0;31837:0;31839:0;31840:0;31843:0;\
    31841:0;31842:0;31845:0;31844:0;31868:0;31867:0;31870:0;31869:0;31871:0;31874:0;31875:0;31872:\
    0;31873:0;31877:0;31876:0;31879:0;31878:0;31881:0;31880:0;31882:0;31883:0;31886:0;31887:0;3188\
    4:0;31885:0;31889:0;31888:0"

/-- The route validity condition for a column of row 271. -/
abbrev RouteRow271Check (j : Fin 68) : Prop :=
  let route := (RouteRow271[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (271, 271 + j.val) = true

theorem RouteRow271OK : ∀ j : Fin 68, RouteRow271Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 68) RouteRow271 (fun k route =>
    routeWithLookup 271 (271 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 271 (271 + j.val) (RouteRow271[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 272. -/
def RouteRow272 : Array (Route 1) := singleRoutes% "31890:;31891:;31892:;31893:;31894:;31895:;3189\
    6:;31897:;31898:;31899:;31900:;31901:;31902:;31903:;31904:;31905:;31906:;31907:;31908:;31909:;\
    31910:;31911:;31912:;31913:;31914:;31915:;31916:;31917:;31918:;31919:;31920:;31921:;31922:;319\
    23:;31924:;31925:;31926:;31927:;31928:;31929:;31930:;31931:;31932:;31933:;31934:;31935:;31936:;\
    31937:;31938:;31939:;31940:;31941:;31942:;31943:;31944:;31945:;31946:;31947:;31948:;31949:;31\
    950:;31951:;31952:;31953:;31954:;31955:;31956:"

/-- The route validity condition for a column of row 272. -/
abbrev RouteRow272Check (j : Fin 67) : Prop :=
  let route := (RouteRow272[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (272, 272 + j.val) = true

theorem RouteRow272OK : ∀ j : Fin 67, RouteRow272Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 67) RouteRow272 (fun k route =>
    routeWithLookup 272 (272 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 272 (272 + j.val) (RouteRow272[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 273. -/
def RouteRow273 : Array (Route 1) := singleRoutes% "31890:0;31914:0;31913:0;31916:0;31915:0;31917:\
    0;31919:0;31920:0;31918:0;31922:0;31921:0;31924:0;31923:0;31926:0;31925:0;31927:0;31928:0;3193\
    0:0;31931:0;31929:0;31933:0;31932:0;31893:0;31892:0;31895:0;31894:0;31896:0;31899:0;31897:0;31\
    898:0;31901:0;31900:0;31903:0;31902:0;31905:0;31904:0;31906:0;31907:0;31910:0;31908:0;31909:0;\
    31912:0;31911:0;31935:0;31934:0;31937:0;31936:0;31938:0;31941:0;31942:0;31939:0;31940:0;31944:\
    0;31943:0;31946:0;31945:0;31948:0;31947:0;31949:0;31950:0;31953:0;31954:0;31951:0;31952:0;3195\
    6:0;31955:0"

/-- The route validity condition for a column of row 273. -/
abbrev RouteRow273Check (j : Fin 66) : Prop :=
  let route := (RouteRow273[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (273, 273 + j.val) = true

theorem RouteRow273OK : ∀ j : Fin 66, RouteRow273Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 66) RouteRow273 (fun k route =>
    routeWithLookup 273 (273 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 273 (273 + j.val) (RouteRow273[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 274. -/
def RouteRow274 : Array (Route 1) := singleRoutes% "31957:;31958:;31959:;31960:;31961:;31962:;3196\
    3:;31964:;31965:;31966:;31967:;31968:;31969:;31970:;31971:;31972:;31973:;31974:;31975:;31976:;\
    31977:;31978:;31979:;31980:;31981:;31982:;31983:;31984:;31985:;31986:;31987:;31988:;31989:;319\
    90:;31991:;31992:;31993:;31994:;31995:;31996:;31997:;31998:;31999:;32000:;32001:;32002:;32003:;\
    32004:;32005:;32006:;32007:;32008:;32009:;32010:;32011:;32012:;32013:;32014:;32015:;32016:;32\
    017:;32018:;32019:;32020:;32021:"

/-- The route validity condition for a column of row 274. -/
abbrev RouteRow274Check (j : Fin 65) : Prop :=
  let route := (RouteRow274[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (274, 274 + j.val) = true

theorem RouteRow274OK : ∀ j : Fin 65, RouteRow274Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 65) RouteRow274 (fun k route =>
    routeWithLookup 274 (274 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 274 (274 + j.val) (RouteRow274[j.val]?.getD default))).mpr checked

/-- The flag-action routes for row index 275. -/
def RouteRow275 : Array (Route 1) := singleRoutes% "32022:;32023:;32024:;32025:;32026:;32027:;3202\
    8:;32029:;32030:;32031:;32032:;32033:;32034:;32035:;32036:;32037:;32038:;32039:;32040:;32041:;\
    32042:;32043:;32044:;32045:;32046:;32047:;32048:;32049:;32050:;32051:;32052:;32053:;32054:;320\
    55:;32056:;32057:;32058:;32059:;32060:;32061:;32062:;32063:;32064:;32065:;32066:;32067:;32068:;\
    32069:;32070:;32071:;32072:;32073:;32074:;32075:;32076:;32077:;32078:;32079:;32080:;32081:;32\
    082:;32083:;32084:;32085:"

/-- The route validity condition for a column of row 275. -/
abbrev RouteRow275Check (j : Fin 64) : Prop :=
  let route := (RouteRow275[j.val]?).getD default
  numericPackedRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (275, 275 + j.val) = true

theorem RouteRow275OK : ∀ j : Fin 64, RouteRow275Check j := by
  intro j
  have checked := Scan338345.checkRow (w := 64) RouteRow275 (fun k route =>
    routeWithLookup 275 (275 + k) route) (by decide +kernel) (by decide +kernel) j
  exact (congrArg (fun result => result = true)
    (numericRoute_eq 275 (275 + j.val) (RouteRow275[j.val]?.getD default))).mpr checked

end EN.Certificate.ReplayFlagActions.Block345
