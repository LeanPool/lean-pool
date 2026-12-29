/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadPruneLiteDefs
public import LeanPool.SunFourSquareCubic.A273568QuadLayers1Masks
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Layers1 -/

@[expose] public section

namespace Sun273568.Quad.Prune1
open Sun273568.Quad Sun273568.Quad.Lite

/-- Four-prime pruning layer `L0` for the quad layers1layer0 case. -/
noncomputable def L0 : QuadLayer :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
    certificateQuadLayers1Mask0) (.leaf
    certificateQuadLayers1Mask1)) (.node (.leaf certificateQuadLayers1Mask2) (.leaf
      certificateQuadLayers1Mask3))) (.node (.node
    (.leaf certificateQuadLayers1Mask4) (.leaf certificateQuadLayers1Mask5)) (.node (.leaf
      certificateQuadLayers1Mask6) (.leaf
    certificateQuadLayers1Mask7)))) (.node (.node (.node (.leaf certificateQuadLayers1Mask8)
      (.leaf certificateQuadLayers1Mask9))
    (.node (.leaf certificateQuadLayers1Mask10) (.leaf certificateQuadLayers1Mask11))) (.node
      (.node (.leaf
    certificateQuadLayers1Mask12) (.leaf certificateQuadLayers1Mask13)) (.node (.leaf
      certificateQuadLayers1Mask14) (.leaf
    certificateQuadLayers1Mask15))))) (.node (.node (.node (.node (.leaf
      certificateQuadLayers1Mask16) (.leaf
    certificateQuadLayers1Mask17)) (.node (.leaf certificateQuadLayers1Mask18) (.leaf
      certificateQuadLayers1Mask19))) (.node (.node
    (.leaf certificateQuadLayers1Mask20) (.leaf certificateQuadLayers1Mask21)) (.node (.leaf
      certificateQuadLayers1Mask22) (.leaf
    certificateQuadLayers1Mask23)))) (.node (.node (.node (.leaf certificateQuadLayers1Mask24)
      (.leaf
    certificateQuadLayers1Mask25)) (.node (.leaf certificateQuadLayers1Mask26) (.leaf
      certificateQuadLayers1Mask27))) (.node (.node
    (.leaf certificateQuadLayers1Mask28) (.leaf certificateQuadLayers1Mask29)) (.node (.leaf
      certificateQuadLayers1Mask30) (.leaf
    certificateQuadLayers1Mask31)))))) (.node (.node (.node (.node (.node (.leaf
      certificateQuadLayers1Mask32) (.leaf
    certificateQuadLayers1Mask33)) (.node (.leaf certificateQuadLayers1Mask34) (.leaf
      certificateQuadLayers1Mask35))) (.node (.node
    (.leaf certificateQuadLayers1Mask36) (.leaf certificateQuadLayers1Mask37)) (.node (.leaf
      certificateQuadLayers1Mask38) (.leaf
    certificateQuadLayers1Mask39)))) (.node (.node (.node (.leaf certificateQuadLayers1Mask40)
      (.leaf
    certificateQuadLayers1Mask41)) (.node (.leaf certificateQuadLayers1Mask42) (.leaf
      certificateQuadLayers1Mask43))) (.node (.node
    (.leaf certificateQuadLayers1Mask44) (.leaf certificateQuadLayers1Mask45)) (.node (.leaf
      certificateQuadLayers1Mask46) (.leaf
    certificateQuadLayers1Mask47))))) (.node (.node (.node (.node (.leaf
      certificateQuadLayers1Mask48) (.leaf
    certificateQuadLayers1Mask49)) (.node (.leaf certificateQuadLayers1Mask50) (.leaf
      certificateQuadLayers1Mask51))) (.node (.node
    (.leaf certificateQuadLayers1Mask52) (.leaf certificateQuadLayers1Mask53)) (.node (.leaf
      certificateQuadLayers1Mask54) (.leaf
    certificateQuadLayers1Mask55)))) (.node (.node (.node (.leaf certificateQuadLayers1Mask56)
      (.leaf
    certificateQuadLayers1Mask57)) (.node (.leaf certificateQuadLayers1Mask58) (.leaf
      certificateQuadLayers1Mask59))) (.node (.node
    (.leaf certificateQuadLayers1Mask60) (.leaf certificateQuadLayers1Mask61)) (.node (.leaf
      certificateQuadLayers1Mask62) (.leaf
    certificateQuadLayers1Mask63))))))) (.node (.node (.node (.node (.node (.node (.leaf
      certificateQuadLayers1Mask64)
    (.leaf certificateQuadLayers1Mask65)) (.node (.leaf certificateQuadLayers1Mask66) (.leaf
      certificateQuadLayers1Mask67))) (.node
    (.node (.leaf certificateQuadLayers1Mask68) (.leaf certificateQuadLayers1Mask69)) (.node
      (.leaf certificateQuadLayers1Mask70)
    (.leaf certificateQuadLayers1Mask71)))) (.node (.node (.node (.leaf
      certificateQuadLayers1Mask72) (.leaf
    certificateQuadLayers1Mask73)) (.node (.leaf certificateQuadLayers1Mask74) (.leaf
      certificateQuadLayers1Mask75))) (.node (.node
    (.leaf certificateQuadLayers1Mask76) (.leaf certificateQuadLayers1Mask77)) (.node (.leaf
      certificateQuadLayers1Mask78) (.leaf
    certificateQuadLayers1Mask79))))) (.node (.node (.node (.node (.leaf
      certificateQuadLayers1Mask80) (.leaf
    certificateQuadLayers1Mask81)) (.node (.leaf certificateQuadLayers1Mask82) (.leaf
      certificateQuadLayers1Mask83))) (.node (.node
    (.leaf certificateQuadLayers1Mask84) (.leaf certificateQuadLayers1Mask85)) (.node (.leaf
      certificateQuadLayers1Mask86) (.leaf
    certificateQuadLayers1Mask87)))) (.node (.node (.node (.leaf certificateQuadLayers1Mask88)
      (.leaf
    certificateQuadLayers1Mask89)) (.node (.leaf certificateQuadLayers1Mask90) (.leaf
      certificateQuadLayers1Mask91))) (.node (.node
    (.leaf certificateQuadLayers1Mask92) (.leaf certificateQuadLayers1Mask93)) (.node (.leaf
      certificateQuadLayers1Mask94) (.leaf
    certificateQuadLayers1Mask95)))))) (.node (.node (.node (.node (.node (.leaf
      certificateQuadLayers1Mask96) (.leaf
    certificateQuadLayers1Mask97)) (.node (.leaf certificateQuadLayers1Mask98) (.leaf
      certificateQuadLayers1Mask99))) (.node (.node
    (.leaf certificateQuadLayers1Mask100) (.leaf certificateQuadLayers1Mask101)) (.node (.leaf
      certificateQuadLayers1Mask102)
    (.leaf certificateQuadLayers1Mask103)))) (.node (.node (.node (.leaf
      certificateQuadLayers1Mask104) (.leaf
    certificateQuadLayers1Mask105)) (.node (.leaf certificateQuadLayers1Mask106) (.leaf
      certificateQuadLayers1Mask107))) (.node
    (.node (.leaf certificateQuadLayers1Mask108) (.leaf certificateQuadLayers1Mask109)) (.node
      (.leaf
    certificateQuadLayers1Mask110) (.leaf certificateQuadLayers1Mask111))))) (.node (.node (.node
      (.node (.leaf
    certificateQuadLayers1Mask112) (.leaf certificateQuadLayers1Mask113)) (.node (.leaf
      certificateQuadLayers1Mask114) (.leaf
    certificateQuadLayers1Mask115))) (.node (.node (.leaf certificateQuadLayers1Mask116) (.leaf
      certificateQuadLayers1Mask117))
    (.node (.leaf certificateQuadLayers1Mask118) (.leaf certificateQuadLayers1Mask119)))) (.node
      (.node (.node (.leaf
    certificateQuadLayers1Mask120) (.leaf certificateQuadLayers1Mask121)) (.node (.leaf
      certificateQuadLayers1Mask122) (.leaf
    certificateQuadLayers1Mask123))) (.node (.node (.leaf certificateQuadLayers1Mask124) (.leaf
      certificateQuadLayers1Mask125))
    (.node (.leaf certificateQuadLayers1Mask126) (.leaf certificateQuadLayers1Mask127))))))))
      (.node (.node (.node
    (.node (.node (.node (.node (.leaf certificateQuadLayers1Mask128) (.leaf
      certificateQuadLayers1Mask129)) (.node
    (.leaf certificateQuadLayers1Mask130) (.leaf certificateQuadLayers1Mask131))) (.node (.node
      (.leaf
    certificateQuadLayers1Mask132) (.leaf certificateQuadLayers1Mask133)) (.node (.leaf
      certificateQuadLayers1Mask134) (.leaf
    certificateQuadLayers1Mask135)))) (.node (.node (.node (.leaf certificateQuadLayers1Mask136)
      (.leaf
    certificateQuadLayers1Mask137)) (.node (.leaf certificateQuadLayers1Mask138) (.leaf
      certificateQuadLayers1Mask139))) (.node
    (.node (.leaf certificateQuadLayers1Mask140) (.leaf certificateQuadLayers1Mask141)) (.node
      (.leaf
    certificateQuadLayers1Mask142) (.leaf certificateQuadLayers1Mask143))))) (.node (.node (.node
      (.node (.leaf
    certificateQuadLayers1Mask144) (.leaf certificateQuadLayers1Mask145)) (.node (.leaf
      certificateQuadLayers1Mask146) (.leaf
    certificateQuadLayers1Mask147))) (.node (.node (.leaf certificateQuadLayers1Mask148) (.leaf
      certificateQuadLayers1Mask149))
    (.node (.leaf certificateQuadLayers1Mask150) (.leaf certificateQuadLayers1Mask151)))) (.node
      (.node (.node (.leaf
    certificateQuadLayers1Mask152) (.leaf certificateQuadLayers1Mask153)) (.node (.leaf
      certificateQuadLayers1Mask154) (.leaf
    certificateQuadLayers1Mask155))) (.node (.node (.leaf certificateQuadLayers1Mask156) (.leaf
      certificateQuadLayers1Mask157))
    (.node (.leaf certificateQuadLayers1Mask158) (.leaf certificateQuadLayers1Mask159))))))
      (.node (.node (.node (.node
    (.node (.leaf certificateQuadLayers1Mask160) (.leaf certificateQuadLayers1Mask161)) (.node
      (.leaf
    certificateQuadLayers1Mask162) (.leaf certificateQuadLayers1Mask163))) (.node (.node (.leaf
      certificateQuadLayers1Mask164)
    (.leaf certificateQuadLayers1Mask165)) (.node (.leaf certificateQuadLayers1Mask166) (.leaf
      certificateQuadLayers1Mask167))))
    (.node (.node (.node (.leaf certificateQuadLayers1Mask168) (.leaf
      certificateQuadLayers1Mask169)) (.node (.leaf
    certificateQuadLayers1Mask170) (.leaf certificateQuadLayers1Mask171))) (.node (.node (.leaf
      certificateQuadLayers1Mask172)
    (.leaf certificateQuadLayers1Mask173)) (.node (.leaf certificateQuadLayers1Mask174) (.leaf
      certificateQuadLayers1Mask175)))))
    (.node (.node (.node (.node (.leaf certificateQuadLayers1Mask176) (.leaf
      certificateQuadLayers1Mask177)) (.node
    (.leaf certificateQuadLayers1Mask178) (.leaf certificateQuadLayers1Mask179))) (.node (.node
      (.leaf
    certificateQuadLayers1Mask180) (.leaf certificateQuadLayers1Mask181)) (.node (.leaf
      certificateQuadLayers1Mask182) (.leaf
    certificateQuadLayers1Mask183)))) (.node (.node (.node (.leaf certificateQuadLayers1Mask184)
      (.leaf
    certificateQuadLayers1Mask185)) (.node (.leaf certificateQuadLayers1Mask186) (.leaf
      certificateQuadLayers1Mask187))) (.node
    (.node (.leaf certificateQuadLayers1Mask188) (.leaf certificateQuadLayers1Mask189)) (.node
      (.leaf
    certificateQuadLayers1Mask190) (.leaf certificateQuadLayers1Mask191))))))) (.node (.node
      (.node (.node (.node (.node
    (.leaf certificateQuadLayers1Mask192) (.leaf certificateQuadLayers1Mask193)) (.node (.leaf
      certificateQuadLayers1Mask194)
    (.leaf certificateQuadLayers1Mask195))) (.node (.node (.leaf certificateQuadLayers1Mask196)
      (.leaf
    certificateQuadLayers1Mask197)) (.node (.leaf certificateQuadLayers1Mask198) (.leaf
      certificateQuadLayers1Mask199)))) (.node
    (.node (.node (.leaf certificateQuadLayers1Mask200) (.leaf certificateQuadLayers1Mask201))
      (.node (.leaf
    certificateQuadLayers1Mask202) (.leaf certificateQuadLayers1Mask203))) (.node (.node (.leaf
      certificateQuadLayers1Mask204)
    (.leaf certificateQuadLayers1Mask205)) (.node (.leaf certificateQuadLayers1Mask206) (.leaf
      certificateQuadLayers1Mask207)))))
    (.node (.node (.node (.node (.leaf certificateQuadLayers1Mask208) (.leaf
      certificateQuadLayers1Mask209)) (.node
    (.leaf certificateQuadLayers1Mask210) (.leaf certificateQuadLayers1Mask211))) (.node (.node
      (.leaf
    certificateQuadLayers1Mask212) (.leaf certificateQuadLayers1Mask213)) (.node (.leaf
      certificateQuadLayers1Mask214) (.leaf
    certificateQuadLayers1Mask215)))) (.node (.node (.node (.leaf certificateQuadLayers1Mask216)
      (.leaf
    certificateQuadLayers1Mask217)) (.node (.leaf certificateQuadLayers1Mask218) (.leaf
      certificateQuadLayers1Mask219))) (.node
    (.node (.leaf certificateQuadLayers1Mask220) (.leaf certificateQuadLayers1Mask221)) (.node
      (.leaf
    certificateQuadLayers1Mask222) (.leaf certificateQuadLayers1Mask223)))))) (.node (.node
      (.node (.node (.node (.leaf
    certificateQuadLayers1Mask224) (.leaf certificateQuadLayers1Mask225)) (.node (.leaf
      certificateQuadLayers1Mask226) (.leaf
    certificateQuadLayers1Mask227))) (.node (.node (.leaf certificateQuadLayers1Mask228) (.leaf
      certificateQuadLayers1Mask229))
    (.node (.leaf certificateQuadLayers1Mask230) (.leaf certificateQuadLayers1Mask231)))) (.node
      (.node (.node (.leaf
    certificateQuadLayers1Mask232) (.leaf certificateQuadLayers1Mask233)) (.node (.leaf
      certificateQuadLayers1Mask234) (.leaf
    certificateQuadLayers1Mask235))) (.node (.node (.leaf certificateQuadLayers1Mask236) (.leaf
      certificateQuadLayers1Mask237))
    (.node (.leaf certificateQuadLayers1Mask238) (.leaf certificateQuadLayers1Mask239))))) (.node
      (.node (.node (.node
    (.leaf certificateQuadLayers1Mask240) (.leaf certificateQuadLayers1Mask241)) (.node (.leaf
      certificateQuadLayers1Mask242)
    (.leaf certificateQuadLayers1Mask243))) (.node (.node (.leaf certificateQuadLayers1Mask244)
      (.leaf
    certificateQuadLayers1Mask245)) (.node (.leaf certificateQuadLayers1Mask246) (.leaf
      certificateQuadLayers1Mask247)))) (.node
    (.node (.node (.leaf certificateQuadLayers1Mask248) (.leaf certificateQuadLayers1Mask249))
      (.node (.leaf
    certificateQuadLayers1Mask250) (.leaf certificateQuadLayers1Mask251))) (.node (.node (.leaf
      certificateQuadLayers1Mask252)
    (.leaf certificateQuadLayers1Mask253)) (.node (.leaf certificateQuadLayers1Mask254) (.leaf
    certificateQuadLayers1Mask255))))))))) (.node (.node (.node (.node (.node (.node (.node
      (.node (.leaf
    certificateQuadLayers1Mask256) (.leaf certificateQuadLayers1Mask257)) (.node (.leaf
      certificateQuadLayers1Mask258) (.leaf
    certificateQuadLayers1Mask259))) (.node (.node (.leaf certificateQuadLayers1Mask260) (.leaf
      certificateQuadLayers1Mask261))
    (.node (.leaf certificateQuadLayers1Mask262) (.leaf certificateQuadLayers1Mask263)))) (.node
      (.node (.node (.leaf
    certificateQuadLayers1Mask264) (.leaf certificateQuadLayers1Mask265)) (.node (.leaf
      certificateQuadLayers1Mask266) (.leaf
    certificateQuadLayers1Mask267))) (.node (.node (.leaf certificateQuadLayers1Mask268) (.leaf
      certificateQuadLayers1Mask269))
    (.node (.leaf certificateQuadLayers1Mask270) (.leaf certificateQuadLayers1Mask271))))) (.node
      (.node (.node (.node
    (.leaf certificateQuadLayers1Mask272) (.leaf certificateQuadLayers1Mask273)) (.node (.leaf
      certificateQuadLayers1Mask274)
    (.leaf certificateQuadLayers1Mask275))) (.node (.node (.leaf certificateQuadLayers1Mask276)
      (.leaf
    certificateQuadLayers1Mask277)) (.node (.leaf certificateQuadLayers1Mask278) (.leaf
      certificateQuadLayers1Mask279)))) (.node
    (.node (.node (.leaf certificateQuadLayers1Mask280) (.leaf certificateQuadLayers1Mask281))
      (.node (.leaf
    certificateQuadLayers1Mask282) (.leaf certificateQuadLayers1Mask283))) (.node (.node (.leaf
      certificateQuadLayers1Mask284)
    (.leaf certificateQuadLayers1Mask285)) (.node (.leaf certificateQuadLayers1Mask286) (.leaf
      certificateQuadLayers1Mask287))))))
    (.leaf 0)) (.leaf 0)) (.leaf 0)))

end Sun273568.Quad.Prune1
