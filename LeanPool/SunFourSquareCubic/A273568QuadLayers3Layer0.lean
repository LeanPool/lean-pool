/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadPruneLiteDefs
public import LeanPool.SunFourSquareCubic.A273568QuadLayers3Masks
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Layers3 -/

@[expose] public section

namespace Sun273568.Quad.Prune3
open Sun273568.Quad Sun273568.Quad.Lite

/-- Four-prime pruning layer `L0` for the quad layers3layer0 case. -/
noncomputable def L0 : QuadLayer :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
    certificateQuadLayers3Mask0) (.leaf
    certificateQuadLayers3Mask1)) (.node (.leaf certificateQuadLayers3Mask2) (.leaf
      certificateQuadLayers3Mask3))) (.node (.node
    (.leaf certificateQuadLayers3Mask4) (.leaf certificateQuadLayers3Mask5)) (.node (.leaf
      certificateQuadLayers3Mask6) (.leaf
    certificateQuadLayers3Mask7)))) (.node (.node (.node (.leaf certificateQuadLayers3Mask8)
      (.leaf certificateQuadLayers3Mask9))
    (.node (.leaf certificateQuadLayers3Mask10) (.leaf certificateQuadLayers3Mask11))) (.node
      (.node (.leaf
    certificateQuadLayers3Mask12) (.leaf certificateQuadLayers3Mask13)) (.node (.leaf
      certificateQuadLayers3Mask14) (.leaf
    certificateQuadLayers3Mask15))))) (.node (.node (.node (.node (.leaf
      certificateQuadLayers3Mask16) (.leaf
    certificateQuadLayers3Mask17)) (.node (.leaf certificateQuadLayers3Mask18) (.leaf
      certificateQuadLayers3Mask19))) (.node (.node
    (.leaf certificateQuadLayers3Mask20) (.leaf certificateQuadLayers3Mask21)) (.node (.leaf
      certificateQuadLayers3Mask22) (.leaf
    certificateQuadLayers3Mask23)))) (.node (.node (.node (.leaf certificateQuadLayers3Mask24)
      (.leaf
    certificateQuadLayers3Mask25)) (.node (.leaf certificateQuadLayers3Mask26) (.leaf
      certificateQuadLayers3Mask27))) (.node (.node
    (.leaf certificateQuadLayers3Mask28) (.leaf certificateQuadLayers3Mask29)) (.node (.leaf
      certificateQuadLayers3Mask30) (.leaf
    certificateQuadLayers3Mask31)))))) (.node (.node (.node (.node (.node (.leaf
      certificateQuadLayers3Mask32) (.leaf
    certificateQuadLayers3Mask33)) (.node (.leaf certificateQuadLayers3Mask34) (.leaf
      certificateQuadLayers3Mask35))) (.node (.node
    (.leaf certificateQuadLayers3Mask36) (.leaf certificateQuadLayers3Mask37)) (.node (.leaf
      certificateQuadLayers3Mask38) (.leaf
    certificateQuadLayers3Mask39)))) (.node (.node (.node (.leaf certificateQuadLayers3Mask40)
      (.leaf
    certificateQuadLayers3Mask41)) (.node (.leaf certificateQuadLayers3Mask42) (.leaf
      certificateQuadLayers3Mask43))) (.node (.node
    (.leaf certificateQuadLayers3Mask44) (.leaf certificateQuadLayers3Mask45)) (.node (.leaf
      certificateQuadLayers3Mask46) (.leaf
    certificateQuadLayers3Mask47))))) (.node (.node (.node (.node (.leaf
      certificateQuadLayers3Mask48) (.leaf
    certificateQuadLayers3Mask49)) (.node (.leaf certificateQuadLayers3Mask50) (.leaf
      certificateQuadLayers3Mask51))) (.node (.node
    (.leaf certificateQuadLayers3Mask52) (.leaf certificateQuadLayers3Mask53)) (.node (.leaf
      certificateQuadLayers3Mask54) (.leaf
    certificateQuadLayers3Mask55)))) (.node (.node (.node (.leaf certificateQuadLayers3Mask56)
      (.leaf
    certificateQuadLayers3Mask57)) (.node (.leaf certificateQuadLayers3Mask58) (.leaf
      certificateQuadLayers3Mask59))) (.node (.node
    (.leaf certificateQuadLayers3Mask60) (.leaf certificateQuadLayers3Mask61)) (.node (.leaf
      certificateQuadLayers3Mask62) (.leaf
    certificateQuadLayers3Mask63))))))) (.node (.node (.node (.node (.node (.node (.leaf
      certificateQuadLayers3Mask64)
    (.leaf certificateQuadLayers3Mask65)) (.node (.leaf certificateQuadLayers3Mask66) (.leaf
      certificateQuadLayers3Mask67))) (.node
    (.node (.leaf certificateQuadLayers3Mask68) (.leaf certificateQuadLayers3Mask69)) (.node
      (.leaf certificateQuadLayers3Mask70)
    (.leaf certificateQuadLayers3Mask71)))) (.node (.node (.node (.leaf
      certificateQuadLayers3Mask72) (.leaf
    certificateQuadLayers3Mask73)) (.node (.leaf certificateQuadLayers3Mask74) (.leaf
      certificateQuadLayers3Mask75))) (.node (.node
    (.leaf certificateQuadLayers3Mask76) (.leaf certificateQuadLayers3Mask77)) (.node (.leaf
      certificateQuadLayers3Mask78) (.leaf
    certificateQuadLayers3Mask79))))) (.node (.node (.node (.node (.leaf
      certificateQuadLayers3Mask80) (.leaf
    certificateQuadLayers3Mask81)) (.node (.leaf certificateQuadLayers3Mask82) (.leaf
      certificateQuadLayers3Mask83))) (.node (.node
    (.leaf certificateQuadLayers3Mask84) (.leaf certificateQuadLayers3Mask85)) (.node (.leaf
      certificateQuadLayers3Mask86) (.leaf
    certificateQuadLayers3Mask87)))) (.node (.node (.node (.leaf certificateQuadLayers3Mask88)
      (.leaf
    certificateQuadLayers3Mask89)) (.node (.leaf certificateQuadLayers3Mask90) (.leaf
      certificateQuadLayers3Mask91))) (.node (.node
    (.leaf certificateQuadLayers3Mask92) (.leaf certificateQuadLayers3Mask93)) (.node (.leaf
      certificateQuadLayers3Mask94) (.leaf
    certificateQuadLayers3Mask95)))))) (.node (.node (.node (.node (.node (.leaf
      certificateQuadLayers3Mask96) (.leaf
    certificateQuadLayers3Mask97)) (.node (.leaf certificateQuadLayers3Mask98) (.leaf
      certificateQuadLayers3Mask99))) (.node (.node
    (.leaf certificateQuadLayers3Mask100) (.leaf certificateQuadLayers3Mask101)) (.node (.leaf
      certificateQuadLayers3Mask102)
    (.leaf certificateQuadLayers3Mask103)))) (.node (.node (.node (.leaf
      certificateQuadLayers3Mask104) (.leaf
    certificateQuadLayers3Mask105)) (.node (.leaf certificateQuadLayers3Mask106) (.leaf
      certificateQuadLayers3Mask107))) (.node
    (.node (.leaf certificateQuadLayers3Mask108) (.leaf certificateQuadLayers3Mask109)) (.node
      (.leaf
    certificateQuadLayers3Mask110) (.leaf certificateQuadLayers3Mask111))))) (.node (.node (.node
      (.node (.leaf
    certificateQuadLayers3Mask112) (.leaf certificateQuadLayers3Mask113)) (.node (.leaf
      certificateQuadLayers3Mask114) (.leaf
    certificateQuadLayers3Mask115))) (.node (.node (.leaf certificateQuadLayers3Mask116) (.leaf
      certificateQuadLayers3Mask117))
    (.node (.leaf certificateQuadLayers3Mask118) (.leaf certificateQuadLayers3Mask119)))) (.node
      (.node (.node (.leaf
    certificateQuadLayers3Mask120) (.leaf certificateQuadLayers3Mask121)) (.node (.leaf
      certificateQuadLayers3Mask122) (.leaf
    certificateQuadLayers3Mask123))) (.node (.node (.leaf certificateQuadLayers3Mask124) (.leaf
      certificateQuadLayers3Mask125))
    (.node (.leaf certificateQuadLayers3Mask126) (.leaf certificateQuadLayers3Mask127))))))))
      (.node (.node (.node
    (.node (.node (.node (.node (.leaf certificateQuadLayers3Mask128) (.leaf
      certificateQuadLayers3Mask129)) (.node
    (.leaf certificateQuadLayers3Mask130) (.leaf certificateQuadLayers3Mask131))) (.node (.node
      (.leaf
    certificateQuadLayers3Mask132) (.leaf certificateQuadLayers3Mask133)) (.node (.leaf
      certificateQuadLayers3Mask134) (.leaf
    certificateQuadLayers3Mask135)))) (.node (.node (.node (.leaf certificateQuadLayers3Mask136)
      (.leaf
    certificateQuadLayers3Mask137)) (.node (.leaf certificateQuadLayers3Mask138) (.leaf
      certificateQuadLayers3Mask139))) (.node
    (.node (.leaf certificateQuadLayers3Mask140) (.leaf certificateQuadLayers3Mask141)) (.node
      (.leaf
    certificateQuadLayers3Mask142) (.leaf certificateQuadLayers3Mask143))))) (.node (.node (.node
      (.node (.leaf
    certificateQuadLayers3Mask144) (.leaf certificateQuadLayers3Mask145)) (.node (.leaf
      certificateQuadLayers3Mask146) (.leaf
    certificateQuadLayers3Mask147))) (.node (.node (.leaf certificateQuadLayers3Mask148) (.leaf
      certificateQuadLayers3Mask149))
    (.node (.leaf certificateQuadLayers3Mask150) (.leaf certificateQuadLayers3Mask151)))) (.node
      (.node (.node (.leaf
    certificateQuadLayers3Mask152) (.leaf certificateQuadLayers3Mask153)) (.node (.leaf
      certificateQuadLayers3Mask154) (.leaf
    certificateQuadLayers3Mask155))) (.node (.node (.leaf certificateQuadLayers3Mask156) (.leaf
      certificateQuadLayers3Mask157))
    (.node (.leaf certificateQuadLayers3Mask158) (.leaf certificateQuadLayers3Mask159))))))
      (.node (.node (.node (.node
    (.node (.leaf certificateQuadLayers3Mask160) (.leaf certificateQuadLayers3Mask161)) (.node
      (.leaf
    certificateQuadLayers3Mask162) (.leaf certificateQuadLayers3Mask163))) (.node (.node (.leaf
      certificateQuadLayers3Mask164)
    (.leaf certificateQuadLayers3Mask165)) (.node (.leaf certificateQuadLayers3Mask166) (.leaf
      certificateQuadLayers3Mask167))))
    (.node (.node (.node (.leaf certificateQuadLayers3Mask168) (.leaf
      certificateQuadLayers3Mask169)) (.node (.leaf
    certificateQuadLayers3Mask170) (.leaf certificateQuadLayers3Mask171))) (.node (.node (.leaf
      certificateQuadLayers3Mask172)
    (.leaf certificateQuadLayers3Mask173)) (.node (.leaf certificateQuadLayers3Mask174) (.leaf
      certificateQuadLayers3Mask175)))))
    (.node (.node (.node (.node (.leaf certificateQuadLayers3Mask176) (.leaf
      certificateQuadLayers3Mask177)) (.node
    (.leaf certificateQuadLayers3Mask178) (.leaf certificateQuadLayers3Mask179))) (.node (.node
      (.leaf
    certificateQuadLayers3Mask180) (.leaf certificateQuadLayers3Mask181)) (.node (.leaf
      certificateQuadLayers3Mask182) (.leaf
    certificateQuadLayers3Mask183)))) (.node (.node (.node (.leaf certificateQuadLayers3Mask184)
      (.leaf
    certificateQuadLayers3Mask185)) (.node (.leaf certificateQuadLayers3Mask186) (.leaf
      certificateQuadLayers3Mask187))) (.node
    (.node (.leaf certificateQuadLayers3Mask188) (.leaf certificateQuadLayers3Mask189)) (.node
      (.leaf
    certificateQuadLayers3Mask190) (.leaf certificateQuadLayers3Mask191))))))) (.node (.node
      (.node (.node (.node (.node
    (.leaf certificateQuadLayers3Mask192) (.leaf certificateQuadLayers3Mask193)) (.node (.leaf
      certificateQuadLayers3Mask194)
    (.leaf certificateQuadLayers3Mask195))) (.node (.node (.leaf certificateQuadLayers3Mask196)
      (.leaf
    certificateQuadLayers3Mask197)) (.node (.leaf certificateQuadLayers3Mask198) (.leaf
      certificateQuadLayers3Mask199)))) (.node
    (.node (.node (.leaf certificateQuadLayers3Mask200) (.leaf certificateQuadLayers3Mask201))
      (.node (.leaf
    certificateQuadLayers3Mask202) (.leaf certificateQuadLayers3Mask203))) (.node (.node (.leaf
      certificateQuadLayers3Mask204)
    (.leaf certificateQuadLayers3Mask205)) (.node (.leaf certificateQuadLayers3Mask206) (.leaf
      certificateQuadLayers3Mask207)))))
    (.node (.node (.node (.node (.leaf certificateQuadLayers3Mask208) (.leaf
      certificateQuadLayers3Mask209)) (.node
    (.leaf certificateQuadLayers3Mask210) (.leaf certificateQuadLayers3Mask211))) (.node (.node
      (.leaf
    certificateQuadLayers3Mask212) (.leaf certificateQuadLayers3Mask213)) (.node (.leaf
      certificateQuadLayers3Mask214) (.leaf
    certificateQuadLayers3Mask215)))) (.node (.node (.node (.leaf certificateQuadLayers3Mask216)
      (.leaf
    certificateQuadLayers3Mask217)) (.node (.leaf certificateQuadLayers3Mask218) (.leaf
      certificateQuadLayers3Mask219))) (.node
    (.node (.leaf certificateQuadLayers3Mask220) (.leaf certificateQuadLayers3Mask221)) (.node
      (.leaf
    certificateQuadLayers3Mask222) (.leaf certificateQuadLayers3Mask223)))))) (.node (.node
      (.node (.node (.node (.leaf
    certificateQuadLayers3Mask224) (.leaf certificateQuadLayers3Mask225)) (.node (.leaf
      certificateQuadLayers3Mask226) (.leaf
    certificateQuadLayers3Mask227))) (.node (.node (.leaf certificateQuadLayers3Mask228) (.leaf
      certificateQuadLayers3Mask229))
    (.node (.leaf certificateQuadLayers3Mask230) (.leaf certificateQuadLayers3Mask231)))) (.node
      (.node (.node (.leaf
    certificateQuadLayers3Mask232) (.leaf certificateQuadLayers3Mask233)) (.node (.leaf
      certificateQuadLayers3Mask234) (.leaf
    certificateQuadLayers3Mask235))) (.node (.node (.leaf certificateQuadLayers3Mask236) (.leaf
      certificateQuadLayers3Mask237))
    (.node (.leaf certificateQuadLayers3Mask238) (.leaf certificateQuadLayers3Mask239))))) (.node
      (.node (.node (.node
    (.leaf certificateQuadLayers3Mask240) (.leaf certificateQuadLayers3Mask241)) (.node (.leaf
      certificateQuadLayers3Mask242)
    (.leaf certificateQuadLayers3Mask243))) (.node (.node (.leaf certificateQuadLayers3Mask244)
      (.leaf
    certificateQuadLayers3Mask245)) (.node (.leaf certificateQuadLayers3Mask246) (.leaf
      certificateQuadLayers3Mask247)))) (.node
    (.node (.node (.leaf certificateQuadLayers3Mask248) (.leaf certificateQuadLayers3Mask249))
      (.node (.leaf
    certificateQuadLayers3Mask250) (.leaf certificateQuadLayers3Mask251))) (.node (.node (.leaf
      certificateQuadLayers3Mask252)
    (.leaf certificateQuadLayers3Mask253)) (.node (.leaf certificateQuadLayers3Mask254) (.leaf
    certificateQuadLayers3Mask255))))))))) (.node (.node (.node (.node (.node (.node (.node
      (.node (.leaf
    certificateQuadLayers3Mask256) (.leaf certificateQuadLayers3Mask257)) (.node (.leaf
      certificateQuadLayers3Mask258) (.leaf
    certificateQuadLayers3Mask259))) (.node (.node (.leaf certificateQuadLayers3Mask260) (.leaf
      certificateQuadLayers3Mask261))
    (.node (.leaf certificateQuadLayers3Mask262) (.leaf certificateQuadLayers3Mask263)))) (.node
      (.node (.node (.leaf
    certificateQuadLayers3Mask264) (.leaf certificateQuadLayers3Mask265)) (.node (.leaf
      certificateQuadLayers3Mask266) (.leaf
    certificateQuadLayers3Mask267))) (.node (.node (.leaf certificateQuadLayers3Mask268) (.leaf
      certificateQuadLayers3Mask269))
    (.node (.leaf certificateQuadLayers3Mask270) (.leaf certificateQuadLayers3Mask271))))) (.node
      (.node (.node (.node
    (.leaf certificateQuadLayers3Mask272) (.leaf certificateQuadLayers3Mask273)) (.node (.leaf
      certificateQuadLayers3Mask274)
    (.leaf certificateQuadLayers3Mask275))) (.node (.node (.leaf certificateQuadLayers3Mask276)
      (.leaf
    certificateQuadLayers3Mask277)) (.node (.leaf certificateQuadLayers3Mask278) (.leaf
      certificateQuadLayers3Mask279)))) (.node
    (.node (.node (.leaf certificateQuadLayers3Mask280) (.leaf certificateQuadLayers3Mask281))
      (.node (.leaf
    certificateQuadLayers3Mask282) (.leaf certificateQuadLayers3Mask283))) (.node (.node (.leaf
      certificateQuadLayers3Mask284)
    (.leaf certificateQuadLayers3Mask285)) (.node (.leaf certificateQuadLayers3Mask286) (.leaf
      certificateQuadLayers3Mask287))))))
    (.leaf 0)) (.leaf 0)) (.leaf 0)))

end Sun273568.Quad.Prune3
