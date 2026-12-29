/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadPruneLiteDefs
public import LeanPool.SunFourSquareCubic.A273568QuadLayers5Masks
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Layers5 -/

@[expose] public section

namespace Sun273568.Quad.Prune5
open Sun273568.Quad Sun273568.Quad.Lite

/-- Four-prime pruning layer `L0` for the quad layers5layer0 case. -/
noncomputable def L0 : QuadLayer :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
    certificateQuadLayers5Mask0) (.leaf
    certificateQuadLayers5Mask1)) (.node (.leaf certificateQuadLayers5Mask2) (.leaf
      certificateQuadLayers5Mask3))) (.node (.node
    (.leaf certificateQuadLayers5Mask4) (.leaf certificateQuadLayers5Mask5)) (.node (.leaf
      certificateQuadLayers5Mask6) (.leaf
    certificateQuadLayers5Mask7)))) (.node (.node (.node (.leaf certificateQuadLayers5Mask8)
      (.leaf certificateQuadLayers5Mask9))
    (.node (.leaf certificateQuadLayers5Mask10) (.leaf certificateQuadLayers5Mask11))) (.node
      (.node (.leaf
    certificateQuadLayers5Mask12) (.leaf certificateQuadLayers5Mask13)) (.node (.leaf
      certificateQuadLayers5Mask14) (.leaf
    certificateQuadLayers5Mask15))))) (.node (.node (.node (.node (.leaf
      certificateQuadLayers5Mask16) (.leaf
    certificateQuadLayers5Mask17)) (.node (.leaf certificateQuadLayers5Mask18) (.leaf
      certificateQuadLayers5Mask19))) (.node (.node
    (.leaf certificateQuadLayers5Mask20) (.leaf certificateQuadLayers5Mask21)) (.node (.leaf
      certificateQuadLayers5Mask22) (.leaf
    certificateQuadLayers5Mask23)))) (.node (.node (.node (.leaf certificateQuadLayers5Mask24)
      (.leaf
    certificateQuadLayers5Mask25)) (.node (.leaf certificateQuadLayers5Mask26) (.leaf
      certificateQuadLayers5Mask27))) (.node (.node
    (.leaf certificateQuadLayers5Mask28) (.leaf certificateQuadLayers5Mask29)) (.node (.leaf
      certificateQuadLayers5Mask30) (.leaf
    certificateQuadLayers5Mask31)))))) (.node (.node (.node (.node (.node (.leaf
      certificateQuadLayers5Mask32) (.leaf
    certificateQuadLayers5Mask33)) (.node (.leaf certificateQuadLayers5Mask34) (.leaf
      certificateQuadLayers5Mask35))) (.node (.node
    (.leaf certificateQuadLayers5Mask36) (.leaf certificateQuadLayers5Mask37)) (.node (.leaf
      certificateQuadLayers5Mask38) (.leaf
    certificateQuadLayers5Mask39)))) (.node (.node (.node (.leaf certificateQuadLayers5Mask40)
      (.leaf
    certificateQuadLayers5Mask41)) (.node (.leaf certificateQuadLayers5Mask42) (.leaf
      certificateQuadLayers5Mask43))) (.node (.node
    (.leaf certificateQuadLayers5Mask44) (.leaf certificateQuadLayers5Mask45)) (.node (.leaf
      certificateQuadLayers5Mask46) (.leaf
    certificateQuadLayers5Mask47))))) (.node (.node (.node (.node (.leaf
      certificateQuadLayers5Mask48) (.leaf
    certificateQuadLayers5Mask49)) (.node (.leaf certificateQuadLayers5Mask50) (.leaf
      certificateQuadLayers5Mask51))) (.node (.node
    (.leaf certificateQuadLayers5Mask52) (.leaf certificateQuadLayers5Mask53)) (.node (.leaf
      certificateQuadLayers5Mask54) (.leaf
    certificateQuadLayers5Mask55)))) (.node (.node (.node (.leaf certificateQuadLayers5Mask56)
      (.leaf
    certificateQuadLayers5Mask57)) (.node (.leaf certificateQuadLayers5Mask58) (.leaf
      certificateQuadLayers5Mask59))) (.node (.node
    (.leaf certificateQuadLayers5Mask60) (.leaf certificateQuadLayers5Mask61)) (.node (.leaf
      certificateQuadLayers5Mask62) (.leaf
    certificateQuadLayers5Mask63))))))) (.node (.node (.node (.node (.node (.node (.leaf
      certificateQuadLayers5Mask64)
    (.leaf certificateQuadLayers5Mask65)) (.node (.leaf certificateQuadLayers5Mask66) (.leaf
      certificateQuadLayers5Mask67))) (.node
    (.node (.leaf certificateQuadLayers5Mask68) (.leaf certificateQuadLayers5Mask69)) (.node
      (.leaf certificateQuadLayers5Mask70)
    (.leaf certificateQuadLayers5Mask71)))) (.node (.node (.node (.leaf
      certificateQuadLayers5Mask72) (.leaf
    certificateQuadLayers5Mask73)) (.node (.leaf certificateQuadLayers5Mask74) (.leaf
      certificateQuadLayers5Mask75))) (.node (.node
    (.leaf certificateQuadLayers5Mask76) (.leaf certificateQuadLayers5Mask77)) (.node (.leaf
      certificateQuadLayers5Mask78) (.leaf
    certificateQuadLayers5Mask79))))) (.node (.node (.node (.node (.leaf
      certificateQuadLayers5Mask80) (.leaf
    certificateQuadLayers5Mask81)) (.node (.leaf certificateQuadLayers5Mask82) (.leaf
      certificateQuadLayers5Mask83))) (.node (.node
    (.leaf certificateQuadLayers5Mask84) (.leaf certificateQuadLayers5Mask85)) (.node (.leaf
      certificateQuadLayers5Mask86) (.leaf
    certificateQuadLayers5Mask87)))) (.node (.node (.node (.leaf certificateQuadLayers5Mask88)
      (.leaf
    certificateQuadLayers5Mask89)) (.node (.leaf certificateQuadLayers5Mask90) (.leaf
      certificateQuadLayers5Mask91))) (.node (.node
    (.leaf certificateQuadLayers5Mask92) (.leaf certificateQuadLayers5Mask93)) (.node (.leaf
      certificateQuadLayers5Mask94) (.leaf
    certificateQuadLayers5Mask95)))))) (.node (.node (.node (.node (.node (.leaf
      certificateQuadLayers5Mask96) (.leaf
    certificateQuadLayers5Mask97)) (.node (.leaf certificateQuadLayers5Mask98) (.leaf
      certificateQuadLayers5Mask99))) (.node (.node
    (.leaf certificateQuadLayers5Mask100) (.leaf certificateQuadLayers5Mask101)) (.node (.leaf
      certificateQuadLayers5Mask102)
    (.leaf certificateQuadLayers5Mask103)))) (.node (.node (.node (.leaf
      certificateQuadLayers5Mask104) (.leaf
    certificateQuadLayers5Mask105)) (.node (.leaf certificateQuadLayers5Mask106) (.leaf
      certificateQuadLayers5Mask107))) (.node
    (.node (.leaf certificateQuadLayers5Mask108) (.leaf certificateQuadLayers5Mask109)) (.node
      (.leaf
    certificateQuadLayers5Mask110) (.leaf certificateQuadLayers5Mask111))))) (.node (.node (.node
      (.node (.leaf
    certificateQuadLayers5Mask112) (.leaf certificateQuadLayers5Mask113)) (.node (.leaf
      certificateQuadLayers5Mask114) (.leaf
    certificateQuadLayers5Mask115))) (.node (.node (.leaf certificateQuadLayers5Mask116) (.leaf
      certificateQuadLayers5Mask117))
    (.node (.leaf certificateQuadLayers5Mask118) (.leaf certificateQuadLayers5Mask119)))) (.node
      (.node (.node (.leaf
    certificateQuadLayers5Mask120) (.leaf certificateQuadLayers5Mask121)) (.node (.leaf
      certificateQuadLayers5Mask122) (.leaf
    certificateQuadLayers5Mask123))) (.node (.node (.leaf certificateQuadLayers5Mask124) (.leaf
      certificateQuadLayers5Mask125))
    (.node (.leaf certificateQuadLayers5Mask126) (.leaf certificateQuadLayers5Mask127))))))))
      (.node (.node (.node
    (.node (.node (.node (.node (.leaf certificateQuadLayers5Mask128) (.leaf
      certificateQuadLayers5Mask129)) (.node
    (.leaf certificateQuadLayers5Mask130) (.leaf certificateQuadLayers5Mask131))) (.node (.node
      (.leaf
    certificateQuadLayers5Mask132) (.leaf certificateQuadLayers5Mask133)) (.node (.leaf
      certificateQuadLayers5Mask134) (.leaf
    certificateQuadLayers5Mask135)))) (.node (.node (.node (.leaf certificateQuadLayers5Mask136)
      (.leaf
    certificateQuadLayers5Mask137)) (.node (.leaf certificateQuadLayers5Mask138) (.leaf
      certificateQuadLayers5Mask139))) (.node
    (.node (.leaf certificateQuadLayers5Mask140) (.leaf certificateQuadLayers5Mask141)) (.node
      (.leaf
    certificateQuadLayers5Mask142) (.leaf certificateQuadLayers5Mask143))))) (.node (.node (.node
      (.node (.leaf
    certificateQuadLayers5Mask144) (.leaf certificateQuadLayers5Mask145)) (.node (.leaf
      certificateQuadLayers5Mask146) (.leaf
    certificateQuadLayers5Mask147))) (.node (.node (.leaf certificateQuadLayers5Mask148) (.leaf
      certificateQuadLayers5Mask149))
    (.node (.leaf certificateQuadLayers5Mask150) (.leaf certificateQuadLayers5Mask151)))) (.node
      (.node (.node (.leaf
    certificateQuadLayers5Mask152) (.leaf certificateQuadLayers5Mask153)) (.node (.leaf
      certificateQuadLayers5Mask154) (.leaf
    certificateQuadLayers5Mask155))) (.node (.node (.leaf certificateQuadLayers5Mask156) (.leaf
      certificateQuadLayers5Mask157))
    (.node (.leaf certificateQuadLayers5Mask158) (.leaf certificateQuadLayers5Mask159))))))
      (.node (.node (.node (.node
    (.node (.leaf certificateQuadLayers5Mask160) (.leaf certificateQuadLayers5Mask161)) (.node
      (.leaf
    certificateQuadLayers5Mask162) (.leaf certificateQuadLayers5Mask163))) (.node (.node (.leaf
      certificateQuadLayers5Mask164)
    (.leaf certificateQuadLayers5Mask165)) (.node (.leaf certificateQuadLayers5Mask166) (.leaf
      certificateQuadLayers5Mask167))))
    (.node (.node (.node (.leaf certificateQuadLayers5Mask168) (.leaf
      certificateQuadLayers5Mask169)) (.node (.leaf
    certificateQuadLayers5Mask170) (.leaf certificateQuadLayers5Mask171))) (.node (.node (.leaf
      certificateQuadLayers5Mask172)
    (.leaf certificateQuadLayers5Mask173)) (.node (.leaf certificateQuadLayers5Mask174) (.leaf
      certificateQuadLayers5Mask175)))))
    (.node (.node (.node (.node (.leaf certificateQuadLayers5Mask176) (.leaf
      certificateQuadLayers5Mask177)) (.node
    (.leaf certificateQuadLayers5Mask178) (.leaf certificateQuadLayers5Mask179))) (.node (.node
      (.leaf
    certificateQuadLayers5Mask180) (.leaf certificateQuadLayers5Mask181)) (.node (.leaf
      certificateQuadLayers5Mask182) (.leaf
    certificateQuadLayers5Mask183)))) (.node (.node (.node (.leaf certificateQuadLayers5Mask184)
      (.leaf
    certificateQuadLayers5Mask185)) (.node (.leaf certificateQuadLayers5Mask186) (.leaf
      certificateQuadLayers5Mask187))) (.node
    (.node (.leaf certificateQuadLayers5Mask188) (.leaf certificateQuadLayers5Mask189)) (.node
      (.leaf
    certificateQuadLayers5Mask190) (.leaf certificateQuadLayers5Mask191))))))) (.node (.node
      (.node (.node (.node (.node
    (.leaf certificateQuadLayers5Mask192) (.leaf certificateQuadLayers5Mask193)) (.node (.leaf
      certificateQuadLayers5Mask194)
    (.leaf certificateQuadLayers5Mask195))) (.node (.node (.leaf certificateQuadLayers5Mask196)
      (.leaf
    certificateQuadLayers5Mask197)) (.node (.leaf certificateQuadLayers5Mask198) (.leaf
      certificateQuadLayers5Mask199)))) (.node
    (.node (.node (.leaf certificateQuadLayers5Mask200) (.leaf certificateQuadLayers5Mask201))
      (.node (.leaf
    certificateQuadLayers5Mask202) (.leaf certificateQuadLayers5Mask203))) (.node (.node (.leaf
      certificateQuadLayers5Mask204)
    (.leaf certificateQuadLayers5Mask205)) (.node (.leaf certificateQuadLayers5Mask206) (.leaf
      certificateQuadLayers5Mask207)))))
    (.node (.node (.node (.node (.leaf certificateQuadLayers5Mask208) (.leaf
      certificateQuadLayers5Mask209)) (.node
    (.leaf certificateQuadLayers5Mask210) (.leaf certificateQuadLayers5Mask211))) (.node (.node
      (.leaf
    certificateQuadLayers5Mask212) (.leaf certificateQuadLayers5Mask213)) (.node (.leaf
      certificateQuadLayers5Mask214) (.leaf
    certificateQuadLayers5Mask215)))) (.node (.node (.node (.leaf certificateQuadLayers5Mask216)
      (.leaf
    certificateQuadLayers5Mask217)) (.node (.leaf certificateQuadLayers5Mask218) (.leaf
      certificateQuadLayers5Mask219))) (.node
    (.node (.leaf certificateQuadLayers5Mask220) (.leaf certificateQuadLayers5Mask221)) (.node
      (.leaf
    certificateQuadLayers5Mask222) (.leaf certificateQuadLayers5Mask223)))))) (.node (.node
      (.node (.node (.node (.leaf
    certificateQuadLayers5Mask224) (.leaf certificateQuadLayers5Mask225)) (.node (.leaf
      certificateQuadLayers5Mask226) (.leaf
    certificateQuadLayers5Mask227))) (.node (.node (.leaf certificateQuadLayers5Mask228) (.leaf
      certificateQuadLayers5Mask229))
    (.node (.leaf certificateQuadLayers5Mask230) (.leaf certificateQuadLayers5Mask231)))) (.node
      (.node (.node (.leaf
    certificateQuadLayers5Mask232) (.leaf certificateQuadLayers5Mask233)) (.node (.leaf
      certificateQuadLayers5Mask234) (.leaf
    certificateQuadLayers5Mask235))) (.node (.node (.leaf certificateQuadLayers5Mask236) (.leaf
      certificateQuadLayers5Mask237))
    (.node (.leaf certificateQuadLayers5Mask238) (.leaf certificateQuadLayers5Mask239))))) (.node
      (.node (.node (.node
    (.leaf certificateQuadLayers5Mask240) (.leaf certificateQuadLayers5Mask241)) (.node (.leaf
      certificateQuadLayers5Mask242)
    (.leaf certificateQuadLayers5Mask243))) (.node (.node (.leaf certificateQuadLayers5Mask244)
      (.leaf
    certificateQuadLayers5Mask245)) (.node (.leaf certificateQuadLayers5Mask246) (.leaf
      certificateQuadLayers5Mask247)))) (.node
    (.node (.node (.leaf certificateQuadLayers5Mask248) (.leaf certificateQuadLayers5Mask249))
      (.node (.leaf
    certificateQuadLayers5Mask250) (.leaf certificateQuadLayers5Mask251))) (.node (.node (.leaf
      certificateQuadLayers5Mask252)
    (.leaf certificateQuadLayers5Mask253)) (.node (.leaf certificateQuadLayers5Mask254) (.leaf
    certificateQuadLayers5Mask255))))))))) (.node (.node (.node (.node (.node (.node (.node
      (.node (.leaf
    certificateQuadLayers5Mask256) (.leaf certificateQuadLayers5Mask257)) (.node (.leaf
      certificateQuadLayers5Mask258) (.leaf
    certificateQuadLayers5Mask259))) (.node (.node (.leaf certificateQuadLayers5Mask260) (.leaf
      certificateQuadLayers5Mask261))
    (.node (.leaf certificateQuadLayers5Mask262) (.leaf certificateQuadLayers5Mask263)))) (.node
      (.node (.node (.leaf
    certificateQuadLayers5Mask264) (.leaf certificateQuadLayers5Mask265)) (.node (.leaf
      certificateQuadLayers5Mask266) (.leaf
    certificateQuadLayers5Mask267))) (.node (.node (.leaf certificateQuadLayers5Mask268) (.leaf
      certificateQuadLayers5Mask269))
    (.node (.leaf certificateQuadLayers5Mask270) (.leaf certificateQuadLayers5Mask271))))) (.node
      (.node (.node (.node
    (.leaf certificateQuadLayers5Mask272) (.leaf certificateQuadLayers5Mask273)) (.node (.leaf
      certificateQuadLayers5Mask274)
    (.leaf certificateQuadLayers5Mask275))) (.node (.node (.leaf certificateQuadLayers5Mask276)
      (.leaf
    certificateQuadLayers5Mask277)) (.node (.leaf certificateQuadLayers5Mask278) (.leaf
      certificateQuadLayers5Mask279)))) (.node
    (.node (.node (.leaf certificateQuadLayers5Mask280) (.leaf certificateQuadLayers5Mask281))
      (.node (.leaf
    certificateQuadLayers5Mask282) (.leaf certificateQuadLayers5Mask283))) (.node (.node (.leaf
      certificateQuadLayers5Mask284)
    (.leaf certificateQuadLayers5Mask285)) (.node (.leaf certificateQuadLayers5Mask286) (.leaf
      certificateQuadLayers5Mask287))))))
    (.leaf 0)) (.leaf 0)) (.leaf 0)))

end Sun273568.Quad.Prune5
