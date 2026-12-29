/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R05Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R05Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R05.PosX
/-- Packed bitset 0 in the quad geo8r05pos x certificate. -/
noncomputable def certificateQuadGeo8R05PosXMask0 : Nat := sunMask% [
  "8ff24ffffff08ff2409ff64f8ff646dff654cff24fffff799ff350cff2faaff260fff25f8ff3428fff44cf",
  "f6419ff352eff2618ffa4fbffbd4cff6f08ffa488ffac0cff2618ff6488ffaca2fff681ff2681ff2ca0ff6",
  "4e4ff6480ff2cdfffbd91ff3584ff2fa2ff268fff25f0ff34a0fff4ccff6499ff35b6ff3690ff26ffff7ff",
  "fffffa2ff2480ff248fff2680ff2422ff3666fff6aeffbf23ff36f2ff7676ff7622ff36ffff37f2ff362ff",
  "f3fa2ff362afff7a2ff3722fff66eff7623fff6e6ffff32ff36f3ff3766ff7f33ff37aaff362fff3623ff3",
  "60fff666fffa60fff260fff26ffffee7fff770fff265fff377fff66ffffffafff270fff2f8fff36ffffffc",
  "fffee0fff262fff269fffaebfffb74fff6e0fff268ffffe0fff2e1fff37ccff6566fff754ff6545ff65f4f",
  "f656effff55ff755fff7554ff6f44ff6fe6ff674cff75c4ff7ff4fff54cff654fff6567ff6754ff65ffff7",
  "566ff6f44ff6544ff654fff67ecfffdf6ff6e66ffe7f6ff66cfffee64ff6ff6ff6644ff66ffffffd4ff764",
  "4ff6fe6ff6eeeff67f4ff7664fff66cff66ffff6666fff7dfffeeffffffc4ffee44ff6664ff6675ff7745f",
  "f67f8ffeff2ffe6f1ff75f9ffecf0ffe4f4ff64f0ff64fdff7df0ff64fffffffaffeef8ff65f0fff4fffff",
  "ffcff74f7ff66f7ff77f0ff64f3ff75f6ff6cf0ff64f0ff66ffffeef0ff6442ff24f2ffa7ceffeccbff246",
  "2ff64fffffff2fff45fffb572ff2457ff3ff2ff664aff25d3ff3562fff74eff6467ff6466ff2652ff24f3f",
  "f7546ff6c42ff2642ff244fff2746ff6426ff662affee32ff76fbffee37ff7766ff7f22ff66g10/6626ff6",
  "fa6ff662fff67eeff7622fff66effe62bff676fff66faffeeffffff66ff7e22ff666fffe626fff66fff664",
  "2ff2462ffa662ff2643ff24f2ff7466ff6442ff645fff3776ff2646ff7fe2ff265bff35c2ff3473fff54ff",
  "f6647ff24ffffffdaff24f3ff3d4fff7c4fff2f42ff2446ff26eaffae51ff3f33ffb711ff3557ff7539ff7",
  "5g10/b5ffffb7ffffff15ff3ff7ff7f19ff3f91ff3531fff55dfff591ff3537ff37ffffffb3ffb5fdff7d1",
  "1ff3511ff3d15ff3775ff75ffffff66ffef00ffaf01ffaf20ffff64ffef02ffaf5fffbf34ffaf04ffaff2f",
  "faf0fffafa0ffbf20g10/55ffef26ffff11ffbff3ffbfffffff00ffaf22ffbf26ffaf00ffaf11ffb5bfffb",
  "737ff37ffffff31ff7575ff7511ff355dff3d19ff3515ff3fb3ff3f19ff3591fff531fff57ffff7g12/73f",
  "f37ffff7d55ff7dffff3d13fff595ff3711ff3590ffe4b3fff780ffe4b1fff5b1fffdffffff80fff4fdfff",
  "59fffe4f4ffefbaffeeaeffe7a2fff6a2fff6ccffe4f1ffe4b6ffe690fff4b7fff5ffffffc0ffe480ffec8",
  "5ffeeffffff44fffdffffff00fffc11fffd64fffc64ffff00fffc5ffffd33fffe04g10/0cfffdf0fffc20f",
  "ffc4ffffc25fffc26fffe10fffcf3fffd66fffe40fffcffffff04ffff00fffc40ff6f2fffef40ff6f01ff6",
  "f64ff6f64ff6f08ff6ffffffffaffef05ff6fffffff88ff6fdfff7f28g10/11ff6f26ff6f10ff6ff3ff7f4",
  "4ff6f00ff6f00ffff8cffef0fff6f08ffaeg12/09ff2f38ffee6dff6e0aff2e7dff3f1fff2e4cff6faaff2",
  "e4cff6fecff7e2ffffecdffeef9ff2effffff1dff3fbfff3f5dff7f08ff2f09ff2e1dffbf08ff2e00ffff2",
  "2fff6f0fff601fff6a8fffe64fff600fff65ffff711fff684g11/bfff788fff630fff6ffffffcffffe26ff",
  "f610fff6fffffff4fffe80fff602fff626fff602fff6c0ff25ffffff80ff2d81ff25a0ff6ff4ff6f90ff25",
  "dfff3f9fff258cffefaaff2788ff25a2ff77a0fff7ccff6585ff65a6ff2791ff35b3ff3dcfff7d80ff25a0",
  "ff2595ff3f84ff2500ff6c22ffae44ffecffffff20ff6ce4ff6c64ff6e5dff3df8ffbc0dff3fefff2e28ff",
  "3f80ff3c2ffffcffffff41ff2effffff9fffacffffff44ff6c42ff2c00ff2c9cffae00ff3e0cff34faffb7",
  "28ff3419ff3539fff56cff7408ff345dffb538ff360cff7faaff364cff7788ff34a8fffeccff74f9ff342f",
  "fff618ff34fbfff5ffffff09ff340aff340cfff608ffb431ff35ffffff9dffbdffffff31fff575ff7515ff",
  "35ffffff11ff3515ff3fbfffff99ff3db1ff3531fff55dff7733fff73fffff51ff35b3ff37dffffd11ff35",
  "53ff3555ff7711ff3500ffa422ffa600ffe5f9ffaca9ffecffffff42ffa4ffffff12ffe4f4ffafffffff08",
  "ffa584fff5b0fff5feffe48fffad2effa6ffffffb3ffb544ffec26ffe600ffa604ffa622ffae62ff76ffff",
  "ff40ff34ffffff60ff767fff7440fff45dffb550ff34f4ff3feafffe49ff35c2ff34f0fff44cfff441ff34",
  "66ffb650fff5f3ff7544ff7c40ff3440ff34ccffbe50ffb453ff35fbffbf11ff3513ff3533ff77f5ffff11",
  "ff355dff7555ff7f15ff3fb3ff771dff3599ffb531fff5fdffff11ff3537ff37g18/31ff3515ff3515ff3f",
  "b9ffbd02ff2522ffa703ff2d03ff3faaffed66ff6d02ff255fff3712ff250fff2fa2ff2f4aff2592ff352f",
  "fff5ceffef03ff25f7ff27ffffffb3ff3dffffff02ff2f46ff6706ff6702ff25f4ff2cf6ffa6f4ff64f1ff",
  "24f8fffcfffffffcff64fdff75f0ff2ffcffaffaff26fdff35f1ff3ff1fff5fdff64f1ff24feffaef0ff64",
  "f3ffb5f4ff7cf6ff66fffffffdffaff0ff24ffffff2fffa70fff240fff26bffffcefffec6fff665fff3d1f",
  "ff241fff3fbfff261ffff5bfff35affffccfff640ffff4ffffff1fff24bfff376fff6cafff262fffa48fff",
  "af2fff2622ff2622ffa622ff2f23ff2622ff6666ffe622fff6ffff3732ff6627ff2fa2ff2efaff27a2ff36",
  "ffffff6fff66ffffff26ff6732ff66f3ff37efffef22ffa662ff262ffff62fffa646ff64fefffef4ff6c45",
  "ff66f4ff6f64ff7644ff6c5fff75g13/6ff664cff65cfff7474fff44cffe445ff6666ff6e54ff64ffff754",
  "4ff6c44ff6f44ff6444ff6644fff4"]

/-- Packed bitset 1 in the quad geo8r05pos x certificate. -/
noncomputable def certificateQuadGeo8R05PosXMask1 : Nat := sunMask% [
  "8ff24ffffff08ff2409ff24f8ff646cff6408ff247ffff719ff350cff2faaff260fff25f8ff3428fff44cf",
  "f6419ff352eff2618ff24bbffbd4cff6f08ff2488ffac0cff2608ff2488ffaca2fff680ff2481ff24a0ff6",
  "4e4ff6480ff24ddffbd91ff3584ff2fa2ff268fff25f0ff34a0fff4ccff6491ff35a6ff2690ff24f7ff7ff",
  "fffff80ff2480ff248fff2680ff2422ff3666fff6aaffbe23ff36f2ff7666ff7622ff367fff37f2ff362ff",
  "f3fa2ff362afff7a2ff3622fff66eff7623fff626ffff32ff36b3ff3766ff7e33ff3722ff362fff3622ff3",
  "60fff262fffa60fff260fff26ffffee7fff770fff265fff377fff66ffffffafff260fff2f8fff36ffffffc",
  "fffee0fff262fff269fffaebfff374fff6e0fff268ffffe0fff261fff3744ff6566ffe744ff6545ff65f4f",
  "f6564ffff55ff755dff7554ff6f44ff6fe6ff674cff65c4ff7ff4fff54cff654fff6566ff6754ff65f7ff7",
  "566ff6f44ff6544ff654fff67ccffedf4ff6666ffe6f6ff66cdffee64ff6ff4ff6644ff66ffffff54ff664",
  "4ff6fe6ff666eff67f4ff7664fff64cff66f7ff6666ff66dfffeeffffff44ff6e44ff6644ff6655ff7744f",
  "f66f8ffeff2ffe6f1ff75f9ffecf0ff64f4ff64f0ff64fdff75f0ff64fffffffaffeef8ff65f0ff74fffff",
  "ffcff64f7ff66f7ff77f0ff64f3ff75f4ff6cf0ff64f0ff64ffffeef0ff6442ff24f2ffa6ceffec43ff246",
  "2ff64fffffff2fff45fff3552ff2457ff3fe2ff264aff25d3ff3562fff64eff6447ff6466ff2652ff24f3f",
  "f3546ff6c42ff2442ff244fff2646ff6422ff6622ffe622ff66fbffee33ff7766ff6622ff66ffffff7fff6",
  "626ff6fa2ff662fff67e6ff7622fff66eff6623ff662fff66baffeeffffff66ff6e22ff662fff6626fff66",
  "fff6642ff2462ffa662ff2643ff24f2ff6466ff6442ff245fff3572ff2646ff6fe2ff265bff35c2ff3473f",
  "ff54eff6443ff24ffffff52ff24f3ff354fff6c4fff2f42ff2446ff26eaffae11ff3f33ffb711ff3555ff7",
  "531ff75g10/357fff37ffffff15ff3ff7ff7719ff3f91ff3531fff55dff7511ff3537ff37ffffffb3ff35f",
  "5ff7d11ff3511ff3515ff3755ff75ffffff66ffef00ffaf01ffaf20ffef64ffef00ffaf5dffbf10ffaf04f",
  "faff2ffaf0fffaf80ffbf20g10/45ffef26ffff10ffafb3ffbfffffff00ffaf22ffaf26ffaf00ffaf11ff3",
  "53fffb733ff37ffffff31ff7575ff7511ff355dff3511ff3515ff3fb3ff3719ff3591fff531fff57fff77g",
  "12/33ff37f7ff7555ff7dffff3511fff515ff3711ff3580ffe4b3fff780ffe491fff5b1fff5ffffff80ffe",
  "4ddfff59fffe4f4ffefaaffeeaaffe7a2fff6a2fff6ccffe4f1ffe4a6ffe690ffe4b3fff5ffffff80ffe48",
  "0ffe484ffe6ffffff44fffcffffff00fffc01fffc64fffc64ffff00fffc5dfffd32fffe04g10/08fffdf0f",
  "ffc20fffc4ffffc01fffc26fffe10fffcb3fffd66fffe00fffcffffff04ffff00fffc00ff6f2fffef00ff6",
  "f01ff6f64ff6f64ff6f00ff6fffffffbaffef04ff6fffffff08ff6fcfff7f20g10/01ff6f26ff6f10ff6fb",
  "3ff7f44ff6f00ff6f00ffff8cffef0fff6f08ff2eg12/09ff2e28ff6e6cff6e08ff2e5dff3f1fff2e4cff6",
  "faaff2e4cff6fccff7e2ffffeccffeef9ff2effffff19ff3fbbff3f5dff7f08ff2f08ff2e1dff3f08ff2e0",
  "0ffff22fff6f0fff601fff6a8fffe64fff600fff65dfff710fff604g11/afff780fff620fff6ffffffcdff",
  "fe26fff610fff6fffffff4fffe00fff600fff626fff600fff680ff25ffffff80ff2581ff25a0ff6fe4ff6f",
  "80ff25ddff3f9fff258cffafa2ff2788ff25a2ff37a0fff5ccff6581ff25a6ff2791ff35b3ff35cfff6d80",
  "ff2580ff2595ff3780ff2500ff2c22ffae44ff6cffffff20ff6c64ff6c44ff6c5dff3df8ffac04ff2fafff",
  "2e08ff2f80ff3c2ffffcffffff01ff2cffffff9fffacffffff44ff6c00ff2c00ff2c8cffae00ff2c08ff34",
  "faffb608ff3419ff3539ff756cff7408ff345dff3518ff340cff3faaff364cff7588ff34a8fffc4cff74f9",
  "ff342efff618ff34bbfff5ffffff08ff3408ff340cfff608ff3411ff35ffffff99ffbdffffff31ff7575ff",
  "7511ff35ffffff11ff3515ff3fbbffbf19ff3591ff3531fff55dff7533fff737ffff11ff35b3ff355fff7d",
  "11ff3511ff3555ff7711ff3500ffa422ffa600ffa4f9ffaca8ffecffffff00ffa4ffffff10ffa4f4ffafff",
  "ffff08ffa580ffb420fff4fcffe48fffac26ffa6ffffffb3ffb544ffec22ffa600ffa404ffa622ffa662ff",
  "36ffffff40ff34ffffff60ff746fff7440fff45dff3550ff34f4ff3feaffbe48ff35c0ff34f0fff44cff74",
  "41ff3466ff3650fff4f3ff3544ff7c40ff3440ff34ccffbe40ff3411ff35f3ffb711ff3511ff3533ff7775",
  "ff7f11ff355dff3555ff7f15ff3fb3ff3719ff3591ff3531fff5ddfffd11ff3537ff37g18/11ff3511ff35",
  "15ff3f99ffbd02ff2522ffa702ff2503ff2faaffed66ff6502ff255fff3512ff250fff2fa2ff270aff2582",
  "ff352ffff5ceffef03ff25f6ff27ffffffb3ff35ffffff02ff2f46ff6506ff2702ff25f0ff24f2ffa6f4ff",
  "64f1ff24f8ffecfffffff4ff64fdff35f0ff2ffcffaff2ff26f9ff35f1ff3ff1fff5fcff64f1ff24feffae",
  "f0ff24f3ff35f4ff6cf6ff66fffffffcffaff0ff24ffffff2fffa60fff240fff24afffecefffec6fff665f",
  "ff351fff241fff3fafff261ffff59fff35affffc4fff640ffff4ffffff1fff24bfff354fff6c2fff260fff",
  "248fffaf2fff2622ff2622ffa622ff2f23ff2622ff6666ff6622fff67fff3732ff2626ff2fa2ff26faff27",
  "a2ff36ffffff6eff66ffffff26ff2632ff26b3ff37eeffef22ff2622ff262ffff62fff2644ff64eeffeef4",
  "ff6445ff64f4ff6f64ff6444ff645dff75g12/e6ff664cff65cfff7464fff44cff6445ff6466ff6654ff64",
  "f7ff7544ff6c44ff6f44ff6444ff6644fff4"]

/-- Packed bitset 2 in the quad geo8r05pos x certificate. -/
noncomputable def certificateQuadGeo8R05PosXMask2 : Nat := sunMask% [
  "6eg10/3bg11/bffff7fffff7g11/bbffff2effffeaffffag11/6effff6fffff3bfffffeffff3bfffffbfff",
  "f6effff3bffffeeffff7fffff3bffffeeffffe6ffffd5ffffd5fffff7ffffefffffd5ffffdfffffd5ffffe",
  "6fffff6g11/cffffe4ffffceffffddfffff7g23/7ffffe6ffffdfffffd5ffffeeffffeeffffaeg22/bbg11",
  "/bffffag11/aafffffeffffeffffffeffffbbfffffefffffbfffffbffffeeffffbbffffaag10/abffff6ff",
  "fffefffff4fffff5g11/7fffff5fffff5g23/7fffffcg11/cfffff5g23/cfffff5g17/5fffffccffffeeff",
  "ffdcffffdg11/efffffddffffdfffffddfffffeffffefffffefffffccfffffcg10/dg23/eeffffddffffee",
  "g10/ecfffff6ffff7ffffff6ffffdfffff67g10/55g10/dffffff7ffffefffffeefffff4ffff74ffff6cg1",
  "1/6g16/ccg11/6ffff77ffff65g11/afffff3g23/3g11/3g11/afffffafffff7g23/7fffff3fffff3fffff",
  "efffff3fffff6g11/2ffffeg11/cfffffdfffff6g17/5fffff7g17/7g11/6g11/7g11/7g11/4fffff5ffff",
  "feg17/6fffffaaffff36g10/77ffff6g23/27ffffa6ffff2fffffeeffff7ffffffefffffbg11/bg11/7fff",
  "f33ffff6fffff76ffff6ffffffefffff2g11/7g17/3g11/7fffff6g17/7g17/7g11/bfffff3g17/efffff6",
  "fffffaffff55ffff77ffff11ffff5fffff3bg28/37fffff7ffff3bffffd5ffff75ffff5dffffd1fffff7g1",
  "1/7fffffdffff1fffff73ffff7dffff75g148/57ffffbfffff37g10/b7ffff7ffffff1ffff7fffff1bffff",
  "37ffffb3ffff3bffffd5ffff75ffff7g18/3g10/77g10/33ffffd5ffff11fffffeffffbbffff88g10/bg11",
  "/99g10/9ffffffeffffbaffffaeffffeeg17/9g10/bbffffbg11/dbffffeag161/dg11/1fffff5fffff7g1",
  "1/9g11/bfffff7g11/bg11/dg11/5g11/3g17/1fffff7fffffdg10/ceg16/ddg16/dbfffffdffff9g17/ee",
  "ffffecffffefffffcdfffff9g22/ddffff99ffffeffffffdffff88ffff7g17/5fffffbg11/1g11/3fffffb",
  "g17/dfffff7g11/dg11/3g17/9fffffbfffff7fffff1ffffffcg11/8g23/bg17/eg11/bg11/dfffffcg11/",
  "efffffbfffffbg11/9fffffafffffdfffffcffff5fffff3g17/3g11/7fffff5g11/bg11/3fffffdg17/5g1",
  "1/bg11/5fffffdg11/dfffff3fffffcg11/afffffdfffffbfffffefffff9fffffdg11/bfffffag11/dffff",
  "feg41/dfffffag11/8ffffffdg10/ddg10/7bffff7fffff7g11/59g17/bg10/7dfffffdffff7bg10/7bfff",
  "ffbg10/59ffff7bffff7dffff5g12/3fffff5fffffdfffffbg11/bg11/3g17/bfffff5fffffdg29/3fffff",
  "5fffff7fffff3fffff5g10/7g11/51g11/3ffff7fffff51ffffddffff51fffff7g11/bfffff7fffff7ffff",
  "ddg11/7ffff73fffff7ffff55fffff1ffff7ffffffdffff51ffffd7g11/3ffffd7ffffb7g10/93ffffdfff",
  "ffd7ffffb7ffffbg11/dg17/93fffff7g23/7ffffbfffffd7ffffbbfffff7ffff33ffff13ffff57ffffbff",
  "fff7fffff1fffff7g11/7fffffbbffff7fffffdfffff7g11/13fffff7g10/bbg10/13fffff7ffff5fffff1",
  "3fffffefffff6fffff6fffff5fffffbg11/dg11/5fffffefffffag11/5fffff5fffffdfffff5g11/3fffff",
  "3fffff4fffff7g11/dfffff1g10/2fffff1fffff5fffffbg11/7fffff5fffff3fffff3fffffbfffff3g11/",
  "efffffcfffff3g11/3g11/6fffffbfffffefffffdfffff6fffff66ffff77ffff6efffff7ffff67ffff6fff",
  "ff77g10/77fffff7ffffe6g11/7g10/6g17/7ffffff7g10/77ffff66ffff7fffff6fffff66g11/6fffff7f",
  "ffff7g10/77ffff7g18/6ffff7g11/7fffff6effff77fffff6ffff7g11/77ffff77ffff66ffff76ffffe6f",
  "fff"]

/-- Packed bitset 3 in the quad geo8r05pos x certificate. -/
noncomputable def certificateQuadGeo8R05PosXMask3 : Nat := sunMask% [
  "6g35/7g17/7fffffeg17/6fffffefffff7g11/7g11/7g11/eg18/efffff7g11/7g29/7fffff6fffffeg17/",
  "7fffffeg35/7fffff6g16/efffffeeg46/eg30/eg40/eeg10/efffff6fffffefffffefffff7g11/7fffff7",
  "fffff7g47/7g47/7fffffeeg11/eg46/eg18/eg34/eeg11/eg22/7g17/7g30/7ffffeg36/7g16/eg12/7ff",
  "fff7g23/7g35/7g47/7fffff7fffff7fffffefffff7fffff6g11/effffeg11/eg29/7fffff7g29/7g11/7g",
  "23/6g11/eg17/7ffffffeg16/7fffff7g47/7ffffffeg29/7g17/7g11/efffff6g41/7fffff7g35/7g17/7",
  "g17/eg11/eg1300/7fffff7g17/7g11/7fffff7g71/7g203/7fffff7g11/7g41/7g11/7g48/7g101/7ffff",
  "f7fffff7fffff7fffff7g10/7g12/7g16/7fffff7g18/7g53/7ffff77fffff7ffff7g36/7g29/7g41/7fff",
  "ff7g23/7g23/7ffff77g28/7fffff7g35/7g18/7g23/7fffff7g10/7ffffffefffffefffff6fffff7g35/e",
  "fffffeg29/7g11/7fffff7fffff6fffff7g28/6g11/7g17/7fffff7fffff7g29/efffffeg17/7g11/eg11/",
  "eg11/6fffffeeg11/eg10/eg35/eeg22/eg41/eg11/effffffeg11/eg47/eg22/eeg40/eefffffeffffeff",
  "fff"]

/-- Packed bitset 4 in the quad geo8r05pos x certificate. -/
noncomputable def certificateQuadGeo8R05PosXMask4 : Nat := sunMask% [
  "g54/afffffeg23/eg29/efffffbfffffeg18/efffffeg29/dg23/eg17/cfffffeg94/bbg16/ag48/bfffff",
  "bffffefffffbfffffag59/dg29/cg41/cfffffdg24/cfffffeg10/dg18/dffffdg36/cg40/ddg23/eg16/d",
  "fffffeg12/dg29/eg11/effffecg65/ag29/bg29/ag41/bg52/dfffffeg89/cg11/eg71/efffffaeg10/eg",
  "30/bg16/bfffffeffffffeg11/efffffag95/bg29/eg35/bg41/bg292/dg59/dg300/dg17/dg17/dg29/bg",
  "11/dg41/dg11/dg178/bg11/bg17/bg17/dg29/bg17/bfffffbg96/dg53/dg178/bg29/bg114/bg41/bg35",
  "/bfffffbg340/dg23/dg29/dg59/dg162/eg17/bg11/dg23/ag17/dfffffdg17/bfffffbg23/dg28/dffff",
  "fbg17/dg11/bfffffbg23/cg29/efffffbg11/dg35/efffffeg29/eg23/eg41/eg18/eg59/eg23/eg11/eg",
  "35/eg10/"]

/-- Packed bitset 5 in the quad geo8r05pos x certificate. -/
noncomputable def certificateQuadGeo8R05PosXMask5 : Nat := sunMask% [
  "eg53/efffffeg83/eeffffe6g10/d7fffff7g16/dg12/efffffeg17/7ffffeeffffdg30/7fffff7g70/eg5",
  "9/eg29/efffffeg35/dg47/dg23/eg29/ceg16/dg23/dg12/eg23/eg10/dg23/efffffddg16/eeg209/eg4",
  "1/7fffff7g11/7fffff7g11/6ffffeg17/dg95/cfffffdg23/eg24/7ffffeg24/7fffff6g71/6ffffeffff",
  "ffefffff6g47/7g35/7g47/eg292/dg78/dg53/dg299/dg89/dg29/dg11/dg10/cg17/dg95/dg23/eg95/d",
  "g29/dg24/dg77/dfffffdg47/dg10/dg119/dg161/eg437/dg17/d7g22/dg12/7g65/7g11/7g17/7g10/d7",
  "g77/7g22/d7fffff7g17/efffffeg47/eg23/5g11/5g17/7g11/7g11/dg16/eg35/dg41/eg29/eg23/efff",
  "ffeg23/efffffeg53/eg53/effffffeg59/eg23/eg47/eg10/"]

/-- Packed bitset 6 in the quad geo8r05pos x certificate. -/
noncomputable def certificateQuadGeo8R05PosXMask6 : Nat := sunMask% [
  "7g35/7g12/bffff7fffffeeg16/efffffeg17/7bfffffbffff6eg10/eeffff7g90/efffffeg41/eg23/eff",
  "ffeeg22/bbg11/bffffeg23/eg24/bfffffbg16/eag16/7g11/6fffff7g17/7fffff7g41/eg66/eg71/eg7",
  "7/eg10/6g53/7fffff6g12/eg29/effff7g18/eg41/bg59/bfffffeg11/eg28/eg35/7g29/7g35/6g11/eg",
  "168/ag29/bg65/bg23/eg40/bg29/bg72/bg311/bfffffeg89/bg23/ag197/bg11/bg262/bg11/bg11/bg7",
  "7/bg30/eg298/bg29/bfffffbg65/bg41/7g11/7g41/7g23/7bfffffbg17/bg53/bg89/bg16/7g29/7ffff",
  "f7bg64/7bg10/7g324/efffffeg47/eg47/bfffffeg52/bg11/7fffff7fffff3fffff3g23/eg35/eg11/eg",
  "41/eg35/eg23/eg41/eg30/eg47/eg35/eg29/efffffeg10/"]

/-- Packed bitset 7 in the quad geo8r05pos x certificate. -/
noncomputable def certificateQuadGeo8R05PosXMask7 : Nat := sunMask% [
  "g34/eg13/bfffffbfffbfffffag23/efbfffbfffffffbg15/efbfffafbfffffbg12/dfffffffffefffffff",
  "dfffffdg11/dfffcfffffffdfffdg11/eg13/dfffdfffffcfdfffffffffeg64/7ffbffffffff7fbbffffff",
  "ff3ffbffffbfff7fffff7g23/7fbg12/bff3ffbg10/bbffbfbfffffffff7g11/7fffffe6g10/66g12/dfff",
  "fedffff77ffff6g18/dg11/dfffee5g15/eefffff7ffff6effffffdg18/dg16/dffff5fffff7ffffffddff",
  "fddffffffdg15/7g13/dfff7fffff7dg10/7fffff7fffff5ffffffddg10/dg15/7ffffff7ffffffdffffe7",
  "dg10/ddfffeffffffdffffeffff7g12/7fffffffdfffefdfffeffff7f7ffff7fffffeg17/effffff7dff7f",
  "fffffffbffffffffe6g10/eeg22/7ff3g11/bffeefbg23/7ff6g11/66fbff7fffff6efbffeffffff7g16/7",
  "ffffff7g10/eefffffdg16/bffffffcffff7fffff77fffff7ffff7ffffff75fff647fffffffff7f7fffaef",
  "ffffd5fff6cffffae7ffff7dfff3g29/efb7fff7f7ff7fffffeg12/7bfffefbfffeg11/7ffffff7fffffff",
  "bffeffffffffbffeg11/7fbbffeffffff7b7g11/7ff7ff3ffa6fffffff7ffecfbfff5fffff7ffffecffffb",
  "ff7ffffffff7ff3ff26fffff7ffff7ffffff7ffff77ffffag11/eefffffdffff7g12/7ffffbg169/5dffff",
  "39g10/9bffaf5fffffbdffffffffefffffeg14/dg22/3bffbg13/b9ffaf3fffff3fffbg296/5g16/d5fffd",
  "f5fffdffffff9dfffcg12/bg28/efffffebdg10/b3fffff3g10/d9fffcffffff95g11/9g16/75ffff75fff",
  "f7fff7fbdg11/bffffffff7ffffffffbffffffff7ffdg11/5ffff77g11/3ff7f7fff7fb9ffff3fffffbdg1",
  "55/5fffff7fff7g12/bdffff77ffff9dffff5ffff73fffffbg16/7dg10/7ffffffdffffff7fff737g16/bd",
  "ffff9fffff37g28/ddfffdfdffffffffefddfffdg37/dffffffffefdfffeg18/dg17/dddg158/bg19/bbg2",
  "0/bffbfffebg10/eg35/ebbffbg13/bbffbfffffffbg35/bbfffdg24/bfffffbffffffbg15/dg19/bffffb",
  "bffffdffffd9bffbddffffdg160/7g20/3g11/bfffcffffbff3ffffffff3ffbfffffbffffffff7g17/3ff7",
  "g11/7ff7dffff7efbffbdg19/bffbffbffbfffffffdg17/d9ffbdddg14/bg13/dffffffdfffffdg46/ddff",
  "bg17/e7g18/7fffffdfffbd7fffb7fffff5g17/7dg10/5dfffff5g22/dffffffdfffaffffff75g15/3ff7f",
  "fb6g13/9fffdg16/77fdg11/bffbffffff7fffffffdfff5fdffeff7ff6ffffffffbff6ef3ffffffff7efff",
  "feffffffffdffbg17/e7ffffffdfffe6bffffdg11/e5fffff7ffff6bfff3fbffffeg10/7fffffffdffffdb",
  "g21/777fff6dg11/59fffbg11/7g14/7ff7ffffff7g11/effff77fffff6ffff7g12/7ffff7g12/6g19/7ff",
  "77g11/eg58/ef7fff77g16/6ffffff7ffff7ffffff7g10/6fffffff7ffff7ffff77g10/effffff7ffff7ff",
  "fffff"]

/-- Packed bitset 8 in the quad geo8r05pos x certificate. -/
noncomputable def certificateQuadGeo8R05PosXMask8 : Nat := sunMask% [
  "g54/bg47/bg17/bg11/bg30/dfffffdg11/dg41/dg89/bg11/bg65/bfffffbg11/bg64/dg29/dg89/dg17/",
  "dfffffdg77/dg11/dg36/dg10/ddg47/dg125/bg41/bg118/dg29/dg17/dg71/bg59/bbg10/bg18/bg17/b",
  "g35/bg244/dfffffbg11/9fffffdg59/bg23/bfffffbg300/dg17/dfffffdg77/bfffffbg11/9g11/dg11/",
  "dg17/dg17/dg29/bg11/dg29/bg11/9g11/dg178/bg11/9fffffdg11/bg17/dg29/bg17/bfffffbg36/dg1",
  "7/dg41/dg53/dg178/bg29/bg47/bg17/bg47/bbg28/bg12/bg35/bffffbbg10/9bg328/dg17/d9ffffddg",
  "28/dffffffdg52/ddg179/9g35/bg17/dfffffdg17/bg29/dg28/dfffffbg29/bfffffbg23/dg47/9g299/"]

/-- Packed bitset 9 in the quad geo8r05pos x certificate. -/
noncomputable def certificateQuadGeo8R05PosXMask9 : Nat := sunMask% [
  "4g11/cfcfc4ffffff4f4feccffff6ffffffff4fc64f4fe46f4fff4fcfc44f4fc55fcfcf4fcfc4ffffff5f5",
  "fd5efffccdfdfdd6feff65f5fdf4f4fc44f4fc4ffcffc6f4fc4eedfff64fffcc4cfcdcfcfdc57ffdfd55fd",
  "dffffff44ffdc454ffc666fff444fcf54ffcd444fcfd7dfdd644fcc5f5fddef6fcc575fdd6fffff445fcc6",
  "66fef444fecff4ffc4c4fcc445fff64fff4d5dff54d4fd5e66ffec44fd6ffffff6f4fd4444ff466cff44ff",
  "fd5644fd5ffffff44cfd4664fd44d4fd4fffffff75fd567eff65d5fd5446fd5444ff4f44ff4444fd4667ff",
  "f64fff6c5ffc745efd6ffffffc5cfdeffffff664fc6444fe6664ff6f55fdf456fdf444fcf54cfc6f46fc64",
  "d4fc6c46fcedfdfdf67eff6feffee764fd7c44fcef54ff6755fd7ccfffffdfffddcffeccfffdcceffccg12",
  "/ccffefddffffeefffccfffccccffcdccffcfeeffeeffffffcdffccceffccdfffddfffffeccffefccfffcc",
  "cffccfefffeccffcc475fff6ffff6cdcfefc5cfdf474fdfc5cfe6ffffff5d5fd7fd6fe6675ff745cfc6654",
  "fc745cfcf7fefe6676fe66f6fe6c56fdf577fd767eff6cddfcf474fc6454fc6f76ff64fcfc6f4dffff4fff",
  "4f4dfc4fdcfdcfffffff44fcg14/44fefff5ff5fc4fccf66fe7f44ffff4cfc4f44fccfffffff5fff4f75ff",
  "5f7eff6f45fc4f57fd5f44fe4ff4ff4f44fc4667fffe6fff4c6efc4475fd4464fccc64ffcffffff465fc44",
  "64fe4664ff4575fd56f4fc5464fcf66efe6ffffff4f5fc4d77fd5575fd577fff74f5fc4464fc4464fccfef",
  "fffc64fc4cfdfffecfffecfcffecdcfdecedfcecccfceffffffccdfcecccfeeefcffecccfcecccfcfcccfc",
  "fccffdeeecfceffffffefefeedfdfdfefeffeccdfdfdccfcecccfcefecfffcccfcffedffff7fff5fffffff",
  "7cfd6f64fccf64ffcfffffff64fc4fe4fe4f64ff4f64fc4ff6fcdf6cfcffecfccf66fc4ffffc4ff6fc4f77",
  "ff7f7eff6ff7fd4f74fccf64fc4ff4ff4feefccf45fff64fff4d4cfd4454fd4464fccg18/444fec664ff45",
  "44fc4555fdf444fcff6cfc464ffe44d4ff4c46fc7f7fff567fff6545fcf555fd5544fc4fccffc444fd4g14",
  "4/defffffcfffedccffcfffffffedfdcdccfdcffffffffcfdcdecffcffcffcddcfdfdcefddfddfdfdccfdc",
  "fffffedfcffeddefdcffffffffeffedcdfdcdccfdddfdffdfdfffddccfdc767fff64fff4c4cfc6454fd446",
  "5fecff6fccffffff544fcc454fe47e4ff4fcffcc454fc544cfcfffcff6644fc44d4fc4c4ffc4575fd777ef",
  "f64cdfc4f44fc4445fc4fc4ff4454fc4f4ffff6ffffeffffff45ffd446ffccd4ffc4ffffff4cffc444ffe6",
  "77fff544ffc466ffe744ffdfccffcc64ffc4ffffc4ccffcc57fff5ffffff44ffcfddffdd44ffc4f4fff444",
  "ffc4447fff64fff4f4cfd4cdcfdc4e4fccc44fc4fffffff44fc4444ff4674ff5444fff44ffc5444fcfffff",
  "ffeccfcc4d4fc4eeefee57dfd56feff6465ff4444fc4555ff5fc4ffc444fc64cfffff5fff7e6eff6454fd6",
  "57ffdfcc4fd6ffffff444fd6544ff6664fffffffff4f4fd7444fdf54cfd6e44fde4d4fd6f4efd6575fd7ff",
  "ffff555fd7666fff444fd6f44ff6446fd6f4fffff4fff6f4cff6f76ff6f75fdfff4fd6fffffff4cfd6f44f",
  "f6f64ff6f44fd6f44fdff44fdff4cfd6fffffffdcfd6f46fdff77fd7f7eff6f45fd6f44ff6f66ff6f46ff6",
  "f44fd6fddg10/ddffdffdfddg19/ddfddfddffdffdffdfddfddfddfdfffdfdffddfddfddfddffdfddfdffd",
  "fffdfddfffffffddfddfddfddfddfddfddffdffdfdd44ffff64fffcc4cfcccfcfdf664fccc54fccffffff6",
  "44fcc4f4fec6e4ffc6f6fee446fcd444fdfc4efcc6c4fcc4f4fecccffcfffdfddf7ffff445fcc444fce546",
  "fccf4fffcffffff4f5fffeffffccfcfcccf4fd44f4fccg12/6f6fe66f4fe46f4ff44f4fc44f4fc55fffcfc",
  "fcfccff4fc44f4fc4df6fc45f5fdd6feff64f5fc44f7fc44f4fd6ff5ff44f4fc4dd5ffffdfff5dddfd55d5",
  "fd55f5fdfddffd5ffffff5f5fd55d5ff5ffdffdfffffffd5fd55dffdfffffff7d5fdf5d5fd5dd7ff57f7ff",
  "77fffff5f5fd55d5fd55ddfd5fd5ff55d5fd5g144/555fff7ffff7d5dfdf5d5fd7575fdfd5ffd7ffffffd5",
  "5fd7555ff7f75ff7555fd7f55fd7777ffff5dfd7fddfdg13/575ff7f7fff7555fdf555fd7fffffff55ff77",
  "77ff7445fffe6fff4c5cfd4456fd4466fdec44fd4ffffff444ff4456ff466ffff444fd4444fdd4c4fff44c",
  "fd4ffffff4dffffc46fd4777ff767fff6ffffff544fff444fd4f44ff4666ff6775fff75fff5dfdff5555fd",
  "5dfdfddd55fd5ffffff777ff75d5ff57f5ff55dffd555dfd5555fdf55dfd5755fd75d5fd5f5fff75f5ff57",
  "7fff7ffffff555fd5555fd5f57ff55d5fd5f45fffeefffcc4dfc4677ffe465fccd55fd5ffffff4f5fcc6e7",
  "fef66fff4ecdfcc445fc5f55fdff4dfc4667ff64d5fedc57fc5ffdfdd67fff764dfc444ffc4fffffff4dff",
  "4555fc4665fff66fff5f7dff567fff7775fddf6cfd5ffffff7fffdd666ff5775ff5764fc5674fc7664fdf6",
  "6cfc7eecfcf6f7fcde66fe7775fd567eff7665fc566efe766ffc5f65fff667fef6f7fff7cfff4eceff4e56",
  "fd4666fccef7ff4ffffff646fc4646fe4666ff475ffd5646fcff5ffdf64ffc4646ff46f6ff5e46fc5777fd",
  "567eff6e4ffc4666fe665ffd4fc6ff46f6fc4445fff7dfff5c4ffe4ffffdc46fffce66ff6ffffff454ff6f",
  "44fef775ff5644fdc5f5fd5444fcf45cfc4645fe44d4fc4ffffff5f5fd56feff6445fc4444fcf4c4fc4f4c",
  "ff4464fc4"]

/-- Packed bitset 10 in the quad geo8r05pos x certificate. -/
noncomputable def certificateQuadGeo8R05PosXMask10 : Nat := sunMask% [
  "4g11/cfcfc4ffffff4f4fcccffff4ffffffff4fc44f4fe46f4fff4f4fc44f4fc54f4fcf4fcfc4ffffff5f5",
  "fd5cfefccdfdfdd6feff65f5fdf4f4fc44f4fc4ffcffc4f4fc4ccdfff64fffcc4cfcccdcfdc57ffddd55fd",
  "dffffff44ffcc444fec666fff444fcf44ffcd444fcf55dfdd644fcc5f5fddcf6fcc575fdd6fffff445fcc6",
  "66fef444fccff4ffc444fcc445fff64fff4d5dfd5454fd4666ffec44fd4ffffff4f4fd4444ff4664ff44ff",
  "fd4444fd5ffffff44cfd4644fd44d4fd4fffffff75fd567eff6555fd5444fd5444ff4f44ff4444fd4667ff",
  "f64fff6c4ffc6454fd6ffffffc44fc6ffffff444fc6444fe6664ff6f55fd7444fcf444fcf44cfc6f44fc64",
  "d4fc6c46fc6dfdfdf67eff6feffee444fc7444fc6f44ff6555fd7ccfffffdfffdccffcccfffdcceffccg12",
  "/ccffcfddffffeefffccfffccccffcdccffcfeeffeeffffffcdffccccffccdfffddfffffeccffcfccfffcc",
  "cffccfefffeccffcc455fff6ffff6cdcfce454fdf474fcfc54fc6ffffff555fd7f54fe6674ff6454fc6454",
  "fc7454fcf6fefe6676fe66f6fe6c56fcf575fd767eff6cddfcf454fc6454fc6f76ff64f4fc6f45ffff4fff",
  "4f4cfc4fdcfdcfffffff44fcg14/44fefff5ff5f44fc4f66fe7f44ffff4cfc4f44fc4fffffff4fff4f75ff",
  "5f7eff6f45fc4f55fd5f44fc4ff4ff4f44fc4667fff66fff4c6cfc4474fd4464fccc64ff4ffffff464fc44",
  "64fe4664ff4575fd54f4fc5464fcf66efe6ffffff4f4fc4d77fd5575fd577fff74f5fc4464fc4464fc4fef",
  "fff464fc4cfdfffecfffecfcffecdcfdececfcecccfceffffffcccfcecccfeeeecffecccfcecccfcfcccfc",
  "fccffceeccfceffffffeeefeedfdfdfefeffeccdfcfcccfcecccfcefccfffcccfcffedffff7fff5fffffff",
  "74fd4f64fccf64ff4fffffff64fc4f64fe4f64ff4f64fc4ff4fc5f64fcffecfccf64fc4ffffc4ff6fc4f77",
  "ff7f7eff6ff5fc4f64fc4f64fc4ff4ff4fecfccf45fff64fff4c4cfc4454fd4464fccg18/444fe4664ff44",
  "44fc4555fdf444fcff4cfc464ffc44d4ff4c46fc4f7fff567eff6445fcf555fd5444fc4fccffc444fc4g14",
  "4/dcdffffcfffcdccfdcfffffffecfdcdccfdcffffffffcfdcdccffcffcffcdccfdfdccfddfddfdfdccfdc",
  "fffffcdfcffcdcefdcffffffffeffedcdfdcdccfdddddffdfddffddccfdc667fff64fff4c4cfc4454fd446",
  "4fccff4fc4ffffff444fc4444fe4664ff4fcffcc444fc5444fcfffcff4644fc44d4fc4c4ffc4575fd567ef",
  "f6445fc4f44fc4444fc4f44ff4444fc4f4ffff6ffff4ffffff45ffd446ffccc4ffc4ffffff44ffc444ffe4",
  "77fff544ffc466ffe744ffcfccffcc64ffc4ffffc4ccffcc57fff5ffffff44ffcfddffdd44ffc4f4fff444",
  "ffc4445fff64fff4f4cfc4cdcfdc464fccc44fc4fffffff44fc4444fe4664ff4444fff44ffc5444fcfffff",
  "ffeccfcc4d4fc4eeefee575fd56feff6445ff4444fc4555fd5f44ff4444fc444fffff4fff6e6eff6454fd6",
  "57ffdfc44fd6ffffff444fd6444ff6664fffffffff4f4fd7444fdf44cfd6644fd64d4fd6f46fd6575fd7ff",
  "ffff555fd7666fff444fd6f44ff6444fd6f4fffff4fff6f4cff6f76ff6f75fdfff4fd6fffffff44fd6f44f",
  "f6f64ff6f44fd6f44fd7f44fdff4cfd6fffffffd4fd6f46fd7f75fd7f7eff6f45fd6f44ff6f44ff6f44ff6",
  "f44fd6fddg10/ddffdffdfddg19/ddfddfddffdffdffdfddfddfddfddfddfdffddfddfddfddffdfddfdffd",
  "dffdfddfffffffddfddfddfddfddfddfddffdffdfdd44ffff64fffcc4cfcccdcfdf464fccc44fccffffff4",
  "44fcc4f4fec664ffc6f6fee444fcd444fcf44cfcc644fcc4f4fccc4ffcfdfdfddf7ffff445fcc444fcc444",
  "fccf4fffcffffff4f5fffeffffccfcfc44f4fd44f4fccg12/6f6fe64f4fe46f4ff44f4fc44f4fc54fffcfc",
  "fcfccff4fc44f4fc4cf6fc45f5fd56feff64f5fc44f4fc44f4fc4ff4ff44f4fc45d5ffffdfff5dddfd55d5",
  "fd55f5fddddffd5ffffff5f5fd55d5ff5ffdffdfffffffd5fd55dffdfffffff7d5fdf5d5fd5dd7fd57f7ff",
  "77ffff75f5fd55d5fd55d5fd5fd5ff55d5fd5g144/555fff7ffff7d5dfd7555fd7575fdfd5ffd7ffffff55",
  "5fd7555ff7f75ff7555fd7f55fd7777ffff5dfd7fddfdg13/575ff777fff7555fdf555fd7fffffff55ff77",
  "77ff7445fff64fff4c4cfd4454fd4464fdcc44fd4ffffff444ff4444ff466ffff444fd4444fd5444fff44c",
  "fd4ffffff4dffffc46fd4777ff767fff6ffffff444fdf444fd4f44ff4666ff6555fff75fff5dfdff5555fd",
  "5dfdfddd55fd5ffffff777ff7555ff57f5ff555ffd5555fd5555fdf55dfd5755fd55d5fd5f5ffd55f5ff57",
  "7fff7ffffff555fd5555fd5f55ff5555fd5f45fffecfffcc4dfc4677ff6465fccd55fd5ffffff4f5fc4667",
  "fef66fff4ccdfcc445fc5f55fdff4dfc4667ff64d5fc4c47fc5ffdfdd67fff7445fc444ffc4fffffff45ff",
  "4445fc4665fff66fff5f7dff567fff7775fdde64fc5ffffff7fffd5664fe5775ff5664fc5664fc5664fcf6",
  "6cfc5eecfcd6f4fc5e66fe7775fd567eff7665fc5666fe766ffc5f64fff666fef6f7fff64fff4e4efc4656",
  "fd4666fccef6ff4ffffff646fc4646fe4666ff475ffd5646fcff57fdf64ffc4646ff46f6ff4e46fc5777fd",
  "567eff6647fc4666fe664ffc4f46ff46f6fc4445fff75fff5c4ffc4fdffdc46ffcce66fe6ffffff444ff4f",
  "44fef775ff5444fc45f5fd5444fcf44cfc4644fc44d4fc4ffffff5f5fd56feff6445fc4444fcf444fc4f44",
  "ff4444fc4"]

/-- Packed bitset 11 in the quad geo8r05pos x certificate. -/
noncomputable def certificateQuadGeo8R05PosXMask11 : Nat := sunMask% [
  "22f2ae22f3aaa2f2aa73f3bbfff2affef6aa66f6fef6fffff3f3bb7bfbbb26f2aa22f2fa23ffba66f6ff22",
  "f2fa32f2af3bf3bbfafaab22ffab26ffafffffffeefbff73fffb2afabaf2f22af3f3fbf6f22afbfbbbfffa",
  "affeffaaf2f22af6fe6ff3f33bf2fa2afffffff3fafaf2f23af6f2fff2fa2af2f22efaff6g10/26ag13/2f",
  "ffff2f2aefafa2aaaffaaaafffeaaffaafbffbbefffefeaffaaaaffafffffefbaffaaeeffeeffffffaafff",
  "aaaffbaeeffaffaffaabbg11/affabaafffebfffbfffffffaaffffeaffaaabffae2ff22e2ff32a2ff22a7f",
  "f33ffff22f3fff2f3ff73b7ffe6fffffff2ffa2a2ff2aa2ff2ff6ff67efff33faff2aa2ff2fe2ff2fabffa",
  "abffffff2fff2fffffff2ffbffffffff2ffb2a22f22fb3f33b22f22b7ff33b2ff22fffffff22f63b76fe6f",
  "b2f22b22fa2b66f22bffffff26f23b66fa2ff2ff3b22f22f2af26bb2f23bf6f22b26ff2fffffff22f3ff6e",
  "f6ef3bfb3faafaeaaafbfbaafafafbfbfbeffafffefeeeabfaeafefeefffffffaaffebeefaeaaafafaaafa",
  "fafefaefaafaeaaafaeeaafaeabafaebaafbeaaeffeffffffffafbffeafbeafafaef2af2eaefffee37f37b",
  "fbfbfb3ff26f2af6ea67f27b76fe6fb2f26a23fa6a2ff66a22f2fa32f6fb66f26f3ff3fb22f26e3afaeb32",
  "fe6b66f26a26ff6fffffff66f7ffffffff3aff7a6ff22afff72beffeaa7ff77ffff22ffff62a7ff2aa7ffe",
  "6fffff2aeffaaa6ff62a6ffafafff6ba6ff22f6ff22aeff22e6ff2af7ffa6b6ff22a7fff3fffffffeffbff",
  "6ff2aaffffff32f26abafbfaf2fa6a73f77b7ff66f3af6fb72f26a76fe6ff6f66ef7fe6e76f66e32fafa36",
  "f27a76f37f32fa6abff66e3afa6e3afafbb3f37bf6ff6fffffff72f3ff72f2fbbafafe62f2aaf2f32a6af2",
  "2a73f33befffff7bf73b62f22a77ff7ff2f32a66fe6effffff62f2faf6f23a66f22f73f33b62f22e6af2af",
  "72f32b62f32a6eff2fffffff66f7ff62f2aa6afe2afbfbbfabfbababfaabffffffbfffbfbbfeababfabbff",
  "feeffbfaefabfaabffffefbffbfbabfebbfffaafbbfafbebfaafabfaabfffffffffaabafffefffffffebff",
  "ffeffbababfaaf22ff2a22fffa22ff2a73ff3f2fff2faaffaabbffbbg10/2aaaffaa26ff2a22fffb66ff7e",
  "77ff3f22ff2a22ff6e2bff2a32ff2ba2ff2af6ffefffffff2fffff62ffaaffffff23f22a23f3fa22f22b7f",
  "ff3faffaaf2af67a33f33b76ff6fb2f22f6ffa2a26ff2e22f2fa33f3fb66f22f23f22a22f2aeffffff32f2",
  "2bffffff26ff2fffffff2ff3ff62f2aa2bfa2b22f26b33f37b22f66b73f37b2ff26f2ffe6b66f6ffffffff",
  "b2f26b23fa6b2ef2eb22f2fbf2f27b66f2ffffffff23f26faaf26b32f26b22f26b3fff7fffffffa2ffff73",
  "fffb6efe6g145/6ff66f2ff36b2ff26b7ff77b2ff66f2ff6fb2ff26f7ffe6fbffa6b2ffa6bffffff2ff2fb",
  "2ff2fb6ff26f2ff26b2ff26ffff26b7ff66f2ffa6b2fff6fffffff2fffff7ff3fb2ffa6f22f32aa2fb2a32",
  "f22a73f37baff22f2aff2a2ff22a77fe6fb2f22afffa6f26f22a22fafa32f23ae7f22fafffaa32f22efff6",
  "aa32f22b23f2aa26ff2fffffff67f7ff62f3ae2afa6a33f33f62f32f22f26a73fb3baff2afeefeee22f22a",
  "f6fe6fb2f22affffffaefaaa22f2fa22ff3a76f23f22f2ff22f22f2af22abafaab2ff22a26ff2fffffff22",
  "f7ffe2f2aa2ffa2bf2f26bf2f32af2f22af3f3bbfff32ffbf62af2f72af6fe6ff2f22afafaaafff22af3ff",
  "faf2f23af6f22ff2f22af6f22efffffffaf22bf6f66efeffaffffffff2f3fff2f2aafafaaag144/bffbbbb",
  "ffbbbfffbbbfffbbbbffbbfbffffbbffbbbfffffffffbbbbffbbbbffbbbfffbfbbffbfbfffbbfbffbbbbff",
  "bbg10/bbbbffbbbg12/bffbffffffffbffbbf22f22bffffff66f66f77f77f2ff22f2af62b23f2ff76ff6fb",
  "2ffff22fa2bffffffa2f2ff22f2bb66ffff22f22b32f62f2af22b32f62b22f22f6eff2fffffff22f3ff62f",
  "6eb3afa2b23f6aa22f3aafffffffffbbb2fffafaafffa22f2ea7ffffff2f2ae2afeaaa6f2aa22f2fb22f6b",
  "ae6f2aff6f6eef2f2ae3af2aafafafb26f2aa26ffafffffff22ffff66f2aa2afaaa33f33bffffffb3f33bf",
  "3f33f3ff73f3fff7f33f33b77ff7fb3f33b33fb3b37f37b33f3fb33fb3bf7f33fb3ff3bb3f33f3bf33b33f",
  "33b77f77f37ff3fffffff77f3fffbfbbbfbfb3fb3fb3bf3f33bb3f33bf7f77fbff33fbbf73fb3f33bf7fff",
  "fb3f33bffffffb7f3fbb3fffbbff33bfffbbfffffffb3f33fbbff3bb3f33bf3f33bbfff3fffffffbbf3fff",
  "3f3fbbbfb3bffffff33f3fb77f77f73f37f3ff37fffffff33f37b7fff7fffffff3ffb7bbffbfb77f7ff3ff",
  "37b7ff37f33f37b33f37f3bff7bb3f37b3bf37bf7ff7fffffff33f3ff73f3fb3bfbfb66ff3a66f33a66f7f",
  "e77f33b6ff3ff6ef67e66fe7e76fe7ff6f7ba66fa7aeefafa66f2fb76f27a77f33f67f23a66f63f6ffa3b7",
  "6ff7ff7ffbb66ff3fffffff66f3ff77f3bb7ffb3fffffff26fb2a33f32afffbbb2ffb2f3af73a22ff2a76f",
  "f7fb2f3be2ffb2a66f76f3ff3fb22f33a66ff2faefbaae6f7fe3bf33b76f7eff2f3aaeeffafffffff2ff3f",
  "f62f3aa2afb2aa2f22a22f32a62f22af3f33b2ffa2fffffff22f2faf6fe6fb2f22a32fa2a26f32e22f2faf",
  "3f33b77f33f26f2ab2ff2fe6ef66fffffab32f26fb7ff3fffffff22f3ff62ffaf2aff2e36ff2b2eff2af6f",
  "62a77f73baff62f2ef63a66f66e76fe6ff6f63f26ff2a26f62f3ffffb26f6fa66f62f37ff3b26f62efef72",
  "f3ef62b26f62aa7ff2ffffffff6f7ff66f6aaaefe2f"]

/-- Packed bitset 12 in the quad geo8r05pos x certificate. -/
noncomputable def certificateQuadGeo8R05PosXMask12 : Nat := sunMask% [
  "22f2aa22f3aa22f2aa73f3bbfff2affaf6aa66f6eef6fffff3f3bb33fbbb26f2aa22f2fa22ffba66f6ff22",
  "f2fa22f2ae3bf3bbbafaab22ffab26ffafffffffaafbff73ffbb2afaaaf2f22af3f3fbf2f22afbfbbbfffa",
  "affafeaaf2f22af6fe6ff3f33bf2fa2afffffff2f2faf2f23af6f2fff2f22af2f22efaff2g10/22ag13/2f",
  "ffff2f2aafafa2aaaffaaaafffaaaffaafbffbbefffefaaffaaaaffafffffefbaffaaeeffeeffffffaafff",
  "aaaffbaeeffaffaffaabbg11/affabaafffabfffbfffffffaaffffeaffaaaaffaa2ff22a2ff32a2ff22a7f",
  "f33ffff22f2fff2f3ff33b7ffe6fffffff2ffa2a2ff22a2ff2ff6ff67efff33f2ff22a2ff2fe2ff2fabffa",
  "abffffff2fff2fffffff2ff3ffffffff2ffa2a22f22f33f33b22f22b7ff33b2ff22fffffff22f22b76fe6f",
  "b2f22b22fa2b26f22bffffff22f23b66f22ff2ff2b22f22f2af22b32f22bf2f22b26ff2fffffff22f3ff66",
  "f6ef3bfb3baafaeaaafbfaaafaeafbfbfbaffaffeefeeeaafaeafefeefffffffaaffeaaefaeaaafafaaafa",
  "faeefaefaafaeaaafaeeaafaeabafaebaafaeaaeffeffffffffafbffeafaeafafaef22f26aefffee33f37b",
  "fbfbfb2ff26f2af66a22f26a76fe6fb2f26a22fa6a2ff26a22f2fa22f2fa66f26f3ff37b22f26e2af26b32",
  "f26b22f26a26ff6fffffff66f7ffffffff2aff6a6ff22afff32aeffaaa7ff77ffff22ffff62a6ff22a7ffe",
  "6fffff2aeffaaa6ff22a6ff2fafff23a6ff22f6ff22a6ff22e6ff22f7ff22b6ff22a7fff3fffffffeffbff",
  "6ff2aaffffff32f26abafbfaf2f26a73f37b7ff66f3af6fa32f26a76fe6ff6f66ef6fe6e76f66e32f2fa32",
  "f27a76f26f32f26a3ff26e3af26a32f2fb33f37bf6ff6fffffff32f3ff72f2fbbafaea62f22af2f32a62f2",
  "2a73f33befffff7bf73b62f22a77ff7ff2f22a66fe6effffff62f2faf2f23a66f22f73f33b62f22e6af22f",
  "72f22b62f22a66ff2fffffff66f7ff62f2aa6afa2abbfbbfabfbababfaabffffffbffbbfabfeababfaabff",
  "feeffbfaafabfaabffffafbffbfbabfabbfffaafabfafbabfaafabfaabfffffffffaabafffafffffffabfb",
  "ffeffaababfaab22ff2a22fffa22ff2a73ff3f2fff2faaffaabbffbbg10/2aaaffaa26ff2a22fffa66ff7e",
  "77ff3f22ff2a22ff2e2aff2a32ff2b22ff2af6ff2fffffff2fffff62ffaaffffff22f22a22f3fa22f22a7f",
  "ff3faffaaf2af62a33f33b76fe6fb2f22f2ffa2a26ff2a22f2fa33f3fb66f22f22f22a22f22effffff32f2",
  "2bffffff26ff2fffffff2ff3ff62f2aa2afa2b22f26b33f37b22f26b73f37b2ff26f2ff66b66f6ffffffff",
  "b2f26b22fa6b26f26b22f2fbf2f27b66f2ffffffff22f26f2af26b32f26b22f26b2fff6fffffff22ffff73",
  "fffb6efe6g145/2ff26f2ff36b2ff26b7ff37b2ff26f2ff66b2ff26f7ffe6fbff26b2ffa6bffffff2ff2fb",
  "2ff27b6ff26f2ff26b2ff26ffff26b7ff66f2ff26b2fff6fffffff2fffff7ff3fb2ffa6f22f22a22f32a22",
  "f22a73f33b2ff22f2aff2a2ff22a76fe6fb2f22afffa2f26f22a22f2fa22f23a66f22fafffaa22f22efff2",
  "2a32f22b22f22a26ff2fffffff66f7ff62f2aa2afa2a33f33b22f32f22f22a73f33b2ff22feefeee22f22a",
  "f6fe6fb2f22affffffaefaaa22f2fa22ff3a66f22f22f2ff22f22e2af22abafaab2ff22a26ff2fffffff22",
  "f3ff62f2aa2ffa2bf2f22af2f32af2f22af3f33bfff22ffaf62af2f22af6fe6ff2f22afafaaafff22af2ff",
  "faf2f23af6f22ff2f22af2f22efffffff2f22bf6f66efeffaffffffff2f3fff2f2aafafa2ag144/bffbbbb",
  "ffbbbfffbbbfffbbbbffbbfbfffbbbffbbbfffffffffbbbbffbbbbffbbbbffbfbbffbbbfffbbfbffbbbbff",
  "bbg10/bbbbffbbbg12/bffbffffffffbffbbf22f22bffffff66f66f77f77f2ff22f2af62b22f2fb76ff6fb",
  "2ffff22fa2bffffff22f2ff22f23b66ffff22f22b22f22f2af22b32f22b22f22f26ff2fffffff22f3ff62f",
  "2ab2afa2b22f2aa22f3aafffffffbfbbb2fffaf2afffa22f2aa7ffffff2f2aa22faaa26f2aa22f2fa22f2b",
  "a66f2aff6f6eef2f2ae2af2aabafafb22f2aa26ffafffffff22ffff62f2aa2afaaa33f33bffffff33f33bf",
  "3f33f3ff33f3fff3b33f33b77ff7fb3f33b33fb3b37f33b33f3fb33f33bf7f33f33ff3b33f33f3bf33b33f",
  "33b77f77f37ff3fffffff33f3fffbfbbbfbfb3fb3f33bf3f33bb3f33bf7f77fbff33fbbf73bb3f33bf7ff7",
  "fb3f33bffffffb7f3fbb3fffbbff33bfffbbfffffffb3f33fbbff3bb3f33bf3f33bbfff3fffffffb3f3fff",
  "3f3bbbbfb3bffffff33f3fb77f77f73f37f3ff37fffffff33f37b77ff7fffffff3ffb7bbffbfb77f7ff3ff",
  "37b7ff37f33f37b33f37f3bff7b33f37b33f37bf7ff7fffffff33f3ff73f3fb3bfb7b66ff3a66f33a66f6f",
  "e77f33b6ff2ff6ef67e66f67e76fe7ff6f23a66fa3aeefaba66f2fa66f23a77f33f66f23a66f23e6ef23b7",
  "6ff7ff7ff3b66ff3fffffff66f3ff77f3bb7ffb3fffffff22f32a22f32afffbbb2ff32f2af72a22ff2a76f",
  "f6fb2f32a2ffb2a66f76f3ff3fb22f33a66ff2faafbaa66f7fe3bf33b76f76ff2f32aaeffafffffff2ff3f",
  "f62f3aa2afb2a22f22a22f32a22f22af3f33b2ff22fffffff22f2faf6fe6fb2f22a22fa2a26f22a22f2faf",
  "3f33b77f33f22f22a2ff2fe6ef66fbfffab22f22f37ff3fffffff22f3ff62ffab2aff2a26ff2a26f72af6f",
  "62a77f73b2ff62f2ef62a66f66e76fe6ff6f62f26ff2a26f62f3ff7fb26f6fa66f62f37ff3b26f62efef62",
  "f36f62b26f62a26ff2ffffffff6f7ff66f6aa2efe2b"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g4320/"])
private noncomputable def m2 : Nat := certificateQuadGeo8R05PosXMask0
private noncomputable def m2c0 : Nat := certificateQuadGeo8R05PosXMask1
private noncomputable def m3 : Nat := certificateQuadGeo8R05PosXMask2
private noncomputable def m4 : Nat := certificateQuadGeo8R05PosXMask3
private noncomputable def m5 : Nat := certificateQuadGeo8R05PosXMask4
private noncomputable def m6 : Nat := certificateQuadGeo8R05PosXMask5
private noncomputable def m7 : Nat := certificateQuadGeo8R05PosXMask6
private noncomputable def m8 : Nat := certificateQuadGeo8R05PosXMask7
private noncomputable def m9 : Nat := certificateQuadGeo8R05PosXMask8
private noncomputable def m10 : Nat := (sunMask% ["g4320/"])
private noncomputable def m11 : Nat := (sunMask% ["g4320/"])
private noncomputable def m12 : Nat := (sunMask% ["g4320/"])
private noncomputable def m13 : Nat := (sunMask% ["g4320/"])
private noncomputable def m14 : Nat := (sunMask% ["g4320/"])
private noncomputable def m15 : Nat := certificateQuadGeo8R05PosXMask9
private noncomputable def m15c0 : Nat := certificateQuadGeo8R05PosXMask10
private noncomputable def m16 : Nat := (sunMask% ["g4320/"])
private noncomputable def m17 : Nat := (sunMask% ["g4320/"])
private noncomputable def m18 : Nat := (sunMask% ["g4320/"])
private noncomputable def m19 : Nat := (sunMask% ["g4320/"])
private noncomputable def m20 : Nat := certificateQuadGeo8R05PosXMask11
private noncomputable def m20c0 : Nat := certificateQuadGeo8R05PosXMask12
private noncomputable def m21 : Nat := (sunMask% ["g4320/"])
private noncomputable def m22 : Nat := (sunMask% ["g4320/"])
private noncomputable def m23 : Nat := (sunMask% ["g4320/"])
private noncomputable def m24 : Nat := (sunMask% ["g4320/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [9948]
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (2, 1, 1) (0, 1, 1) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 24 30 m1 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c2c0 : List Nat :=
  [93898, 69608, 9975, 26661, 10026, 284600, 34924, 34773, 103026, 70011, 125526, 46036, 127362,
    34494, 107773, 69695, 109180, 27040, 293735, 104181, 26825, 103067, 298993, 44617, 104083,
    43707, 252729, 10170, 10176, 241179, 293768, 38786, 222468, 400342, 139856, 10817, 333720,
    35002, 10579, 37762, 287324, 281591, 303054, 282321, 376004, 260790, 107802, 175748, 248566,
    94771, 64556, 693, 27377, 217535, 37799, 208174, 193372, 725, 39470, 104152, 255608, 79676,
    39178, 70298, 359961, 11961, 248809, 28027, 94907, 139883, 124942, 34975, 412976, 11840,
    94785, 1070, 94743, 266670, 317534, 11941, 312828, 163084, 268155, 220393, 221994, 42796,
    54005, 282359, 11732, 163058, 128719, 95549, 64658, 261008, 39618, 167020, 64171, 45226,
    199246, 28323, 104442, 35215, 115944, 64909, 74284, 12033, 49593, 27956, 254343, 139348,
    70794, 28239, 36013, 208758, 150616, 189557, 104530, 1562, 35932, 11155, 129928, 70970,
    286836, 108369, 48954, 127392, 35272, 280366, 80105, 299327, 266634, 124576, 129986, 64882,
    53800, 109996, 150989, 1739, 35913, 80544, 38975, 71071, 43933, 115810, 1213, 12075, 79720,
    80367, 28397, 161530, 107062, 272340, 269951, 270058, 28749, 43005, 229384, 286927, 211720,
    250154, 383517, 163158, 235738, 14952, 103444, 164250, 180632, 239642, 270920, 12607, 319533,
    199929, 171046, 143618, 152937, 181599, 262263, 256017, 305020, 85512, 348759, 98387, 12245,
    158407, 69222, 147603, 68411, 196479, 235158, 243146, 85615, 255687, 147309, 294143, 170117,
    54797, 200872, 30809, 200900, 249505, 269645, 180584, 340045, 377559, 104826, 277918, 311113,
    114965, 127757, 277929, 14809, 13767, 201603, 72870, 250285, 217773, 151131, 335567, 272761,
    62212, 14879, 29681, 115029, 277943, 175883, 180383, 103351, 2949, 200283, 151471, 54472,
    113100, 266743, 54500, 329630, 162064, 13167, 248015, 54543, 101851, 254510, 71426, 200316,
    222873, 116007, 46399, 66508, 48533, 158641, 250414, 168926, 222267, 67472, 272102, 143125,
    73116, 338014, 236445, 73148, 158697, 35389, 272509, 273319, 162111, 218267, 126109, 242447,
    278157, 65055, 294345, 188469, 112813, 117097, 187816, 341026, 15838, 65666, 280160, 326878,
    190489, 56489, 262390, 118151, 85290, 229869, 205774, 320676, 17458, 85297, 288246, 242925,
    322247, 47144, 105193, 62515, 110364, 218495, 159546, 47180, 201472, 132759, 74569, 241431,
    40520, 49854, 350896, 30684, 208304, 158885, 74182, 127687, 98428, 282408, 112407, 46738,
    124944, 209029, 198666, 178242, 339874, 357359, 72810, 29534, 72822, 128756, 42905, 13705,
    211797, 280432, 223208, 290114, 344055, 13842, 226768, 108917, 237040, 36290, 13978, 46183,
    291547, 54427, 43062, 109524, 255725, 50532, 379760, 200288, 71936, 335528, 101870, 29835,
    30978, 54564, 272869, 335568, 50150, 322730, 167372, 294523, 212202, 109806, 31155, 316135,
    250418, 163442, 290880, 170301, 292519, 277994, 152306, 82568, 85663, 17888, 83251, 222907,
    35722, 304748, 185956, 180933, 102077, 102082, 50728, 304782, 325222, 127471, 40833, 226645,
    143336, 226656, 56330, 3072, 223374, 73488, 320661, 102156, 127481, 165997, 116984, 178374,
    190270, 41210, 190477, 310287, 405081, 105786, 62405, 85237, 96053, 117172, 200598, 152913,
    62449, 48678, 29224, 193839, 340079, 237016, 153018, 141067, 206183, 152107, 84248, 240512,
    354963, 267204, 262292, 310305, 97255, 147342, 36124, 222799, 193563, 294190, 159020, 270883,
    211101, 39742, 104908, 127561, 242333, 72230, 170212, 311140, 300636, 164480, 304313, 220523,
    117504, 235012, 143847]
private theorem eq2c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (2, -1, -1) (0, 1, 1)
  c2c0 = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [44245, 29968, 74398, 97879, 346054, 223397, 261618, 382690, 46953, 16774, 105492, 311158,
    18014, 243899, 117150, 343445, 171225, 212624, 405724, 273555, 380280, 139146, 294713, 179631,
    136889, 222692, 105220, 5025, 109975, 31879, 54730, 147878, 117933, 16274, 304656, 178411,
    30623, 330398, 368587, 393391, 32037, 47187, 415919, 404915, 290940, 194386, 295178, 293309,
    352020, 398632, 247247, 330025, 282830, 273962, 291387, 397565, 47202, 320209, 413746, 98561,
    190872, 398642, 396739, 367436, 118316, 315775, 400412, 400961, 56566, 274020, 286037, 354215,
    239952, 139633, 327528, 196822, 295428, 86419, 285566, 223804, 402721, 258573, 171681, 268897,
    396773, 373947, 218959, 133655, 389862, 330996, 427592, 398749, 393855, 267744, 263174,
    376331, 141275, 402797, 399696, 335977, 274564, 19942, 299609, 333898, 118668, 410714, 376338,
    87405, 334498, 254083, 251368, 126569, 57542, 227115, 374209, 296047, 57632, 234232, 6704,
    126603, 251496, 335246, 274678, 323332, 421935, 66674, 171979, 207251, 263476, 426377, 399753,
    20424, 191494, 241554, 20477, 396901, 87709, 127962, 274798, 398491, 32583, 20550, 357292,
    250076, 87835, 427612, 159644, 230888, 219125, 74730, 129221, 162454, 234289, 355781, 362844,
    292991, 306081, 398836, 128000, 312416, 412885, 390884, 291763, 306522, 381076, 124161,
    214615, 401406, 398926, 407918, 58753, 119812, 402572, 385647, 207515, 22164, 389309, 192254,
    214753, 33138, 398945, 345383, 210209, 292698, 183724, 186156, 390119, 283662, 245666, 296834,
    364001, 33207, 51519, 214889, 75754, 120047, 360731, 377650, 264241, 186186, 258896, 283710,
    398987, 306760, 332773, 363173, 231790, 283742, 155043, 281215, 275890, 398996, 264316,
    286413, 106546, 8522, 120689, 307039, 392331, 90234, 399118, 184114, 128283, 392676, 340507,
    395099, 379247, 399144, 76594, 328646, 120834, 427621, 76674, 398382, 276096, 395045, 287397,
    184248, 203942, 215934, 281917, 384081, 91120, 232311, 410492, 204044, 33655, 193074, 289644,
    307498, 418041, 370264, 60368, 264851, 399236, 193165, 343843, 289660, 156432, 297648, 193225,
    400309, 397773, 329051, 121550, 60510, 91413, 361916, 259516, 427635, 297673, 417446, 424159,
    179859, 232456, 220307, 340325, 397309, 399296, 265082, 386380, 60700, 100040, 193299, 419606,
    336851, 9925, 114796, 289711, 307879, 421221, 265180, 278708, 324503, 216397, 134149, 281961,
    363446, 222233, 141428, 221332, 276888, 146327, 350728, 401728, 141487, 285253, 149684,
    412403, 356516, 121924, 24935, 276978, 354130, 148416, 356531, 331265, 160242, 174909, 399378,
    216514, 336865, 216543, 257824, 42145, 421472, 257841, 258950, 235104, 265377, 290647, 291446,
    47920, 238678, 134613, 277114, 52005, 325466, 255490, 277126, 386647, 78187, 92404, 78203,
    146511, 265478, 308101, 399431, 265518, 78253, 219908, 350069, 319145, 93237, 141781, 258256,
    329412, 399517, 266001, 401862, 204797, 93307, 330942, 374513, 399524, 135782, 399540, 233309,
    343057, 135826, 228949, 205050, 242793, 227699, 226293, 373435, 277662, 217303, 247020,
    277664, 122839, 185543, 210665, 330305, 279144, 363827, 48436, 175574, 141951, 26380, 136083,
    412022, 427657, 419300, 175619, 423503, 26487, 279170, 142031, 353814, 93879, 168375]
private theorem eq2c450 : m2c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (2, -1, -1) (0, 1, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (2, -1, -1) (0, 1, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat :=
  [22, 26580, 157773, 48175, 140002, 107820, 79126, 776, 243502, 44552, 79025, 69887, 26846,
    175712, 285424, 94226, 311014, 242100, 205452, 78894, 42565, 195239, 169430, 26756, 69338,
    48472, 78822, 44724, 103055, 69853, 94030, 180188, 79416, 64586, 109373, 308893, 27437, 11007,
    179231, 94511, 95036, 139966, 28010, 147192, 115504, 64050, 43607, 43845, 187420, 338046,
    53675, 303897, 37895, 45397, 124466, 94032, 112232, 310122, 1088, 268098, 12128, 35216, 70878,
    107970, 112556, 70994, 100903, 96127, 1165, 199733, 31668, 63258, 95458, 28072, 290983,
    291519, 11501, 44757, 95674, 11520, 64800, 80922, 13461, 127044, 354386, 38160, 236726, 80754,
    81096, 104791, 255872, 303989, 321357, 187102, 2038, 280112, 12980, 316687, 82055, 50082,
    319419, 116533, 310906, 178198, 186047, 190315, 180036, 84009, 103809, 199964, 212113, 17524,
    116562, 272975, 85418, 286287, 16199, 53185, 158357, 195450, 334920, 315061, 67620, 62091,
    54048, 40539, 44672, 136444, 37880, 44060, 1450, 35256, 268478, 293881, 11258, 198626, 36034,
    28590, 244193, 282368, 272537, 127017, 312630, 266703, 188311, 80693, 123293, 143035, 253940,
    13538, 13555, 272603, 211745, 110018, 325663, 223165, 300330, 14794, 54316, 310196, 14816,
    339648, 49762, 35552, 12946, 313152, 197406, 64850, 206510, 201046, 2216, 228184, 67183,
    97584, 5341, 5347, 243648, 221371, 29769, 272822, 14184, 282435, 39764, 72066, 284726, 50128,
    130497, 200372, 206618, 317650, 304107, 31097, 15809, 17359, 144304, 271577, 171026, 45568,
    152901, 17438, 181721, 237189, 369278, 137546, 319369, 271670, 291716, 201419, 331334, 30453,
    117288, 63476, 67607, 113528, 233834, 346795, 141024, 131424, 44343, 376108, 338222, 131531,
    270841, 259631, 161646, 107569, 138016, 416755, 145901, 145904, 202333, 394396, 19921, 57417,
    427669, 87511, 202683, 87566, 213971, 57711, 395778, 395187, 57729, 399762, 188840, 389508,
    387397, 234368, 403334, 394734, 33187, 399817, 396165, 75664, 395375, 75683, 75711, 377647,
    89447, 399826, 232176, 184757, 197218, 99821, 165453, 156365, 384173, 165479, 427692, 339505,
    399957, 169076, 62818, 77195, 420150, 216250, 271978, 406409, 135609, 373401, 388866, 427703,
    226135, 394152, 389440, 125422, 217209, 334190, 93588, 373452, 233388, 162982, 382638, 414731,
    382642, 38748, 421893, 122949, 388954, 78652, 78680, 123003, 175675, 157675]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (4, -1, -1) (0, 1, 1) c3 =
  m3 := by decide +kernel
private noncomputable def c4 : List Nat :=
  [48109, 111279, 115363, 248193, 26770, 63152, 77, 38767, 37601, 66931, 63133, 157759, 124490,
    193336, 48154, 26712, 103234, 80016, 107882, 26980, 217502, 49340, 38912, 100670, 260916,
    95344, 136400, 46702, 136610, 71078, 3754, 39894, 327240, 36180, 389009, 261403, 81513,
    201715, 84085, 137625, 80494, 1581, 80520, 1179, 35077, 158227, 1628, 63286, 101022, 198148,
    162033, 11433, 63319, 150634, 39868, 71055, 180410, 147280, 180338, 103572, 272809, 253979,
    294068, 30973, 151491, 38333, 239830, 272891, 14297, 200367, 130259, 71501, 131207, 212662,
    424252, 237221, 229627, 17650, 178232, 194357, 390560, 213691, 293147, 207034, 251410, 327728,
    296056, 6809, 240018, 271129, 249449, 325569, 354167, 61280, 175480, 383346, 135920, 354922,
    327010, 350851, 136101, 308795]
private theorem eq4 : m3 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (8, -1, -1) (0, 1, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [100622, 315676, 9967, 160685, 63133, 157759, 69645, 34335, 34556, 10402, 34371, 78785, 208671,
    52577, 48154, 26712, 48210, 48448, 150249, 45195, 199380, 43626, 684, 44014, 103114, 26996,
    103213, 150655, 94385, 195, 124490, 193336, 208701, 63231, 66340, 37578, 30733, 180335,
    424252, 201433, 261479, 17650, 35028, 35077, 11993, 95387, 63319, 70650, 136520, 379818,
    180806, 72842, 206375, 13722, 254970, 280448, 108834, 281496, 96473, 293512, 107924, 13124,
    334596, 233942, 350385, 256005, 206111, 4971, 267185, 181645, 347866, 243368, 223880, 251391,
    224189, 394634, 192351, 166184, 418330, 314317]
private theorem eq5 : m3 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (8, -3, -3) (0, 1, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [111279, 315676, 160685, 77, 26701, 45153, 78785, 34335, 111813, 199380, 340017, 38767, 150249,
    115363, 63152, 45795, 248193, 26770, 48210, 34950, 66931, 26996, 100670, 157759, 193336,
    48148, 103213, 94385, 27367, 37578, 260916, 95344, 279597, 229056, 70650, 36180, 206111,
    80348, 11679, 101544, 209414, 35077, 158227, 11993, 150771, 140019, 111850, 158134, 38117,
    28575, 71078, 49953, 150634, 71055, 64970, 180410, 147280, 299169, 180806, 180486, 68584,
    2631, 223241, 254970, 103681, 272667, 367314, 200367, 180640, 130259, 131207, 110284, 334596,
    278223, 212662, 288129, 350385, 201433, 206151, 5065, 17650, 65789, 181647, 383032, 346830,
    347866, 5237, 243368, 357501, 278261, 207034, 251391, 287583, 58847, 192351, 275647, 109092,
    179747, 377952, 422185, 249449, 61280]
private theorem eq6 : m3 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (8, -1, -3) (0, 1, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [48109, 100622, 9967, 38767, 111, 63059, 34371, 69645, 269591, 43626, 94159, 77, 45195, 248193,
    26770, 385409, 115363, 63152, 48448, 360, 37601, 103114, 38916, 63133, 124490, 26712, 150655,
    195, 45957, 66340, 35028, 34882, 136610, 1839, 71078, 39894, 267185, 68493, 260916, 1581,
    44671, 80520, 42644, 27943, 270040, 95387, 163873, 45377, 162033, 61821, 150756, 63319, 37918,
    3722, 223139, 180338, 139400, 103572, 198549, 281496, 340650, 291557, 107924, 346180, 236178,
    30973, 38333, 376064, 110089, 164227, 144299, 96035, 334596, 233942, 212779, 372499, 350385,
    153478, 109040, 65255, 424252, 16153, 261479, 181645, 282479, 347866, 278241, 178232, 194357,
    316722, 292653, 224189, 296056, 371762, 197190, 398401, 42029, 314317, 121693, 327010, 308795,
    123019]
private theorem eq7 : m3 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (8, -3, -1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private theorem sp7 : fastSparse 24 30 m7 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [34317, 285615, 9967, 160685, 48210, 48448, 92, 66782, 63125, 157751, 128479, 69725, 37632,
    69826, 78822, 44724, 69338, 48472, 78990, 10249, 129691, 53420, 94091, 268009, 34556, 10402,
    94373, 38807, 311014, 242100, 94030, 180188, 94385, 195, 42565, 195239, 79165, 94271, 79029,
    69883, 103114, 26996, 208671, 52577, 78971, 69785, 10318, 128560, 260714, 78920, 199380,
    43626, 301598, 48828, 43739, 260757, 27429, 10999, 293459, 287213, 288002, 27775, 63184,
    28205, 11181, 104463, 49492, 269926, 124466, 94032, 303135, 94641, 211497, 139899, 27855,
    228045, 260970, 64728, 48154, 26712, 95174, 584, 211528, 310694, 103213, 104406, 101028,
    150655, 303722, 303064, 44748, 79982, 217487, 101533, 97315, 303697, 150797, 260947, 115861,
    279597, 35956, 1839, 112310, 95267, 284663, 1457, 35028, 11149, 158001, 290983, 28271, 44757,
    176003, 70650, 180806, 206375, 198366, 96473, 340956, 107924, 272667, 163368, 243674, 110089,
    83102, 131932, 299057, 125647, 46125, 53985, 11993, 163799, 95387, 95253, 27523, 199763,
    158293, 12175, 223139, 148735, 299169, 271549, 261327, 13604, 128645, 373836, 103604, 54316,
    161536, 310196, 261337, 321357, 316687, 261355, 206510, 331634, 201046, 189166, 359706,
    101418, 322311, 195309, 223264, 243648, 326895, 29802, 96514, 150064, 140344, 49800, 159143,
    29009, 211562, 270805, 38371, 160858, 96616, 54962, 109762, 73132, 317650, 209229, 346742,
    16453, 254957, 327270, 143875, 117610, 17860, 137147, 280109, 195322, 312740, 195417, 241343,
    180968, 194166, 83393, 105480, 40246, 3124, 392795, 241295, 73684, 334596, 294925, 233942,
    240769, 199964, 261844, 149350, 116562, 327288, 55530, 63503, 347866, 31971, 243368, 136444,
    269891, 107954, 293028, 300560, 62102, 269905, 28590, 44114, 101255, 127017, 269973, 271532,
    292427, 270782, 12697, 254912, 147445, 143035, 209447, 372482, 72842, 103428, 71579, 223165,
    12838, 300330, 101161, 14816, 206422, 14846, 339648, 280448, 12946, 108834, 2084, 64850,
    351852, 228184, 176955, 290868, 67183, 13124, 128806, 4085, 235296, 269664, 12474, 95928,
    269682, 84417, 82500, 287890, 31108, 44874, 103778, 179078, 270115, 282547, 15076, 186410,
    44888, 241240, 303254, 218000, 17908, 153202, 211978, 147732, 116920, 50776, 170062, 152426,
    288193, 186420, 153254, 181424, 50902, 73585, 259272, 117696, 311171, 153450, 271577, 304949,
    17438, 186047, 171099, 244154, 84009, 226712, 291716, 201433, 206159, 17558, 16145, 261481,
    233834, 131385, 68772, 16199, 53185, 131424, 85547, 270839, 354836, 190629, 218548, 420463,
    341170, 198782, 250852, 391577, 427719, 362540, 362544, 427738, 56779, 400417, 145064, 312405,
    182835, 74679, 280187, 214142, 291732, 377331, 412077, 178018, 227219, 263640, 236207, 167728,
    389508, 395375, 354705, 166184, 356740, 124236, 183828, 410273, 328305, 302808, 375613,
    264374, 173729, 257363, 177772, 283950, 286426, 385789, 59584, 23305, 279957, 405133, 128357,
    339379, 303450, 411123, 398518, 418330, 193142, 99821, 278702, 208419, 420150, 125403, 400008,
    156723, 302836, 219649, 385895, 219707, 276915, 307967, 354280, 92108, 345678, 330122, 225921,
    308017, 408009, 128421, 254867, 243094, 318969, 388826, 299937, 37410, 308633, 175480, 141870,
    226229, 404822, 292814, 93588, 93604, 160572, 162982, 220028, 302919, 354922, 427744, 308811]
private theorem eq8 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (4, -3, -3) (0, 1, 1) c8 =
  m8 := by decide +kernel
private noncomputable def c9 : List Nat :=
  [22, 26580, 100622, 315676, 69645, 34335, 34605, 69859, 34371, 78785, 140002, 10326, 107820,
    376, 243502, 44544, 79416, 64586, 54048, 95315, 1364, 35088, 29282, 205686, 198626, 80449,
    110018, 13722, 54117, 2038, 12980, 299415, 293512, 97584, 233805, 424252, 201419, 30453,
    17650, 271439, 192256, 156498]
private theorem eq9 : m8 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (8, -5, -5) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [9948]
private theorem eq10 : m8 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (8, -7, -7) (0, 1, 1) c10
  = m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [9948]
private theorem eq11 : m8 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (8, -5, -7) (0, 1, 1) c11
  = m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [9950]
private theorem eq12 : m8 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (8, -7, -5) (0, 1, 1) c12
  = m12 := by decide +kernel
private theorem sp12 : fastSparse 24 30 m12 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat := [9948]
private theorem eq13 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (4, -1, -3) (0, 1, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [9950]
private theorem eq14 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (4, -3, -1) (0, 1, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [111279, 93898, 53389, 45153, 48210, 48175, 43607, 301757, 169428, 26756, 104181, 193336,
    180188, 26770, 45742, 205452, 10249, 94091, 94294, 100666, 243494, 48154, 100835, 61667,
    69887, 70011, 10486, 136233, 527, 125488, 492, 303879, 178036, 186656, 109373, 308893, 27367,
    27437, 34839, 27377, 129753, 193434, 107233, 52674, 330947, 28160, 28010, 303778, 260780,
    335488, 37799, 208174, 281562, 128615, 168401, 49340, 11327, 284650, 268149, 220393, 158021,
    221994, 42796, 272371, 39470, 109355, 115730, 111531, 103234, 10963, 266670, 317534, 44552,
    259155, 150657, 39153, 235121, 199358, 376027, 1070, 140333, 80494, 64171, 140019, 1213,
    35913, 209414, 35088, 96127, 107970, 35077, 163902, 38983, 150771, 293028, 158134, 28582,
    44812, 104530, 44060, 266634, 208250, 199733, 129530, 140316, 29282, 63318, 1088, 70864, 1628,
    12033, 40539, 1179, 12295, 189553, 69230, 180504, 13452, 407895, 147280, 294153, 271541,
    12697, 81785, 13538, 1948, 103428, 169913, 14816, 400866, 340940, 48613, 29335, 304120,
    243146, 85615, 354386, 38160, 189662, 302497, 269995, 2474, 101151, 142916, 29470, 270866,
    46760, 327240, 261509, 243708, 180486, 151259, 346532, 311113, 302522, 222785, 68584, 193563,
    13722, 2631, 14794, 123585, 221489, 365087, 300582, 294217, 151305, 272822, 14184, 103681,
    254510, 159143, 39764, 54551, 270807, 272869, 331086, 81566, 198626, 80900, 46262, 28749,
    39894, 180410, 260219, 81649, 147342, 209029, 304165, 112942, 236473, 272603, 36180, 178242,
    81822, 72822, 378057, 258449, 81225, 223241, 254970, 187102, 35552, 250154, 143067, 136991,
    129478, 101856, 312852, 169764, 31001, 50132, 103446, 108980, 73148, 82486, 200367, 272509,
    273319, 83071, 44874, 286961, 131678, 131726, 304401, 389145, 268626, 17860, 179100, 4742,
    143447, 152615, 189903, 267893, 159490, 304533, 66614, 83713, 96964, 137501, 144224, 152007,
    117099, 41210, 15838, 212662, 55406, 132544, 62445, 144421, 137546, 273590, 140518, 56170,
    14661, 278239, 206151, 40475, 259290, 5087, 128949, 47156, 340811, 200758, 153067, 16292,
    66625, 186067, 330012, 35272, 299330, 322535, 110018, 325663, 361617, 46813, 49762, 63236,
    40726, 256057, 54572, 341082, 272891, 125753, 304107, 72230, 116806, 164480, 291014, 212202,
    300434, 170228, 176064, 143828, 250418, 44245, 221382, 110126, 126109, 280109, 151685, 294570,
    338125, 109571, 236657, 96816, 273103, 170062, 65100, 223399, 222971, 50831, 102191, 241281,
    101456, 304484, 82640, 4766, 131039, 304872, 102221, 143502, 280158, 206058, 140920, 255850,
    159487, 3438, 181099, 83732, 304586, 149292, 83807, 294911, 282250, 15723, 309177, 14563,
    152816, 113431, 85124, 56090, 178155, 343882, 18095, 405081, 181546, 290037, 85279, 293693,
    17438, 206765, 320676, 237189, 337895, 237221, 84085, 153539, 331334, 17520, 171257, 233832,
    229099, 158357, 17650, 193839, 143691, 302573, 363976, 322855, 376108, 16360, 161646, 3686,
    74246, 130558, 212191, 40164, 17853, 103778, 109806, 143845, 229693, 290880, 17888, 42830,
    304782, 197638, 364416, 102143, 40833, 262057, 286984, 48634, 84634, 15200, 96832, 40902,
    130783, 223425, 229700, 376092, 278168, 126211, 304348, 17147, 382939, 131106, 170497, 319508,
    310287, 117150, 178198, 312170, 17359, 102250, 140501, 36776, 271575, 241016, 131260, 288129,
    153478, 152917, 31754, 176974, 218471, 220859, 319369, 291716, 55530, 117302, 181176, 302544,
    62515, 248611, 43308, 241431, 208971, 356719, 340536, 317871, 85936, 218535, 402685, 190629,
    351116, 415919, 381519, 396042]
private theorem eq15c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (2, 1, -1) (0, 1, 1)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [381536, 364315, 18279, 400928, 18324, 132901, 133007, 113741, 369604, 355442, 293045, 416795,
    427767, 391584, 213029, 400961, 56566, 354215, 124010, 417036, 223740, 98657, 327543, 223746,
    383581, 144993, 5762, 118509, 402721, 393761, 223826, 237455, 251036, 282953, 18822, 86475,
    239987, 249649, 401085, 348897, 86851, 407858, 288669, 401095, 408756, 269002, 133584, 19558,
    360217, 209899, 380411, 305560, 171851, 19683, 195582, 138016, 309568, 213672, 213683, 213719,
    237775, 398767, 421398, 400177, 427781, 399720, 352353, 218970, 213760, 118668, 57417, 224055,
    381819, 124078, 20026, 401138, 382722, 271798, 202545, 323220, 87453, 20256, 32447, 256542,
    171931, 274670, 57569, 419989, 249689, 87536, 202683, 247423, 213971, 392291, 395187, 421935,
    416399, 32523, 230825, 422595, 6829, 365894, 6910, 396901, 283232, 127966, 224310, 87768,
    420351, 341592, 338304, 32620, 119032, 20707, 263587, 362805, 376430, 401186, 401214, 361325,
    388428, 392188, 20805, 166082, 296332, 310979, 164836, 74864, 236203, 98968, 391742, 291078,
    44946, 341695, 422633, 309760, 401227, 427800, 427811, 306184, 388472, 318187, 57969, 402220,
    183052, 102663, 385175, 352716, 343989, 236223, 224754, 183129, 255189, 367655, 344010,
    401339, 346961, 405983, 37116, 334281, 231389, 165066, 427837, 275299, 58385, 414281, 357399,
    410195, 252025, 283546, 21658, 401362, 420412, 401380, 395309, 7762, 328002, 407882, 408982,
    281412, 235597, 427843, 338771, 154655, 363116, 172850, 119687, 58721, 214615, 401406, 356063,
    343521, 281718, 406058, 224926, 173012, 326064, 58847, 154719, 234368, 332739, 89167, 33177,
    192351, 264161, 326952, 346400, 399815, 390119, 275662, 235329, 349286, 179747, 259312, 75776,
    338935, 427860, 394777, 332797, 361345, 313889, 257199, 363169, 377952, 376682, 296975,
    173326, 215086, 59344, 51823, 252216, 286549, 401675, 169322, 77611, 185044, 24695, 401688,
    232624, 401704, 24770, 156779, 24829, 376932, 146311, 146356, 134369, 77775, 141487, 265251,
    100152, 91970, 238623, 111132, 265267, 265309, 241977, 401744, 156894, 135188, 25607, 135211,
    216998, 401777, 258161, 377099, 401793, 289815, 217017, 409766, 360195, 279820, 217039,
    185468, 413656, 409529, 356609, 100284, 176706, 330713, 350122, 157318, 148531, 108253,
    271255, 401842, 165804, 422185, 138567, 135561, 298518, 241909, 48051, 353597, 233210, 384458,
    325555, 330938, 267601, 48077, 233309, 289926, 175480, 93363, 100370, 226168, 380991, 401911,
    279130, 355146, 401922, 333613, 334190, 377238, 227718, 350232, 350257, 239373, 226372,
    217332, 53348, 375584, 377272, 385067, 399615, 93818, 106949, 324994, 329603, 208100, 157675]
private theorem eq15c450 : m15c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (2, 1, -1) (0, 1,
  1) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (2, 1, -1) (0, 1, 1)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat := [9948]
private theorem eq16 : m15 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (4, 3, -1) (0, 1, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat := [9948]
private theorem eq17 : m15 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (4, 1, -3) (0, 1, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 24 30 m17 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat := [9948]
private theorem eq18 : m15 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (4, 3, -3) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [9948]
private theorem eq19 : m15 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (4, 1, -1) (0, 1, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c20c0 : List Nat :=
  [48109, 69608, 26623, 63059, 48448, 157773, 43845, 10063, 169430, 293735, 26758, 124490, 94030,
    63152, 94412, 78894, 268009, 129691, 34676, 38916, 44552, 26712, 66881, 142061, 79025, 34773,
    293746, 107005, 45769, 27140, 61582, 39301, 115462, 179231, 94511, 293810, 79781, 11007,
    45957, 27476, 125623, 217535, 240707, 70062, 10525, 293852, 147192, 136382, 68992, 193372,
    725, 27330, 217488, 10787, 247669, 210776, 27821, 64708, 54011, 282359, 11732, 163058, 193483,
    235409, 79676, 222553, 79820, 53705, 80016, 365057, 312828, 163084, 243502, 11777, 334911,
    169551, 129807, 369104, 11269, 412976, 11695, 38975, 45377, 39868, 49593, 35216, 29282, 1165,
    150756, 12075, 29253, 300364, 63319, 142830, 136436, 42644, 62102, 163873, 100903, 160788,
    53800, 268478, 127392, 35076, 35088, 95646, 127416, 28323, 112546, 101022, 268098, 293881,
    11433, 254339, 112565, 282368, 242395, 62123, 148727, 292427, 180338, 40638, 80725, 180584,
    321430, 64850, 178958, 177344, 116315, 128806, 158574, 129975, 138746, 3754, 243324, 30736,
    189624, 260093, 211614, 3801, 198643, 354386, 299340, 38160, 54797, 200872, 82841, 222746,
    127771, 71799, 236516, 40033, 50515, 367331, 2216, 340650, 127561, 293512, 291557, 242323,
    116382, 303160, 4038, 65321, 200283, 30951, 346180, 169756, 82428, 159141, 29835, 270805,
    284726, 12485, 164227, 73148, 200372, 206618, 54048, 218187, 272537, 39894, 112407, 96219,
    376060, 36124, 308905, 114931, 29482, 286927, 36180, 103572, 142936, 280112, 197406, 198555,
    281496, 55659, 29708, 109524, 117443, 255739, 379760, 163156, 54543, 38333, 350470, 254510,
    312852, 72070, 201707, 223652, 123670, 326521, 226861, 167372, 82486, 270920, 131902, 96816,
    40246, 123420, 55795, 212523, 273420, 188469, 129213, 130835, 259272, 236713, 65519, 239890,
    201279, 132006, 304503, 280996, 4480, 64199, 159381, 338269, 170916, 5557, 405279, 187138,
    346285, 303285, 312170, 140501, 178216, 206065, 56155, 31754, 131300, 288341, 16153, 51185,
    63476, 181176, 322840, 229099, 51204, 137643, 147571, 248078, 179952, 178232, 267204, 208312,
    158885, 1562, 223109, 189648, 313152, 2207, 117971, 97584, 5341, 272809, 29769, 128875, 50158,
    81528, 12564, 82475, 217702, 226594, 130621, 229885, 223346, 254947, 217990, 40825, 143845,
    15072, 110126, 268626, 273053, 150095, 270019, 217857, 241343, 84615, 127880, 65055, 97877,
    176148, 65100, 273398, 73488, 188354, 382690, 300496, 329654, 105492, 163220, 285732, 116984,
    339681, 65490, 294797, 167496, 187173, 383526, 65208, 85689, 117784, 137301, 255339, 180686,
    343709, 117004, 73753, 180714, 252797, 31418, 200456, 187194, 72636, 4588, 14536, 268396,
    55183, 209645, 98200, 46632, 144304, 212654, 164409, 171026, 303203, 102294, 166457, 190315,
    424252, 152913, 14661, 56183, 291718, 229627, 137623, 85422, 201441, 117288, 102329, 159546,
    346795, 248611, 132735, 131424, 3633, 112859, 322817, 103876, 97236, 97255, 103462, 130590,
    233722, 97665, 371603, 189757, 179474, 127572, 262344, 143906, 249586, 83251, 16557, 284778,
    261995, 212488, 164556, 304748, 273076, 102082, 223360, 116527, 223399, 102156, 116973,
    193628, 326646, 117696, 278207, 290195, 117820, 4526, 280489, 371577, 179405, 362006, 48661,
    56489, 293693, 255970, 206088, 273590, 242925, 208958, 261844, 84137, 304357, 67607, 233832,
    193839, 47156, 159552, 383032, 340811, 362198, 270841, 220870, 273634, 282479, 304656, 334920,
    16292, 107569, 348740, 153610, 310305, 149415, 181784, 365525, 398609, 295106, 85955, 415919,
    381519, 141100]
private theorem eq20c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (2, -1, 1) (0, 1, 1)
  c20c0 = m20c0 := by decide +kernel
private noncomputable def c20c450 : List Nat :=
  [18275, 218607, 415324, 273836, 352041, 421570, 195474, 196735, 132900, 352107, 330025, 181989,
    98575, 190872, 418697, 388334, 250947, 376138, 335724, 196795, 282889, 373934, 110426, 124011,
    343781, 383577, 56706, 47246, 316585, 197857, 56779, 402721, 393761, 213188, 427886, 313249,
    262764, 372601, 113882, 426409, 221643, 251092, 427889, 253017, 422242, 268952, 427909,
    415078, 201904, 69105, 249071, 241459, 375487, 19169, 323107, 422112, 133655, 427596, 288748,
    402769, 237775, 344724, 288779, 402797, 19901, 235033, 202333, 19921, 411233, 98786, 57417,
    327677, 381831, 332092, 274604, 344777, 224139, 142527, 209987, 32370, 380429, 271044, 230739,
    124118, 197912, 139696, 146128, 409877, 229145, 395772, 230786, 335246, 202683, 213962, 41539,
    219096, 371895, 195621, 6829, 20413, 134020, 87683, 336074, 399762, 118924, 271121, 242576,
    242989, 187931, 231895, 99288, 237861, 155109, 328382, 364071, 313966, 385753, 89875, 76254,
    412182, 120537, 391865, 167962, 402865, 427930, 114493, 173675, 309938, 8384, 301134, 343562,
    173733, 285848, 166908, 283927, 382204, 23014, 297154, 8589, 392338, 339955, 245918, 264397,
    184167, 369968, 420096, 76576, 292365, 51681, 360878, 264438, 90506, 363350, 245976, 194918,
    345405, 173939, 342190, 380816, 402929, 360913, 210326, 353216, 422344, 380836, 402958,
    238454, 169311, 169024, 289464, 241768, 155808, 241803, 215679, 318611, 276241, 184365,
    249230, 155931, 257445, 424769, 23577, 342307, 121131, 410415, 396216, 246220, 328940, 328946,
    371762, 63880, 297485, 232307, 215987, 216013, 423419, 340303, 91171, 398401, 387254, 24149,
    207778, 425219, 324440, 400210, 236226, 399957, 91413, 276700, 265011, 165930, 216161, 349821,
    399275, 314317, 62818, 91517, 91564, 204294, 347762, 121693, 24477, 216259, 184952, 423827,
    225637, 9908, 9925, 114796, 77947, 403058, 416716, 232737, 265377, 280042, 174975, 42256,
    372126, 301741, 246609, 387965, 354309, 279507, 404710, 92309, 258991, 370374, 379354, 42320,
    403106, 242906, 148440, 425769, 257910, 232789, 345789, 403897, 240282, 292071, 232850, 52171,
    271945, 254259, 409388, 253860, 122280, 149741, 336991, 66754, 324732, 403143, 335357, 279746,
    135026, 135041, 78374, 378280, 92703, 42407, 399465, 78489, 284421, 204682, 141647, 396581,
    427951, 33940, 239229, 135609, 353581, 125462, 371849, 427956, 405255, 233280, 62998, 382914,
    26106, 382614, 324851, 377238, 389711, 233388, 247000, 324922, 34244, 226372, 160621, 26229,
    205184, 359315, 249464, 354922, 217377, 260554, 205200, 258355, 357711, 141951, 220052, 26376,
    350833, 398280, 271291, 298852, 355173, 123019, 426453, 136207, 169160, 157633]
private theorem eq20c450 : m20c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (2, -1, 1) (0, 1,
  1) c20c450 = m20 := by decide +kernel
private theorem eq20 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (2, -1, 1) (0, 1, 1)
  (c20c0 ++ c20c450) = m20 := (fastChain eq20c0 eq20c450)
private noncomputable def c21 : List Nat := [9950]
private theorem eq21 : m20 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (4, -1, 3) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat := [9950]
private theorem eq22 : m20 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (4, -3, 1) (0, 1, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 24 30 m22 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat := [9950]
private theorem eq23 : m20 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (4, -1, 1) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 24 30 m23 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [9950]
private theorem eq24 : m20 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (4, -3, 3) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R05.flagTab = true := by decide +kernel

private theorem done1 : Certified 23 29 dirs23 dirs29 (2,5,5) (2,1,1) (0,1,1) R05.union m0 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq1
    sp1
private theorem done4 : Certified 23 29 dirs23 dirs29 (2,5,5) (8,-1,-1) (0,1,1) R05.union m3 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (2,5,5) (8,-3,-3) (0,1,1) R05.union m3 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (2,5,5) (8,-1,-3) (0,1,1) R05.union m3 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq6
    sp6
private theorem done7 : Certified 23 29 dirs23 dirs29 (2,5,5) (8,-3,-1) (0,1,1) R05.union m3 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq7
    sp7
private theorem done3 : Certified 23 29 dirs23 dirs29 (2,5,5) (4,-1,-1) (0,1,1) R05.union m2 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq3 done4 done5 done6
    done7
private theorem done9 : Certified 23 29 dirs23 dirs29 (2,5,5) (8,-5,-5) (0,1,1) R05.union m8 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (2,5,5) (8,-7,-7) (0,1,1) R05.union m8 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (2,5,5) (8,-5,-7) (0,1,1) R05.union m8 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq11
    sp11
private theorem done12 : Certified 23 29 dirs23 dirs29 (2,5,5) (8,-7,-5) (0,1,1) R05.union m8 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq12
    sp12
private theorem done8 : Certified 23 29 dirs23 dirs29 (2,5,5) (4,-3,-3) (0,1,1) R05.union m2 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq8 done9 done10
    done11 done12
private theorem done13 : Certified 23 29 dirs23 dirs29 (2,5,5) (4,-1,-3) (0,1,1) R05.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (2,5,5) (4,-3,-1) (0,1,1) R05.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq14
    sp14
private theorem done2 : Certified 23 29 dirs23 dirs29 (2,5,5) (2,-1,-1) (0,1,1) R05.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done8
    done13 done14
private theorem done16 : Certified 23 29 dirs23 dirs29 (2,5,5) (4,3,-1) (0,1,1) R05.union m15 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq16
    sp16
private theorem done17 : Certified 23 29 dirs23 dirs29 (2,5,5) (4,1,-3) (0,1,1) R05.union m15 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq17
    sp17
private theorem done18 : Certified 23 29 dirs23 dirs29 (2,5,5) (4,3,-3) (0,1,1) R05.union m15 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (2,5,5) (4,1,-1) (0,1,1) R05.union m15 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq19
    sp19
private theorem done15 : Certified 23 29 dirs23 dirs29 (2,5,5) (2,1,-1) (0,1,1) R05.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done17
    done18 done19
private theorem done21 : Certified 23 29 dirs23 dirs29 (2,5,5) (4,-1,3) (0,1,1) R05.union m20 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq21
    sp21
private theorem done22 : Certified 23 29 dirs23 dirs29 (2,5,5) (4,-3,1) (0,1,1) R05.union m20 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq22
    sp22
private theorem done23 : Certified 23 29 dirs23 dirs29 (2,5,5) (4,-1,1) (0,1,1) R05.union m20 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq23
    sp23
private theorem done24 : Certified 23 29 dirs23 dirs29 (2,5,5) (4,-3,3) (0,1,1) R05.union m20 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq24
    sp24
private theorem done20 : Certified 23 29 dirs23 dirs29 (2,5,5) (2,-1,1) (0,1,1) R05.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq20 done21 done22
    done23 done24
private theorem done0 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,0,0) (0,1,1) R05.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2
    done15 done20

theorem complete : Certified 23 29 dirs23 dirs29 (2,5,5) (1,0,0) (0,1,1) R05.union 0 :=
  done0

end Sun273568.Quad.Geo8.R05.PosX
