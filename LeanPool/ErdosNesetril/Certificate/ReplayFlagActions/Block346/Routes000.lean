/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block346.RouteNumerics
public import LeanPool.ErdosNesetril.Certificate.ReplayNumericPackedRoutes
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
meta import LeanPool.ErdosNesetril.Replay.RouteLiteral
public import LeanPool.ErdosNesetril.Replay.RouteScan346350
public import LeanPool.ErdosNesetril.Certificate.ReplayEitherGluing
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block346.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplate

/-! Verify the flag representatives and action routes used to replay the gluing sums for block
346. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block346.PackedCoordinates -/
section
namespace EN.Certificate.ReplayFlagActions.Block346



open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The packed images of flag positions under each generating action. -/
def packedImages : Fin 2 → ℕ := ![
    (certificateNumeral% "183234630474312658569090145139017572681759174800013557145986848468963\
    9764587516599576685318442967978870792342184293012921648421480516513365505601041141284466\
    2386959115747886181586489180812390720350420342792366454259114870449562857679010837206111\
    4185238862261477128643916155426942102486284575830291674453968743826947624076493723157411\
    8067249517701275815498784689772223521032781524678208862666626168868097632006309101817275\
    5015999186563937464679468165213312101922824561800526641868636561106854289384060420681263\
    5769190596689608553824763560322593612111982925428115318613000342268170109117481202385361\
    2771523218388270912659809026121812103974691088385326384609991538793467366097963692202697\
    7621382740984293248987857315776702522615645562336951414848508535221581141240752812292095\
    6420634881865842565166781401887348015774268777649753930207376157963834860275051393194757\
    4211123332710111680034857936938691106888310118825161392129")
    ,
    (certificateNumeral% "183235685171468869653847565528624867332851497569386376024357731091432\
    5354559642726575787092103256136410680783057226144592354416025320108041123576582775701795\
    4693066611230231564510639117394030539253089474673625494084688536771919220830740030387525\
    8366375644262279520357525508651466101037502934096659168597733203692641437259991996924621\
    0257528941230703224101461845563429683184738195279212470103185153365356142236527822912090\
    1722395194016808256230684672999891590589422111321546807702577544212424498668945836154860\
    1029783118280959879582634533070365661531629832589066528038864708081359906968900590771679\
    2628451920103667896523903197355051835107164631338211308546695899977431510892653531220081\
    2943069837237497058830873310483919268678291672897181668522349119866174383526900102700828\
    5021939916417572370586240820944848176046021212056215942686939547278835292641893240109338\
    1665305677841122721798080416569672337489705306047068243971")]

theorem packedPart0 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (0 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (0 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (0 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart1 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (1 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (1 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (1 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart2 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (2 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (2 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (2 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart3 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (3 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (3 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (3 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart4 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (4 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (4 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (4 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart5 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (5 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (5 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (5 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart6 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (6 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (6 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (6 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart7 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (7 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (7 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (7 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart8 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (8 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (8 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (8 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart9 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (9 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (9 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (9 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart10 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (10 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (10 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (10 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart11 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (11 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (11 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (11 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart12 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (12 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (12 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (12 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart13 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (13 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (13 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (13 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart14 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (14 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (14 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (14 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart15 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (15 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (15 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (15 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart16 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (16 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (16 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (16 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart17 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (17 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (17 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (17 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart18 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (18 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (18 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (18 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart19 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (19 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (19 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (19 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart20 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (20 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (20 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (20 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel
theorem packedPart21 :
    ∀ (g : Fin 2) (i : Fin (indexSliceWidth 339 (21 : Fin ((339 + 15) / 16)))),
      packedImage 9 (packedImages g) (indexFromSlice (21 : Fin ((339 + 15) / 16)) i).val =
        (imageTable g)[(indexFromSlice (21 : Fin ((339 + 15) / 16)) i).val]! := by decide +kernel

theorem packedImages_eq (g : Fin 2) : ∀ i : Fin 339,
    packedImage 9 (packedImages g) i.val = (imageTable g)[i.val]! := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact packedPart0 g
  · exact packedPart1 g
  · exact packedPart2 g
  · exact packedPart3 g
  · exact packedPart4 g
  · exact packedPart5 g
  · exact packedPart6 g
  · exact packedPart7 g
  · exact packedPart8 g
  · exact packedPart9 g
  · exact packedPart10 g
  · exact packedPart11 g
  · exact packedPart12 g
  · exact packedPart13 g
  · exact packedPart14 g
  · exact packedPart15 g
  · exact packedPart16 g
  · exact packedPart17 g
  · exact packedPart18 g
  · exact packedPart19 g
  · exact packedPart20 g
  · exact packedPart21 g

end EN.Certificate.ReplayFlagActions.Block346
end

/- EN.Certificate.ReplayFlagActions.Block346.Routes000 -/
section
namespace EN.Certificate.ReplayFlagActions.Block346


/-- Decode a coordinate page without stepping over each earlier page. -/
def coordinatePage (q : ℕ) : Array (ℕ × ℕ) :=
  (if q < 244 then (if q < 122 then (if q < 61 then (if q < 30 then (if q < 15 then (if q < 7
    then (if q < 3 then (if q < 1 then points0000 else (if q < 2 then points0032 else
    points0064)) else (if q < 5 then (if q < 4 then points0096 else points0128) else (if q < 6
    then points0160 else points0192))) else (if q < 11 then (if q < 9 then (if q < 8 then
    points0224 else points0256) else (if q < 10 then points0288 else points0320)) else (if q <
    13 then (if q < 12 then points0352 else points0384) else (if q < 14 then points0416 else
    points0448)))) else (if q < 22 then (if q < 18 then (if q < 16 then points0480 else (if q <
    17 then points0512 else points0544)) else (if q < 20 then (if q < 19 then points0576 else
    points0608) else (if q < 21 then points0640 else points0672))) else (if q < 26 then (if q <
    24 then (if q < 23 then points0704 else points0736) else (if q < 25 then points0768 else
    points0800)) else (if q < 28 then (if q < 27 then points0832 else points0864) else (if q <
    29 then points0896 else points0928))))) else (if q < 45 then (if q < 37 then (if q < 33 then
    (if q < 31 then points0960 else (if q < 32 then points0992 else points1024)) else (if q < 35
    then (if q < 34 then points1056 else points1088) else (if q < 36 then points1120 else
    points1152))) else (if q < 41 then (if q < 39 then (if q < 38 then points1184 else
    points1216) else (if q < 40 then points1248 else points1280)) else (if q < 43 then (if q <
    42 then points1312 else points1344) else (if q < 44 then points1376 else points1408)))) else
    (if q < 53 then (if q < 49 then (if q < 47 then (if q < 46 then points1440 else points1472)
    else (if q < 48 then points1504 else points1536)) else (if q < 51 then (if q < 50 then
    points1568 else points1600) else (if q < 52 then points1632 else points1664))) else (if q <
    57 then (if q < 55 then (if q < 54 then points1696 else points1728) else (if q < 56 then
    points1760 else points1792)) else (if q < 59 then (if q < 58 then points1824 else
    points1856) else (if q < 60 then points1888 else points1920)))))) else (if q < 91 then (if q
    < 76 then (if q < 68 then (if q < 64 then (if q < 62 then points1952 else (if q < 63 then
    points1984 else points2016)) else (if q < 66 then (if q < 65 then points2048 else
    points2080) else (if q < 67 then points2112 else points2144))) else (if q < 72 then (if q <
    70 then (if q < 69 then points2176 else points2208) else (if q < 71 then points2240 else
    points2272)) else (if q < 74 then (if q < 73 then points2304 else points2336) else (if q <
    75 then points2368 else points2400)))) else (if q < 83 then (if q < 79 then (if q < 77 then
    points2432 else (if q < 78 then points2464 else points2496)) else (if q < 81 then (if q < 80
    then points2528 else points2560) else (if q < 82 then points2592 else points2624))) else (if
    q < 87 then (if q < 85 then (if q < 84 then points2656 else points2688) else (if q < 86 then
    points2720 else points2752)) else (if q < 89 then (if q < 88 then points2784 else
    points2816) else (if q < 90 then points2848 else points2880))))) else (if q < 106 then (if q
    < 98 then (if q < 94 then (if q < 92 then points2912 else (if q < 93 then points2944 else
    points2976)) else (if q < 96 then (if q < 95 then points3008 else points3040) else (if q <
    97 then points3072 else points3104))) else (if q < 102 then (if q < 100 then (if q < 99 then
    points3136 else points3168) else (if q < 101 then points3200 else points3232)) else (if q <
    104 then (if q < 103 then points3264 else points3296) else (if q < 105 then points3328 else
    points3360)))) else (if q < 114 then (if q < 110 then (if q < 108 then (if q < 107 then
    points3392 else points3424) else (if q < 109 then points3456 else points3488)) else (if q <
    112 then (if q < 111 then points3520 else points3552) else (if q < 113 then points3584 else
    points3616))) else (if q < 118 then (if q < 116 then (if q < 115 then points3648 else
    points3680) else (if q < 117 then points3712 else points3744)) else (if q < 120 then (if q <
    119 then points3776 else points3808) else (if q < 121 then points3840 else points3872)))))))
    else (if q < 183 then (if q < 152 then (if q < 137 then (if q < 129 then (if q < 125 then
    (if q < 123 then points3904 else (if q < 124 then points3936 else points3968)) else (if q <
    127 then (if q < 126 then points4000 else points4032) else (if q < 128 then points4064 else
    points4096))) else (if q < 133 then (if q < 131 then (if q < 130 then points4128 else
    points4160) else (if q < 132 then points4192 else points4224)) else (if q < 135 then (if q <
    134 then points4256 else points4288) else (if q < 136 then points4320 else points4352))))
    else (if q < 144 then (if q < 140 then (if q < 138 then points4384 else (if q < 139 then
    points4416 else points4448)) else (if q < 142 then (if q < 141 then points4480 else
    points4512) else (if q < 143 then points4544 else points4576))) else (if q < 148 then (if q
    < 146 then (if q < 145 then points4608 else points4640) else (if q < 147 then points4672
    else points4704)) else (if q < 150 then (if q < 149 then points4736 else points4768) else
    (if q < 151 then points4800 else points4832))))) else (if q < 167 then (if q < 159 then (if
    q < 155 then (if q < 153 then points4864 else (if q < 154 then points4896 else points4928))
    else (if q < 157 then (if q < 156 then points4960 else points4992) else (if q < 158 then
    points5024 else points5056))) else (if q < 163 then (if q < 161 then (if q < 160 then
    points5088 else points5120) else (if q < 162 then points5152 else points5184)) else (if q <
    165 then (if q < 164 then points5216 else points5248) else (if q < 166 then points5280 else
    points5312)))) else (if q < 175 then (if q < 171 then (if q < 169 then (if q < 168 then
    points5344 else points5376) else (if q < 170 then points5408 else points5440)) else (if q <
    173 then (if q < 172 then points5472 else points5504) else (if q < 174 then points5536 else
    points5568))) else (if q < 179 then (if q < 177 then (if q < 176 then points5600 else
    points5632) else (if q < 178 then points5664 else points5696)) else (if q < 181 then (if q <
    180 then points5728 else points5760) else (if q < 182 then points5792 else points5824))))))
    else (if q < 213 then (if q < 198 then (if q < 190 then (if q < 186 then (if q < 184 then
    points5856 else (if q < 185 then points5888 else points5920)) else (if q < 188 then (if q <
    187 then points5952 else points5984) else (if q < 189 then points6016 else points6048)))
    else (if q < 194 then (if q < 192 then (if q < 191 then points6080 else points6112) else (if
    q < 193 then points6144 else points6176)) else (if q < 196 then (if q < 195 then points6208
    else points6240) else (if q < 197 then points6272 else points6304)))) else (if q < 205 then
    (if q < 201 then (if q < 199 then points6336 else (if q < 200 then points6368 else
    points6400)) else (if q < 203 then (if q < 202 then points6432 else points6464) else (if q <
    204 then points6496 else points6528))) else (if q < 209 then (if q < 207 then (if q < 206
    then points6560 else points6592) else (if q < 208 then points6624 else points6656)) else (if
    q < 211 then (if q < 210 then points6688 else points6720) else (if q < 212 then points6752
    else points6784))))) else (if q < 228 then (if q < 220 then (if q < 216 then (if q < 214
    then points6816 else (if q < 215 then points6848 else points6880)) else (if q < 218 then (if
    q < 217 then points6912 else points6944) else (if q < 219 then points6976 else points7008)))
    else (if q < 224 then (if q < 222 then (if q < 221 then points7040 else points7072) else (if
    q < 223 then points7104 else points7136)) else (if q < 226 then (if q < 225 then points7168
    else points7200) else (if q < 227 then points7232 else points7264)))) else (if q < 236 then
    (if q < 232 then (if q < 230 then (if q < 229 then points7296 else points7328) else (if q <
    231 then points7360 else points7392)) else (if q < 234 then (if q < 233 then points7424 else
    points7456) else (if q < 235 then points7488 else points7520))) else (if q < 240 then (if q
    < 238 then (if q < 237 then points7552 else points7584) else (if q < 239 then points7616
    else points7648)) else (if q < 242 then (if q < 241 then points7680 else points7712) else
    (if q < 243 then points7744 else points7776)))))))) else (if q < 366 then (if q < 305 then
    (if q < 274 then (if q < 259 then (if q < 251 then (if q < 247 then (if q < 245 then
    points7808 else (if q < 246 then points7840 else points7872)) else (if q < 249 then (if q <
    248 then points7904 else points7936) else (if q < 250 then points7968 else points8000)))
    else (if q < 255 then (if q < 253 then (if q < 252 then points8032 else points8064) else (if
    q < 254 then points8096 else points8128)) else (if q < 257 then (if q < 256 then points8160
    else points8192) else (if q < 258 then points8224 else points8256)))) else (if q < 266 then
    (if q < 262 then (if q < 260 then points8288 else (if q < 261 then points8320 else
    points8352)) else (if q < 264 then (if q < 263 then points8384 else points8416) else (if q <
    265 then points8448 else points8480))) else (if q < 270 then (if q < 268 then (if q < 267
    then points8512 else points8544) else (if q < 269 then points8576 else points8608)) else (if
    q < 272 then (if q < 271 then points8640 else points8672) else (if q < 273 then points8704
    else points8736))))) else (if q < 289 then (if q < 281 then (if q < 277 then (if q < 275
    then points8768 else (if q < 276 then points8800 else points8832)) else (if q < 279 then (if
    q < 278 then points8864 else points8896) else (if q < 280 then points8928 else points8960)))
    else (if q < 285 then (if q < 283 then (if q < 282 then points8992 else points9024) else (if
    q < 284 then points9056 else points9088)) else (if q < 287 then (if q < 286 then points9120
    else points9152) else (if q < 288 then points9184 else points9216)))) else (if q < 297 then
    (if q < 293 then (if q < 291 then (if q < 290 then points9248 else points9280) else (if q <
    292 then points9312 else points9344)) else (if q < 295 then (if q < 294 then points9376 else
    points9408) else (if q < 296 then points9440 else points9472))) else (if q < 301 then (if q
    < 299 then (if q < 298 then points9504 else points9536) else (if q < 300 then points9568
    else points9600)) else (if q < 303 then (if q < 302 then points9632 else points9664) else
    (if q < 304 then points9696 else points9728)))))) else (if q < 335 then (if q < 320 then (if
    q < 312 then (if q < 308 then (if q < 306 then points9760 else (if q < 307 then points9792
    else points9824)) else (if q < 310 then (if q < 309 then points9856 else points9888) else
    (if q < 311 then points9920 else points9952))) else (if q < 316 then (if q < 314 then (if q
    < 313 then points9984 else points10016) else (if q < 315 then points10048 else points10080))
    else (if q < 318 then (if q < 317 then points10112 else points10144) else (if q < 319 then
    points10176 else points10208)))) else (if q < 327 then (if q < 323 then (if q < 321 then
    points10240 else (if q < 322 then points10272 else points10304)) else (if q < 325 then (if q
    < 324 then points10336 else points10368) else (if q < 326 then points10400 else
    points10432))) else (if q < 331 then (if q < 329 then (if q < 328 then points10464 else
    points10496) else (if q < 330 then points10528 else points10560)) else (if q < 333 then (if
    q < 332 then points10592 else points10624) else (if q < 334 then points10656 else
    points10688))))) else (if q < 350 then (if q < 342 then (if q < 338 then (if q < 336 then
    points10720 else (if q < 337 then points10752 else points10784)) else (if q < 340 then (if q
    < 339 then points10816 else points10848) else (if q < 341 then points10880 else
    points10912))) else (if q < 346 then (if q < 344 then (if q < 343 then points10944 else
    points10976) else (if q < 345 then points11008 else points11040)) else (if q < 348 then (if
    q < 347 then points11072 else points11104) else (if q < 349 then points11136 else
    points11168)))) else (if q < 358 then (if q < 354 then (if q < 352 then (if q < 351 then
    points11200 else points11232) else (if q < 353 then points11264 else points11296)) else (if
    q < 356 then (if q < 355 then points11328 else points11360) else (if q < 357 then
    points11392 else points11424))) else (if q < 362 then (if q < 360 then (if q < 359 then
    points11456 else points11488) else (if q < 361 then points11520 else points11552)) else (if
    q < 364 then (if q < 363 then points11584 else points11616) else (if q < 365 then
    points11648 else points11680))))))) else (if q < 427 then (if q < 396 then (if q < 381 then
    (if q < 373 then (if q < 369 then (if q < 367 then points11712 else (if q < 368 then
    points11744 else points11776)) else (if q < 371 then (if q < 370 then points11808 else
    points11840) else (if q < 372 then points11872 else points11904))) else (if q < 377 then (if
    q < 375 then (if q < 374 then points11936 else points11968) else (if q < 376 then
    points12000 else points12032)) else (if q < 379 then (if q < 378 then points12064 else
    points12096) else (if q < 380 then points12128 else points12160)))) else (if q < 388 then
    (if q < 384 then (if q < 382 then points12192 else (if q < 383 then points12224 else
    points12256)) else (if q < 386 then (if q < 385 then points12288 else points12320) else (if
    q < 387 then points12352 else points12384))) else (if q < 392 then (if q < 390 then (if q <
    389 then points12416 else points12448) else (if q < 391 then points12480 else points12512))
    else (if q < 394 then (if q < 393 then points12544 else points12576) else (if q < 395 then
    points12608 else points12640))))) else (if q < 411 then (if q < 403 then (if q < 399 then
    (if q < 397 then points12672 else (if q < 398 then points12704 else points12736)) else (if q
    < 401 then (if q < 400 then points12768 else points12800) else (if q < 402 then points12832
    else points12864))) else (if q < 407 then (if q < 405 then (if q < 404 then points12896 else
    points12928) else (if q < 406 then points12960 else points12992)) else (if q < 409 then (if
    q < 408 then points13024 else points13056) else (if q < 410 then points13088 else
    points13120)))) else (if q < 419 then (if q < 415 then (if q < 413 then (if q < 412 then
    points13152 else points13184) else (if q < 414 then points13216 else points13248)) else (if
    q < 417 then (if q < 416 then points13280 else points13312) else (if q < 418 then
    points13344 else points13376))) else (if q < 423 then (if q < 421 then (if q < 420 then
    points13408 else points13440) else (if q < 422 then points13472 else points13504)) else (if
    q < 425 then (if q < 424 then points13536 else points13568) else (if q < 426 then
    points13600 else points13632)))))) else (if q < 457 then (if q < 442 then (if q < 434 then
    (if q < 430 then (if q < 428 then points13664 else (if q < 429 then points13696 else
    points13728)) else (if q < 432 then (if q < 431 then points13760 else points13792) else (if
    q < 433 then points13824 else points13856))) else (if q < 438 then (if q < 436 then (if q <
    435 then points13888 else points13920) else (if q < 437 then points13952 else points13984))
    else (if q < 440 then (if q < 439 then points14016 else points14048) else (if q < 441 then
    points14080 else points14112)))) else (if q < 449 then (if q < 445 then (if q < 443 then
    points14144 else (if q < 444 then points14176 else points14208)) else (if q < 447 then (if q
    < 446 then points14240 else points14272) else (if q < 448 then points14304 else
    points14336))) else (if q < 453 then (if q < 451 then (if q < 450 then points14368 else
    points14400) else (if q < 452 then points14432 else points14464)) else (if q < 455 then (if
    q < 454 then points14496 else points14528) else (if q < 456 then points14560 else
    points14592))))) else (if q < 472 then (if q < 464 then (if q < 460 then (if q < 458 then
    points14624 else (if q < 459 then points14656 else points14688)) else (if q < 462 then (if q
    < 461 then points14720 else points14752) else (if q < 463 then points14784 else
    points14816))) else (if q < 468 then (if q < 466 then (if q < 465 then points14848 else
    points14880) else (if q < 467 then points14912 else points14944)) else (if q < 470 then (if
    q < 469 then points14976 else points15008) else (if q < 471 then points15040 else
    points15072)))) else (if q < 480 then (if q < 476 then (if q < 474 then (if q < 473 then
    points15104 else points15136) else (if q < 475 then points15168 else points15200)) else (if
    q < 478 then (if q < 477 then points15232 else points15264) else (if q < 479 then
    points15296 else points15328))) else (if q < 484 then (if q < 482 then (if q < 481 then
    points15360 else points15392) else (if q < 483 then points15424 else points15456)) else (if
    q < 486 then (if q < 485 then points15488 else points15520) else (if q < 487 then
    points15552 else points15584)))))))))

theorem coordinatePage_table : (List.range 488).map coordinatePage = numericPages.toList := by
  checked_rfl

/-- Look up the array of representative coordinates for a given page. -/
def coordinateLookup (q : ℕ) : Option (Array (ℕ × ℕ)) :=
  if q < 488 then some (coordinatePage q) else none

theorem coordinateLookup_eq (q : ℕ) : numericPages[q]? = coordinateLookup q := by
  have h := congrArg (fun xs => xs[q]?) coordinatePage_table
  simp only [List.getElem?_map, Array.getElem?_toList] at h
  unfold coordinateLookup
  by_cases hi : q < 488
  · rw [List.getElem?_range hi] at h
    exact h.symm.trans (by rw [ite_eq_left hi]; rfl)
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hi)] at h
    exact h.symm.trans (by rw [ite_eq_right hi]; rfl)

end EN.Certificate.ReplayFlagActions.Block346

section
section
namespace EN.Certificate.ReplayFlagActions.Block346


open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The flag-action routes for row index 000. -/
def RouteRow000 : Array (Route 2) := doubleRoutes% "0:;1:;2:;3:;4:;5:;6:;7:;8:;9:;10:;11:;12:;\
    13:;14:;15:;16:;17:;18:;19:;20:;21:;22:;23:;24:;25:;26:;27:;28:;29:;30:;31:;32:;33:;34:;35\
    :;36:;37:;38:;39:;40:;41:;42:;43:;44:;45:;46:;47:;48:;49:;50:;51:;52:;53:;54:;55:;56:;57:;\
    58:;59:;60:;61:;62:;63:;64:;65:;66:;67:;68:;69:;70:;71:;72:;73:;74:;75:;76:;77:;78:;79:;80\
    :;81:;82:;83:;84:;85:;86:;87:;88:;89:;90:;91:;92:;93:;94:;95:;96:;97:;98:;99:;100:;101:;10\
    2:;103:;104:;105:;106:;107:;108:;109:;110:;111:;112:;113:;114:;115:;116:;117:;118:;119:;12\
    0:;121:;122:;123:;124:;125:;126:;127:;128:;129:;130:;131:;132:;133:;134:;135:;136:;137:;13\
    8:;139:;140:;141:;142:;143:;144:;145:;146:;147:;148:;149:;150:;151:;152:;153:;154:;155:;15\
    6:;157:;158:;159:;160:;161:;162:;163:;164:;165:;166:;167:;168:;169:;170:;171:;172:;173:;17\
    4:;175:;176:;177:;178:;179:;180:;181:;182:;183:;184:;185:;186:;187:;188:;189:;190:;191:;19\
    2:;193:;194:;195:;196:;197:;198:;199:;200:;201:;202:;203:;204:;205:;206:;207:;208:;209:;21\
    0:;211:;212:;213:;214:;215:;216:;217:;218:;219:;220:;221:;222:;223:;224:;225:;226:;227:;22\
    8:;229:;230:;231:;232:;233:;234:;235:;236:;237:;238:;239:;240:;241:;242:;243:;244:;245:;24\
    6:;247:;248:;249:;250:;251:;252:;253:;254:;255:;256:;257:;258:;259:;260:;261:;262:;263:;26\
    4:;265:;266:;267:;268:;269:;270:;271:;272:;273:;274:;275:;276:;277:;278:;279:;280:;281:;28\
    2:;283:;284:;285:;286:;287:;288:;289:;290:;291:;292:;293:;294:;295:;296:;297:;298:;299:;30\
    0:;301:;302:;303:;304:;305:;306:;307:;308:;309:;310:;311:;312:;313:;314:;315:;316:;317:;31\
    8:;319:;320:;321:;322:;323:;324:;325:;326:;327:;328:;329:;330:;331:;332:;333:;334:;335:;33\
    6:;337:;338:"
/-- The recorded number of reversed routes for row 000. -/
def RouteRow000Reversals : ℕ := 0

/-- The route validity condition for a column of row 000. -/
abbrev RouteRow000Check (j : Fin 339) : Prop :=
  let route := (RouteRow000[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow000Reversals j.val == 1)
    (0, 0 + j.val) = true

theorem RouteRow000OK : ∀ j : Fin 339, RouteRow000Check j :=
  Scan346350.checkRow (w := 339) RouteRow000 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow000Reversals j == 1)
    (0, 0 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 002. -/
def RouteRow002 : Array (Route 2) := doubleRoutes% "339:;5:1;5:10;340:;341:;342:;343:;342:0;34\
    3:0;344:;345:;346:;347:;348:;347:0;348:0;349:;350:;351:;352:;353:;354:;353:0;354:0;355:;35\
    6:;357:;358:;357:0;358:0;359:;360:;361:;362:;363:;364:;364:0;365:;366:;367:;367:0;368:;369\
    :;370:;371:;372:;373:;374:;375:;376:;377:;378:;379:;380:;381:;382:;383:;384:;385:;386:;387\
    :;388:;389:;390:;391:;392:;393:;394:;395:;396:;397:;398:;399:;400:;401:;402:;403:;404:;405\
    :;406:;407:;408:;409:;410:;411:;412:;413:;373:0;374:0;371:0;372:0;375:0;376:0;379:0;380:0;\
    377:0;378:0;381:0;382:0;383:0;384:0;385:0;387:0;386:0;388:0;389:0;391:0;390:0;392:0;393:0;\
    394:0;396:0;395:0;397:0;399:0;398:0;400:0;401:0;402:0;403:0;405:0;404:0;406:0;407:0;409:0;\
    408:0;410:0;411:0;412:0;413:0;414:;414:0;415:;416:;416:0;417:;418:;419:;419:0;420:;420:0;4\
    21:;422:;423:;423:0;424:;425:;426:;426:0;427:;427:0;428:;429:;429:0;430:;431:;432:;433:;43\
    3:0;434:;434:0;435:;436:;437:;437:0;438:;439:;440:;441:;441:0;442:;443:;442:0;443:0;444:;4\
    45:;446:;447:;446:0;447:0;448:;449:;450:;451:;452:;453:;453:0;454:;455:;456:;456:0;457:;45\
    8:;459:;460:;460:0;461:;462:;462:0;463:;464:;465:;466:;467:;467:0;468:;469:;470:;470:0;471\
    :;472:;473:;474:;475:;476:;477:;478:;479:;480:;481:;482:;483:;484:;485:;486:;487:;488:;489\
    :;490:;491:;492:;493:;494:;495:;496:;497:;498:;499:;500:;501:;502:;503:;504:;505:;506:;507\
    :;508:;509:;510:;511:;512:;513:;514:;476:0;475:0;477:0;479:0;478:0;480:0;481:0;482:0;483:0\
    \x3b485:0;484:0;486:0;487:0;489:0;488:0;490:0;491:0;492:0;493:0;495:0;494:0;496:0;498:0;49\
    7:0;499:0;500:0;501:0;502:0;503:0;505:0;504:0;506:0;507:0;509:0;508:0;510:0;511:0;512:0;51\
    3:0;514:0;515:;515:0;516:;517:;517:0;518:;519:;520:;520:0;521:;522:;522:0;523:;524:;525:;5\
    25:0;526:;527:;528:;528:0;529:;530:;530:0;531:;532:;532:0;533:;534:;535:;536:;536:0;537:;5\
    38:;538:0;539:;540:;541:;541:0;542:;543:;544:;545:;545:0;546:"
/-- The recorded number of reversed routes for row 002. -/
def RouteRow002Reversals : ℕ := 6

/-- The route validity condition for a column of row 002. -/
abbrev RouteRow002Check (j : Fin 337) : Prop :=
  let route := (RouteRow002[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow002Reversals j.val == 1)
    (2, 2 + j.val) = true

theorem RouteRow002OK : ∀ j : Fin 337, RouteRow002Check j :=
  Scan346350.checkRow (w := 337) RouteRow002 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow002Reversals j == 1)
    (2, 2 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 006. -/
def RouteRow006 : Array (Route 2) := doubleRoutes% "547:;548:;549:;548:0;549:0;550:;551:;552:;\
    553:;554:;553:0;554:0;555:;556:;557:;558:;553:1;554:1;553:10;554:10;555:1;556:1;548:1;549:\
    1;548:10;549:10;550:1;551:1;552:1;557:1;558:1;559:;559:0;560:;561:;559:1;559:10;560:1;561:\
    1;562:;563:;564:;565:;566:;567:;568:;563:1;564:1;565:1;566:1;567:1;568:1;569:;570:;571:;57\
    2:;573:;574:;575:;576:;577:;578:;579:;580:;576:1;577:1;578:1;572:1;573:1;574:1;575:1;579:1\
    \x3b580:1;581:;582:;583:;584:;581:1;582:1;583:1;584:1;585:;586:;565:0;566:0;563:0;564:0;56\
    7:0;568:0;565:10;566:10;563:10;564:10;567:10;568:10;569:0;570:0;571:0;573:0;572:0;574:0;57\
    5:0;577:0;576:0;578:0;579:0;580:0;577:10;576:10;578:10;573:10;572:10;574:10;575:10;579:10;\
    580:10;582:0;581:0;583:0;584:0;582:10;581:10;583:10;584:10;585:0;586:0;587:;587:0;588:;587\
    :1;587:10;588:1;589:;590:;590:0;591:;591:0;592:;593:;594:;594:0;595:;596:;597:;597:0;594:1\
    \x3b594:10;595:1;591:1;591:10;592:1;593:1;596:1;597:1;597:10;598:;598:0;599:;600:;598:1;59\
    8:10;599:1;600:1;601:;602:;602:0;603:;604:;603:0;604:0;605:;606:;603:1;604:1;603:10;604:10\
    \x3b605:1;606:1;607:;608:;609:;610:;610:0;611:;612:;613:;613:0;614:;615:;616:;613:1;613:10\
    \x3b614:1;610:1;610:10;611:1;612:1;615:1;616:1;617:;617:0;618:;619:;617:1;617:10;618:1;619\
    :1;620:;621:;622:;623:;624:;622:1;623:1;624:1;625:;626:;627:;628:;629:;630:;631:;632:;633:\
    \x3b634:;635:;636:;637:;632:1;633:1;634:1;628:1;629:1;630:1;631:1;635:1;636:1;637:1;638:;6\
    39:;640:;641:;638:1;639:1;640:1;641:1;642:;643:;644:;623:0;622:0;624:0;623:10;622:10;624:1\
    0;625:0;626:0;627:0;629:0;628:0;630:0;631:0;633:0;632:0;634:0;635:0;636:0;637:0;633:10;632\
    :10;634:10;629:10;628:10;630:10;631:10;635:10;636:10;637:10;639:0;638:0;640:0;641:0;639:10\
    \x3b638:10;640:10;641:10;642:0;643:0;644:0;645:;645:0;646:;645:1;645:10;646:1;647:;648:;64\
    8:0;649:;650:;650:0;651:;652:;653:;653:0;654:;655:;656:;656:0;657:;653:1;653:10;654:1;650:\
    1;650:10;651:1;652:1;655:1;656:1;656:10;657:1;658:;658:0;659:;660:;658:1;658:10;659:1;660:\
    1;661:;662:;662:0;663:"
/-- The recorded number of reversed routes for row 006. -/
def RouteRow006Reversals : ℕ := 0

/-- The route validity condition for a column of row 006. -/
abbrev RouteRow006Check (j : Fin 333) : Prop :=
  let route := (RouteRow006[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow006Reversals j.val == 1)
    (6, 6 + j.val) = true

theorem RouteRow006OK : ∀ j : Fin 333, RouteRow006Check j :=
  Scan346350.checkRow (w := 333) RouteRow006 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow006Reversals j == 1)
    (6, 6 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 007. -/
def RouteRow007 : Array (Route 2) := doubleRoutes% "664:;665:;666:;667:;668:;669:;670:;671:;67\
    2:;673:;674:;675:;676:;677:;678:;679:;680:;681:;682:;683:;684:;685:;686:;687:;688:;689:;69\
    0:;691:;692:;693:;694:;695:;696:;697:;698:;699:;700:;701:;702:;703:;704:;705:;706:;707:;70\
    8:;709:;710:;711:;712:;713:;714:;715:;716:;717:;718:;719:;720:;721:;722:;723:;724:;725:;72\
    6:;727:;728:;729:;730:;731:;732:;733:;734:;735:;736:;737:;738:;739:;740:;741:;742:;743:;74\
    4:;745:;746:;747:;748:;749:;750:;751:;752:;753:;754:;755:;756:;757:;758:;759:;760:;761:;76\
    2:;763:;764:;765:;766:;767:;768:;769:;770:;771:;772:;773:;774:;775:;776:;777:;778:;779:;78\
    0:;781:;782:;783:;784:;785:;786:;787:;788:;789:;790:;791:;792:;793:;794:;795:;796:;797:;79\
    8:;799:;800:;801:;802:;803:;804:;805:;806:;807:;808:;809:;810:;811:;812:;813:;814:;815:;81\
    6:;817:;818:;819:;820:;821:;822:;823:;824:;825:;826:;827:;828:;829:;830:;831:;832:;833:;83\
    4:;835:;836:;837:;838:;839:;840:;841:;842:;843:;844:;845:;846:;847:;848:;849:;850:;851:;85\
    2:;853:;854:;855:;856:;857:;858:;859:;860:;861:;862:;863:;864:;865:;866:;867:;868:;869:;87\
    0:;871:;872:;873:;874:;875:;876:;877:;878:;879:;880:;881:;882:;883:;884:;885:;886:;887:;88\
    8:;889:;890:;891:;892:;893:;894:;895:;896:;897:;898:;899:;900:;901:;902:;903:;904:;905:;90\
    6:;907:;908:;909:;910:;911:;912:;913:;914:;915:;916:;917:;918:;919:;920:;921:;922:;923:;92\
    4:;925:;926:;927:;928:;929:;930:;931:;932:;933:;934:;935:;936:;937:;938:;939:;940:;941:;94\
    2:;943:;944:;945:;946:;947:;948:;949:;950:;951:;952:;953:;954:;955:;956:;957:;958:;959:;96\
    0:;961:;962:;963:;964:;965:;966:;967:;968:;969:;970:;971:;972:;973:;974:;975:;976:;977:;97\
    8:;979:;980:;981:;982:;983:;984:;985:;986:;987:;988:;989:;990:;991:;992:;993:;994:;995:"
/-- The recorded number of reversed routes for row 007. -/
def RouteRow007Reversals : ℕ := 0

/-- The route validity condition for a column of row 007. -/
abbrev RouteRow007Check (j : Fin 332) : Prop :=
  let route := (RouteRow007[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow007Reversals j.val == 1)
    (7, 7 + j.val) = true

theorem RouteRow007OK : ∀ j : Fin 332, RouteRow007Check j :=
  Scan346350.checkRow (w := 332) RouteRow007 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow007Reversals j == 1)
    (7, 7 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block346
end

section
namespace EN.Certificate.ReplayFlagActions.Block346


open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The flag-action routes for row index 008. -/
def RouteRow008 : Array (Route 2) := doubleRoutes% "996:;667:0;997:;998:;999:;1000:;1001:;1002\
    :;1003:;1004:;1005:;1006:;1007:;1008:;1009:;1010:;1011:;1012:;1013:;1014:;686:1;1015:;688:\
    10;1016:;1017:;1018:;1019:;1020:;1021:;1022:;1023:;1024:;1025:;1026:;1027:;1028:;1029:;103\
    0:;1031:;1032:;1033:;1034:;1035:;1036:;1037:;1038:;1039:;1040:;1041:;1042:;1043:;1044:;104\
    5:;1046:;1047:;1048:;1049:;1050:;1051:;1052:;1053:;1054:;1055:;1056:;1057:;1058:;1059:;106\
    0:;1061:;1062:;1063:;1064:;1065:;1066:;1067:;1068:;1069:;1070:;1071:;1072:;1073:;1074:;107\
    5:;1076:;1077:;1078:;1079:;1080:;1081:;1082:;1083:;1084:;1085:;1086:;1087:;1088:;1089:;109\
    0:;1091:;1092:;1093:;1094:;1095:;1096:;1097:;1098:;1099:;1100:;1101:;1102:;1103:;1104:;110\
    5:;1106:;1107:;1108:;1109:;1110:;1111:;1112:;1113:;1114:;1115:;1116:;1117:;1118:;1119:;112\
    0:;1121:;1122:;1123:;1124:;1125:;1126:;1127:;1128:;1129:;1130:;1131:;1132:;1133:;1134:;113\
    5:;1136:;1137:;1138:;1139:;1140:;1141:;1142:;1143:;1144:;1145:;1146:;1147:;1148:;1149:;115\
    0:;1151:;1152:;1153:;1154:;1155:;1156:;1157:;1158:;1159:;1160:;1161:;1162:;1163:;1164:;116\
    5:;1166:;1167:;1168:;1169:;1170:;1171:;1172:;1173:;1174:;1175:;1176:;1177:;1178:;1179:;118\
    0:;1181:;1182:;1183:;1184:;1185:;1186:;1187:;1188:;1189:;1190:;1191:;1192:;1193:;1194:;119\
    5:;1196:;1197:;1198:;1199:;1200:;1201:;1202:;1203:;1204:;1205:;1206:;1207:;1208:;1209:;121\
    0:;1211:;1212:;1213:;1214:;1215:;1216:;1217:;1218:;1219:;1220:;1221:;1222:;1223:;1224:;122\
    5:;1226:;1227:;1228:;1229:;1230:;1231:;1232:;1233:;1234:;1235:;1236:;1237:;1238:;1239:;124\
    0:;1241:;1242:;1243:;1244:;1245:;1246:;1247:;1248:;1249:;1250:;1251:;1252:;1253:;1254:;125\
    5:;1256:;1257:;1258:;1259:;1260:;1261:;1262:;1263:;1264:;1265:;1266:;1267:;1268:;1269:;127\
    0:;1271:;1272:;1273:;1274:;1275:;1276:;1277:;1278:;1279:;1280:;1281:;1282:;1283:;1284:;128\
    5:;1286:;1287:;1288:;1289:;1290:;1291:;1292:;1293:;1294:;1295:;1296:;1297:;1298:;1299:;130\
    0:;1301:;1302:;1303:;1304:;1305:;1306:;1307:;1308:;1309:;1310:;1311:;1312:;1313:;1314:;131\
    5:;1316:;1317:;1318:;1319:;1320:;1321:;1322:;1323:"
/-- The recorded number of reversed routes for row 008. -/
def RouteRow008Reversals : ℕ := 5242882

/-- The route validity condition for a column of row 008. -/
abbrev RouteRow008Check (j : Fin 331) : Prop :=
  let route := (RouteRow008[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow008Reversals j.val == 1)
    (8, 8 + j.val) = true

theorem RouteRow008OK : ∀ j : Fin 331, RouteRow008Check j :=
  Scan346350.checkRow (w := 331) RouteRow008 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow008Reversals j == 1)
    (8, 8 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 011. -/
def RouteRow011 : Array (Route 2) := doubleRoutes% "1324:;1325:;1326:;1327:;1328:;1327:0;1328:\
    0;1329:;1330:;1331:;1332:;1333:;1334:;1333:0;1334:0;1335:;1336:;689:1;1017:1;689:10;1017:1\
    0;1337:;1338:;1339:;1340:;1341:;1342:;1342:0;1343:;1344:;1345:;1345:0;1346:;1347:;1348:;13\
    49:;1350:;1351:;1352:;1353:;1354:;1355:;1356:;1357:;1358:;1359:;1360:;1361:;1362:;1363:;13\
    64:;1365:;1366:;1367:;1368:;1369:;1370:;1371:;1372:;1373:;1374:;1375:;1376:;1377:;1378:;13\
    79:;1380:;1381:;1382:;1383:;1384:;1385:;1386:;1387:;1388:;1389:;1390:;1391:;1351:0;1352:0;\
    1349:0;1350:0;1353:0;1354:0;1357:0;1358:0;1355:0;1356:0;1359:0;1360:0;1361:0;1362:0;1363:0\
    \x3b1365:0;1364:0;1366:0;1367:0;1369:0;1368:0;1370:0;1371:0;1372:0;1374:0;1373:0;1375:0;13\
    77:0;1376:0;1378:0;1379:0;1380:0;1381:0;1383:0;1382:0;1384:0;1385:0;1387:0;1386:0;1388:0;1\
    389:0;1390:0;1391:0;1392:;1392:0;1393:;1394:;1394:0;1395:;1396:;1397:;1397:0;1398:;1398:0;\
    1399:;1400:;1401:;1401:0;1402:;1403:;1404:;1404:0;1405:;1405:0;1406:;1407:;1407:0;1408:;14\
    09:;1410:;1411:;1411:0;1412:;1412:0;1413:;1414:;1415:;1415:0;1416:;1417:;1418:;1419:;1419:\
    0;1420:;1421:;1420:0;1421:0;1422:;1423:;1424:;1425:;1424:0;1425:0;1426:;1427:;1428:;1429:;\
    1430:;1431:;1431:0;1432:;1433:;1434:;1434:0;1435:;1436:;1437:;1438:;1438:0;1439:;1440:;144\
    0:0;1441:;1442:;1443:;1444:;1445:;1445:0;1446:;1447:;1448:;1448:0;1449:;1450:;1451:;1452:;\
    1453:;1454:;1455:;1456:;1457:;1458:;1459:;1460:;1461:;1462:;1463:;1464:;1465:;1466:;1467:;\
    1468:;1469:;1470:;1471:;1472:;1473:;1474:;1475:;1476:;1477:;1478:;1479:;1480:;1481:;1482:;\
    1483:;1484:;1485:;1486:;1487:;1488:;1489:;1490:;1491:;1492:;1454:0;1453:0;1455:0;1457:0;14\
    56:0;1458:0;1459:0;1460:0;1461:0;1463:0;1462:0;1464:0;1465:0;1467:0;1466:0;1468:0;1469:0;1\
    470:0;1471:0;1473:0;1472:0;1474:0;1476:0;1475:0;1477:0;1478:0;1479:0;1480:0;1481:0;1483:0;\
    1482:0;1484:0;1485:0;1487:0;1486:0;1488:0;1489:0;1490:0;1491:0;1492:0;1493:;1493:0;1494:;1\
    495:;1495:0;1496:;1497:;1498:;1498:0;1499:;1500:;1500:0;1501:;1502:;1503:;1503:0;1504:;150\
    5:;1506:;1506:0;1507:;1508:;1508:0;1509:;1510:;1510:0;1511:;1512:;1513:;1514:;1514:0;1515:\
    \x3b1516:;1516:0;1517:;1518:;1519:;1519:0;1520:;1521:;1522:;1523:;1523:0;1524:"
/-- The recorded number of reversed routes for row 011. -/
def RouteRow011Reversals : ℕ := 1966080

/-- The route validity condition for a column of row 011. -/
abbrev RouteRow011Check (j : Fin 328) : Prop :=
  let route := (RouteRow011[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow011Reversals j.val == 1)
    (11, 11 + j.val) = true

theorem RouteRow011OK : ∀ j : Fin 328, RouteRow011Check j :=
  Scan346350.checkRow (w := 328) RouteRow011 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow011Reversals j == 1)
    (11, 11 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 012. -/
def RouteRow012 : Array (Route 2) := doubleRoutes% "1525:;1526:;1527:;1528:;1527:0;1528:0;1529\
    :;1530:;1531:;1532:;1533:;1534:;1533:0;1534:0;1535:;1536:;690:1;1018:1;690:10;1018:10;1338\
    :1;1537:;1538:;1539:;1540:;1541:;1541:0;1542:;1543:;1544:;1544:0;1545:;1546:;1547:;1548:;1\
    549:;1550:;1551:;1552:;1553:;1554:;1555:;1556:;1557:;1558:;1559:;1560:;1561:;1562:;1563:;1\
    564:;1565:;1566:;1567:;1568:;1569:;1570:;1571:;1572:;1573:;1574:;1575:;1576:;1577:;1578:;1\
    579:;1580:;1581:;1582:;1583:;1584:;1585:;1586:;1587:;1588:;1589:;1590:;1550:0;1551:0;1548:\
    0;1549:0;1552:0;1553:0;1556:0;1557:0;1554:0;1555:0;1558:0;1559:0;1560:0;1561:0;1562:0;1564\
    :0;1563:0;1565:0;1566:0;1568:0;1567:0;1569:0;1570:0;1571:0;1573:0;1572:0;1574:0;1576:0;157\
    5:0;1577:0;1578:0;1579:0;1580:0;1582:0;1581:0;1583:0;1584:0;1586:0;1585:0;1587:0;1588:0;15\
    89:0;1590:0;1591:;1591:0;1592:;1593:;1593:0;1594:;1595:;1596:;1596:0;1597:;1597:0;1598:;15\
    99:;1600:;1600:0;1601:;1602:;1603:;1603:0;1604:;1604:0;1605:;1606:;1606:0;1607:;1608:;1609\
    :;1610:;1610:0;1611:;1611:0;1612:;1613:;1614:;1614:0;1615:;1616:;1617:;1618:;1618:0;1619:;\
    1620:;1619:0;1620:0;1621:;1622:;1623:;1624:;1623:0;1624:0;1625:;1626:;1627:;1628:;1629:;16\
    30:;1630:0;1631:;1632:;1633:;1633:0;1634:;1635:;1636:;1637:;1637:0;1638:;1639:;1639:0;1640\
    :;1641:;1642:;1643:;1644:;1644:0;1645:;1646:;1647:;1647:0;1648:;1649:;1650:;1651:;1652:;16\
    53:;1654:;1655:;1656:;1657:;1658:;1659:;1660:;1661:;1662:;1663:;1664:;1665:;1666:;1667:;16\
    68:;1669:;1670:;1671:;1672:;1673:;1674:;1675:;1676:;1677:;1678:;1679:;1680:;1681:;1682:;16\
    83:;1684:;1685:;1686:;1687:;1688:;1689:;1690:;1691:;1653:0;1652:0;1654:0;1656:0;1655:0;165\
    7:0;1658:0;1659:0;1660:0;1662:0;1661:0;1663:0;1664:0;1666:0;1665:0;1667:0;1668:0;1669:0;16\
    70:0;1672:0;1671:0;1673:0;1675:0;1674:0;1676:0;1677:0;1678:0;1679:0;1680:0;1682:0;1681:0;1\
    683:0;1684:0;1686:0;1685:0;1687:0;1688:0;1689:0;1690:0;1691:0;1692:;1692:0;1693:;1694:;169\
    4:0;1695:;1696:;1697:;1697:0;1698:;1699:;1699:0;1700:;1701:;1702:;1702:0;1703:;1704:;1705:\
    \x3b1705:0;1706:;1707:;1707:0;1708:;1709:;1709:0;1710:;1711:;1712:;1713:;1713:0;1714:;1715\
    :;1715:0;1716:;1717:;1718:;1718:0;1719:;1720:;1721:;1722:;1722:0;1723:"
/-- The recorded number of reversed routes for row 012. -/
def RouteRow012Reversals : ℕ := 2031616

/-- The route validity condition for a column of row 012. -/
abbrev RouteRow012Check (j : Fin 327) : Prop :=
  let route := (RouteRow012[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow012Reversals j.val == 1)
    (12, 12 + j.val) = true

theorem RouteRow012OK : ∀ j : Fin 327, RouteRow012Check j :=
  Scan346350.checkRow (w := 327) RouteRow012 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow012Reversals j == 1)
    (12, 12 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 013. -/
def RouteRow013 : Array (Route 2) := doubleRoutes% "1724:;1725:;1726:;1725:0;1726:0;1727:;1728\
    :;1729:;1730:;1731:;1732:;1731:0;1732:0;1733:;1734:;691:1;1019:1;691:10;1019:10;1339:1;153\
    8:1;1735:;1736:;1737:;1738:;1738:0;1739:;1740:;1741:;1741:0;1742:;1743:;1744:;1745:;1746:;\
    1747:;1748:;1749:;1750:;1751:;1752:;1753:;1754:;1755:;1756:;1757:;1758:;1759:;1760:;1761:;\
    1762:;1763:;1764:;1765:;1766:;1767:;1768:;1769:;1770:;1771:;1772:;1773:;1774:;1775:;1776:;\
    1777:;1778:;1779:;1780:;1781:;1782:;1783:;1784:;1785:;1786:;1787:;1747:0;1748:0;1745:0;174\
    6:0;1749:0;1750:0;1753:0;1754:0;1751:0;1752:0;1755:0;1756:0;1757:0;1758:0;1759:0;1761:0;17\
    60:0;1762:0;1763:0;1765:0;1764:0;1766:0;1767:0;1768:0;1770:0;1769:0;1771:0;1773:0;1772:0;1\
    774:0;1775:0;1776:0;1777:0;1779:0;1778:0;1780:0;1781:0;1783:0;1782:0;1784:0;1785:0;1786:0;\
    1787:0;1788:;1788:0;1789:;1790:;1790:0;1791:;1792:;1793:;1793:0;1794:;1794:0;1795:;1796:;1\
    797:;1797:0;1798:;1799:;1800:;1800:0;1801:;1801:0;1802:;1803:;1803:0;1804:;1805:;1806:;180\
    7:;1807:0;1808:;1808:0;1809:;1810:;1811:;1811:0;1812:;1813:;1814:;1815:;1815:0;1816:;1817:\
    \x3b1816:0;1817:0;1818:;1819:;1820:;1821:;1820:0;1821:0;1822:;1823:;1824:;1825:;1826:;1827\
    :;1827:0;1828:;1829:;1830:;1830:0;1831:;1832:;1833:;1834:;1834:0;1835:;1836:;1836:0;1837:;\
    1838:;1839:;1840:;1841:;1841:0;1842:;1843:;1844:;1844:0;1845:;1846:;1847:;1848:;1849:;1850\
    :;1851:;1852:;1853:;1854:;1855:;1856:;1857:;1858:;1859:;1860:;1861:;1862:;1863:;1864:;1865\
    :;1866:;1867:;1868:;1869:;1870:;1871:;1872:;1873:;1874:;1875:;1876:;1877:;1878:;1879:;1880\
    :;1881:;1882:;1883:;1884:;1885:;1886:;1887:;1888:;1850:0;1849:0;1851:0;1853:0;1852:0;1854:\
    0;1855:0;1856:0;1857:0;1859:0;1858:0;1860:0;1861:0;1863:0;1862:0;1864:0;1865:0;1866:0;1867\
    :0;1869:0;1868:0;1870:0;1872:0;1871:0;1873:0;1874:0;1875:0;1876:0;1877:0;1879:0;1878:0;188\
    0:0;1881:0;1883:0;1882:0;1884:0;1885:0;1886:0;1887:0;1888:0;1889:;1889:0;1890:;1891:;1891:\
    0;1892:;1893:;1894:;1894:0;1895:;1896:;1896:0;1897:;1898:;1899:;1899:0;1900:;1901:;1902:;1\
    902:0;1903:;1904:;1904:0;1905:;1906:;1906:0;1907:;1908:;1909:;1910:;1910:0;1911:;1912:;191\
    2:0;1913:;1914:;1915:;1915:0;1916:;1917:;1918:;1919:;1919:0;1920:"
/-- The recorded number of reversed routes for row 013. -/
def RouteRow013Reversals : ℕ := 2064384

/-- The route validity condition for a column of row 013. -/
abbrev RouteRow013Check (j : Fin 326) : Prop :=
  let route := (RouteRow013[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow013Reversals j.val == 1)
    (13, 13 + j.val) = true

theorem RouteRow013OK : ∀ j : Fin 326, RouteRow013Check j :=
  Scan346350.checkRow (w := 326) RouteRow013 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow013Reversals j == 1)
    (13, 13 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block346
end

section
namespace EN.Certificate.ReplayFlagActions.Block346


open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The flag-action routes for row index 014. -/
def RouteRow014 : Array (Route 2) := doubleRoutes% "1921:;1922:;1923:;1924:;1925:;1926:;1927:;\
    1928:;1929:;1930:;1931:;1932:;1933:;1934:;679:1;1009:1;681:10;1011:10;1333:1;1533:1;1731:1\
    \x3b1935:;1936:;1937:;1938:;1939:;1940:;1941:;1942:;1943:;1944:;1945:;1946:;1947:;1948:;19\
    49:;1950:;1951:;1952:;1953:;1954:;1955:;1956:;1957:;1958:;1959:;1960:;1961:;1962:;1963:;19\
    64:;1965:;1966:;1967:;1968:;1969:;1970:;1971:;1972:;1973:;1974:;1975:;1976:;1977:;1978:;19\
    79:;1980:;1981:;1982:;1983:;1984:;1985:;1986:;1987:;1988:;1989:;1990:;1991:;1992:;1993:;19\
    94:;1995:;1996:;1997:;1998:;1999:;2000:;2001:;2002:;2003:;2004:;2005:;2006:;2007:;2008:;20\
    09:;2010:;2011:;2012:;2013:;2014:;2015:;2016:;2017:;2018:;2019:;2020:;2021:;2022:;2023:;20\
    24:;2025:;2026:;2027:;2028:;2029:;2030:;2031:;2032:;2033:;2034:;2035:;2036:;2037:;2038:;20\
    39:;2040:;2041:;2042:;2043:;2044:;2045:;2046:;2047:;2048:;2049:;2050:;2051:;2052:;2053:;20\
    54:;2055:;2056:;2057:;2058:;2059:;2060:;2061:;2062:;2063:;2064:;2065:;2066:;2067:;2068:;20\
    69:;2070:;2071:;2072:;2073:;2074:;2075:;2076:;2077:;2078:;2079:;2080:;2081:;2082:;2083:;20\
    84:;2085:;2086:;2087:;2088:;2089:;2090:;2091:;2092:;2093:;2094:;2095:;2096:;2097:;2098:;20\
    99:;2100:;2101:;2102:;2103:;2104:;2105:;2106:;2107:;2108:;2109:;2110:;2111:;2112:;2113:;21\
    14:;2115:;2116:;2117:;2118:;2119:;2120:;2121:;2122:;2123:;2124:;2125:;2126:;2127:;2128:;21\
    29:;2130:;2131:;2132:;2133:;2134:;2135:;2136:;2137:;2138:;2139:;2140:;2141:;2142:;2143:;21\
    44:;2145:;2146:;2147:;2148:;2149:;2150:;2151:;2152:;2153:;2154:;2155:;2156:;2157:;2158:;21\
    59:;2160:;2161:;2162:;2163:;2164:;2165:;2166:;2167:;2168:;2169:;2170:;2171:;2172:;2173:;21\
    74:;2175:;2176:;2177:;2178:;2179:;2180:;2181:;2182:;2183:;2184:;2185:;2186:;2187:;2188:;21\
    89:;2190:;2191:;2192:;2193:;2194:;2195:;2196:;2197:;2198:;2199:;2200:;2201:;2202:;2203:;22\
    04:;2205:;2206:;2207:;2208:;2209:;2210:;2211:;2212:;2213:;2214:;2215:;2216:;2217:;2218:;22\
    19:;2220:;2221:;2222:;2223:;2224:;2225:;2226:;2227:;2228:;2229:;2230:;2231:;2232:;2233:;22\
    34:;2235:;2236:;2237:;2238:"
/-- The recorded number of reversed routes for row 014. -/
def RouteRow014Reversals : ℕ := 2080768

/-- The route validity condition for a column of row 014. -/
abbrev RouteRow014Check (j : Fin 325) : Prop :=
  let route := (RouteRow014[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow014Reversals j.val == 1)
    (14, 14 + j.val) = true

theorem RouteRow014OK : ∀ j : Fin 325, RouteRow014Check j :=
  Scan346350.checkRow (w := 325) RouteRow014 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow014Reversals j == 1)
    (14, 14 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 015. -/
def RouteRow015 : Array (Route 2) := doubleRoutes% "2239:;1924:0;2240:;2241:;2242:;2243:;2244:\
    \x3b1930:1;2245:;1932:10;2246:;2247:;2248:;680:1;1010:1;682:10;1012:10;1334:1;1534:1;1732:\
    1;2249:;2250:;2251:;2252:;2253:;2254:;2255:;2256:;2257:;2258:;2259:;2260:;2261:;2262:;2263\
    :;2264:;2265:;2266:;2267:;2268:;2269:;2270:;2271:;2272:;2273:;2274:;2275:;2276:;2277:;2278\
    :;2279:;2280:;2281:;2282:;2283:;2284:;2285:;2286:;2287:;2288:;2289:;2290:;2291:;2292:;2293\
    :;2294:;2295:;2296:;2297:;2298:;2299:;2300:;2301:;2302:;2303:;2304:;2305:;2306:;2307:;2308\
    :;2309:;2310:;2311:;2312:;2313:;2314:;2315:;2316:;2317:;2318:;2319:;2320:;2321:;2322:;2323\
    :;2324:;2325:;2326:;2327:;2328:;2329:;2330:;2331:;2332:;2333:;2334:;2335:;2336:;2337:;2338\
    :;2339:;2340:;2341:;2342:;2343:;2344:;2345:;2346:;2347:;2348:;2349:;2350:;2351:;2352:;2353\
    :;2354:;2355:;2356:;2357:;2358:;2359:;2360:;2361:;2362:;2363:;2364:;2365:;2366:;2367:;2368\
    :;2369:;2370:;2371:;2372:;2373:;2374:;2375:;2376:;2377:;2378:;2379:;2380:;2381:;2382:;2383\
    :;2384:;2385:;2386:;2387:;2388:;2389:;2390:;2391:;2392:;2393:;2394:;2395:;2396:;2397:;2398\
    :;2399:;2400:;2401:;2402:;2403:;2404:;2405:;2406:;2407:;2408:;2409:;2410:;2411:;2412:;2413\
    :;2414:;2415:;2416:;2417:;2418:;2419:;2420:;2421:;2422:;2423:;2424:;2425:;2426:;2427:;2428\
    :;2429:;2430:;2431:;2432:;2433:;2434:;2435:;2436:;2437:;2438:;2439:;2440:;2441:;2442:;2443\
    :;2444:;2445:;2446:;2447:;2448:;2449:;2450:;2451:;2452:;2453:;2454:;2455:;2456:;2457:;2458\
    :;2459:;2460:;2461:;2462:;2463:;2464:;2465:;2466:;2467:;2468:;2469:;2470:;2471:;2472:;2473\
    :;2474:;2475:;2476:;2477:;2478:;2479:;2480:;2481:;2482:;2483:;2484:;2485:;2486:;2487:;2488\
    :;2489:;2490:;2491:;2492:;2493:;2494:;2495:;2496:;2497:;2498:;2499:;2500:;2501:;2502:;2503\
    :;2504:;2505:;2506:;2507:;2508:;2509:;2510:;2511:;2512:;2513:;2514:;2515:;2516:;2517:;2518\
    :;2519:;2520:;2521:;2522:;2523:;2524:;2525:;2526:;2527:;2528:;2529:;2530:;2531:;2532:;2533\
    :;2534:;2535:;2536:;2537:;2538:;2539:;2540:;2541:;2542:;2543:;2544:;2545:;2546:;2547:;2548\
    :;2549:;2550:;2551:;2552:"
/-- The recorded number of reversed routes for row 015. -/
def RouteRow015Reversals : ℕ := 1041026

/-- The route validity condition for a column of row 015. -/
abbrev RouteRow015Check (j : Fin 324) : Prop :=
  let route := (RouteRow015[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow015Reversals j.val == 1)
    (15, 15 + j.val) = true

theorem RouteRow015OK : ∀ j : Fin 324, RouteRow015Check j :=
  Scan346350.checkRow (w := 324) RouteRow015 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow015Reversals j == 1)
    (15, 15 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 018. -/
def RouteRow018 : Array (Route 2) := doubleRoutes% "2553:;2554:;2555:;2556:;1933:1;2247:1;1933\
    :10;2247:10;2557:;2558:;683:1;1013:1;683:10;1013:10;1335:1;1535:1;1733:1;2559:;2560:;2561:\
    \x3b2561:0;2562:;2563:;2564:;2564:0;2565:;2566:;2567:;2568:;2569:;2570:;2571:;2572:;2573:;\
    2574:;2575:;2576:;2577:;2578:;2579:;2580:;2581:;2582:;2583:;2584:;2585:;2586:;2587:;2588:;\
    2589:;2590:;2591:;2592:;2593:;2594:;2595:;2596:;2597:;2598:;2599:;2600:;2601:;2602:;2603:;\
    2604:;2605:;2606:;2607:;2608:;2609:;2610:;2570:0;2571:0;2568:0;2569:0;2572:0;2573:0;2576:0\
    \x3b2577:0;2574:0;2575:0;2578:0;2579:0;2580:0;2581:0;2582:0;2584:0;2583:0;2585:0;2586:0;25\
    88:0;2587:0;2589:0;2590:0;2591:0;2593:0;2592:0;2594:0;2596:0;2595:0;2597:0;2598:0;2599:0;2\
    600:0;2602:0;2601:0;2603:0;2604:0;2606:0;2605:0;2607:0;2608:0;2609:0;2610:0;2611:;2611:0;2\
    612:;2613:;2613:0;2614:;2615:;2616:;2616:0;2617:;2617:0;2618:;2619:;2620:;2620:0;2621:;262\
    2:;2623:;2623:0;2624:;2624:0;2625:;2626:;2626:0;2627:;2628:;2629:;2630:;2630:0;2631:;2631:\
    0;2632:;2633:;2634:;2634:0;2635:;2636:;2637:;2638:;2638:0;2639:;2640:;2639:0;2640:0;2641:;\
    2642:;2643:;2644:;2643:0;2644:0;2645:;2646:;2647:;2648:;2649:;2650:;2650:0;2651:;2652:;265\
    3:;2653:0;2654:;2655:;2656:;2657:;2657:0;2658:;2659:;2659:0;2660:;2661:;2662:;2663:;2664:;\
    2664:0;2665:;2666:;2667:;2667:0;2668:;2669:;2670:;2671:;2672:;2673:;2674:;2675:;2676:;2677\
    :;2678:;2679:;2680:;2681:;2682:;2683:;2684:;2685:;2686:;2687:;2688:;2689:;2690:;2691:;2692\
    :;2693:;2694:;2695:;2696:;2697:;2698:;2699:;2700:;2701:;2702:;2703:;2704:;2705:;2706:;2707\
    :;2708:;2709:;2710:;2711:;2673:0;2672:0;2674:0;2676:0;2675:0;2677:0;2678:0;2679:0;2680:0;2\
    682:0;2681:0;2683:0;2684:0;2686:0;2685:0;2687:0;2688:0;2689:0;2690:0;2692:0;2691:0;2693:0;\
    2695:0;2694:0;2696:0;2697:0;2698:0;2699:0;2700:0;2702:0;2701:0;2703:0;2704:0;2706:0;2705:0\
    \x3b2707:0;2708:0;2709:0;2710:0;2711:0;2712:;2712:0;2713:;2714:;2714:0;2715:;2716:;2717:;2\
    717:0;2718:;2719:;2719:0;2720:;2721:;2722:;2722:0;2723:;2724:;2725:;2725:0;2726:;2727:;272\
    7:0;2728:;2729:;2729:0;2730:;2731:;2732:;2733:;2733:0;2734:;2735:;2735:0;2736:;2737:;2738:\
    \x3b2738:0;2739:;2740:;2741:;2742:;2742:0;2743:"
/-- The recorded number of reversed routes for row 018. -/
def RouteRow018Reversals : ℕ := 130288

/-- The route validity condition for a column of row 018. -/
abbrev RouteRow018Check (j : Fin 321) : Prop :=
  let route := (RouteRow018[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow018Reversals j.val == 1)
    (18, 18 + j.val) = true

theorem RouteRow018OK : ∀ j : Fin 321, RouteRow018Check j :=
  Scan346350.checkRow (w := 321) RouteRow018 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow018Reversals j == 1)
    (18, 18 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 019. -/
def RouteRow019 : Array (Route 2) := doubleRoutes% "2744:;2745:;2746:;1934:1;2248:1;1934:10;22\
    48:10;2558:1;2747:;684:1;1014:1;684:10;1014:10;1336:1;1536:1;1734:1;2748:;2749:;2750:;2750\
    :0;2751:;2752:;2753:;2753:0;2754:;2755:;2756:;2757:;2758:;2759:;2760:;2761:;2762:;2763:;27\
    64:;2765:;2766:;2767:;2768:;2769:;2770:;2771:;2772:;2773:;2774:;2775:;2776:;2777:;2778:;27\
    79:;2780:;2781:;2782:;2783:;2784:;2785:;2786:;2787:;2788:;2789:;2790:;2791:;2792:;2793:;27\
    94:;2795:;2796:;2797:;2798:;2799:;2759:0;2760:0;2757:0;2758:0;2761:0;2762:0;2765:0;2766:0;\
    2763:0;2764:0;2767:0;2768:0;2769:0;2770:0;2771:0;2773:0;2772:0;2774:0;2775:0;2777:0;2776:0\
    \x3b2778:0;2779:0;2780:0;2782:0;2781:0;2783:0;2785:0;2784:0;2786:0;2787:0;2788:0;2789:0;27\
    91:0;2790:0;2792:0;2793:0;2795:0;2794:0;2796:0;2797:0;2798:0;2799:0;2800:;2800:0;2801:;280\
    2:;2802:0;2803:;2804:;2805:;2805:0;2806:;2806:0;2807:;2808:;2809:;2809:0;2810:;2811:;2812:\
    \x3b2812:0;2813:;2813:0;2814:;2815:;2815:0;2816:;2817:;2818:;2819:;2819:0;2820:;2820:0;282\
    1:;2822:;2823:;2823:0;2824:;2825:;2826:;2827:;2827:0;2828:;2829:;2828:0;2829:0;2830:;2831:\
    \x3b2832:;2833:;2832:0;2833:0;2834:;2835:;2836:;2837:;2838:;2839:;2839:0;2840:;2841:;2842:\
    \x3b2842:0;2843:;2844:;2845:;2846:;2846:0;2847:;2848:;2848:0;2849:;2850:;2851:;2852:;2853:\
    \x3b2853:0;2854:;2855:;2856:;2856:0;2857:;2858:;2859:;2860:;2861:;2862:;2863:;2864:;2865:;\
    2866:;2867:;2868:;2869:;2870:;2871:;2872:;2873:;2874:;2875:;2876:;2877:;2878:;2879:;2880:;\
    2881:;2882:;2883:;2884:;2885:;2886:;2887:;2888:;2889:;2890:;2891:;2892:;2893:;2894:;2895:;\
    2896:;2897:;2898:;2899:;2900:;2862:0;2861:0;2863:0;2865:0;2864:0;2866:0;2867:0;2868:0;2869\
    :0;2871:0;2870:0;2872:0;2873:0;2875:0;2874:0;2876:0;2877:0;2878:0;2879:0;2881:0;2880:0;288\
    2:0;2884:0;2883:0;2885:0;2886:0;2887:0;2888:0;2889:0;2891:0;2890:0;2892:0;2893:0;2895:0;28\
    94:0;2896:0;2897:0;2898:0;2899:0;2900:0;2901:;2901:0;2902:;2903:;2903:0;2904:;2905:;2906:;\
    2906:0;2907:;2908:;2908:0;2909:;2910:;2911:;2911:0;2912:;2913:;2914:;2914:0;2915:;2916:;29\
    16:0;2917:;2918:;2918:0;2919:;2920:;2921:;2922:;2922:0;2923:;2924:;2924:0;2925:;2926:;2927\
    :;2927:0;2928:;2929:;2930:;2931:;2931:0;2932:"
/-- The recorded number of reversed routes for row 019. -/
def RouteRow019Reversals : ℕ := 65272

/-- The route validity condition for a column of row 019. -/
abbrev RouteRow019Check (j : Fin 320) : Prop :=
  let route := (RouteRow019[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow019Reversals j.val == 1)
    (19, 19 + j.val) = true

theorem RouteRow019OK : ∀ j : Fin 320, RouteRow019Check j :=
  Scan346350.checkRow (w := 320) RouteRow019 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow019Reversals j == 1)
    (19, 19 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block346
end

section
namespace EN.Certificate.ReplayFlagActions.Block346


open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The flag-action routes for row index 020. -/
def RouteRow020 : Array (Route 2) := doubleRoutes% "2933:;2934:;1935:1;2249:1;1935:10;2249:10;\
    2559:1;2748:1;692:1;1020:1;692:10;1020:10;1340:1;1539:1;1736:1;2935:;2936:;2937:;2937:0;29\
    38:;2939:;2940:;2940:0;2941:;2942:;2943:;2944:;2945:;2946:;2947:;2948:;2949:;2950:;2951:;2\
    952:;2953:;2954:;2955:;2956:;2957:;2958:;2959:;2960:;2961:;2962:;2963:;2964:;2965:;2966:;2\
    967:;2968:;2969:;2970:;2971:;2972:;2973:;2974:;2975:;2976:;2977:;2978:;2979:;2980:;2981:;2\
    982:;2983:;2984:;2985:;2986:;2946:0;2947:0;2944:0;2945:0;2948:0;2949:0;2952:0;2953:0;2950:\
    0;2951:0;2954:0;2955:0;2956:0;2957:0;2958:0;2960:0;2959:0;2961:0;2962:0;2964:0;2963:0;2965\
    :0;2966:0;2967:0;2969:0;2968:0;2970:0;2972:0;2971:0;2973:0;2974:0;2975:0;2976:0;2978:0;297\
    7:0;2979:0;2980:0;2982:0;2981:0;2983:0;2984:0;2985:0;2986:0;2987:;2987:0;2988:;2989:;2989:\
    0;2990:;2991:;2992:;2992:0;2993:;2993:0;2994:;2995:;2996:;2996:0;2997:;2998:;2999:;2999:0;\
    3000:;3000:0;3001:;3002:;3002:0;3003:;3004:;3005:;3006:;3006:0;3007:;3007:0;3008:;3009:;30\
    10:;3010:0;3011:;3012:;3013:;3014:;3014:0;3015:;3016:;3015:0;3016:0;3017:;3018:;3019:;3020\
    :;3019:0;3020:0;3021:;3022:;3023:;3024:;3025:;3026:;3026:0;3027:;3028:;3029:;3029:0;3030:;\
    3031:;3032:;3033:;3033:0;3034:;3035:;3035:0;3036:;3037:;3038:;3039:;3040:;3040:0;3041:;304\
    2:;3043:;3043:0;3044:;3045:;3046:;3047:;3048:;3049:;3050:;3051:;3052:;3053:;3054:;3055:;30\
    56:;3057:;3058:;3059:;3060:;3061:;3062:;3063:;3064:;3065:;3066:;3067:;3068:;3069:;3070:;30\
    71:;3072:;3073:;3074:;3075:;3076:;3077:;3078:;3079:;3080:;3081:;3082:;3083:;3084:;3085:;30\
    86:;3087:;3049:0;3048:0;3050:0;3052:0;3051:0;3053:0;3054:0;3055:0;3056:0;3058:0;3057:0;305\
    9:0;3060:0;3062:0;3061:0;3063:0;3064:0;3065:0;3066:0;3068:0;3067:0;3069:0;3071:0;3070:0;30\
    72:0;3073:0;3074:0;3075:0;3076:0;3078:0;3077:0;3079:0;3080:0;3082:0;3081:0;3083:0;3084:0;3\
    085:0;3086:0;3087:0;3088:;3088:0;3089:;3090:;3090:0;3091:;3092:;3093:;3093:0;3094:;3095:;3\
    095:0;3096:;3097:;3098:;3098:0;3099:;3100:;3101:;3101:0;3102:;3103:;3103:0;3104:;3105:;310\
    5:0;3106:;3107:;3108:;3109:;3109:0;3110:;3111:;3111:0;3112:;3113:;3114:;3114:0;3115:;3116:\
    \x3b3117:;3118:;3118:0;3119:"
/-- The recorded number of reversed routes for row 020. -/
def RouteRow020Reversals : ℕ := 32764

/-- The route validity condition for a column of row 020. -/
abbrev RouteRow020Check (j : Fin 319) : Prop :=
  let route := (RouteRow020[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow020Reversals j.val == 1)
    (20, 20 + j.val) = true

theorem RouteRow020OK : ∀ j : Fin 319, RouteRow020Check j :=
  Scan346350.checkRow (w := 319) RouteRow020 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow020Reversals j == 1)
    (20, 20 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 021. -/
def RouteRow021 : Array (Route 2) := doubleRoutes% "3120:;1936:1;2250:1;1936:10;2250:10;2560:1\
    \x3b2749:1;693:1;1021:1;693:10;1021:10;1341:1;1540:1;1737:1;2936:1;3121:;3122:;3122:0;3123\
    :;3124:;3125:;3125:0;3126:;3127:;3128:;3129:;3130:;3131:;3132:;3133:;3134:;3135:;3136:;313\
    7:;3138:;3139:;3140:;3141:;3142:;3143:;3144:;3145:;3146:;3147:;3148:;3149:;3150:;3151:;315\
    2:;3153:;3154:;3155:;3156:;3157:;3158:;3159:;3160:;3161:;3162:;3163:;3164:;3165:;3166:;316\
    7:;3168:;3169:;3170:;3171:;3131:0;3132:0;3129:0;3130:0;3133:0;3134:0;3137:0;3138:0;3135:0;\
    3136:0;3139:0;3140:0;3141:0;3142:0;3143:0;3145:0;3144:0;3146:0;3147:0;3149:0;3148:0;3150:0\
    \x3b3151:0;3152:0;3154:0;3153:0;3155:0;3157:0;3156:0;3158:0;3159:0;3160:0;3161:0;3163:0;31\
    62:0;3164:0;3165:0;3167:0;3166:0;3168:0;3169:0;3170:0;3171:0;3172:;3172:0;3173:;3174:;3174\
    :0;3175:;3176:;3177:;3177:0;3178:;3178:0;3179:;3180:;3181:;3181:0;3182:;3183:;3184:;3184:0\
    \x3b3185:;3185:0;3186:;3187:;3187:0;3188:;3189:;3190:;3191:;3191:0;3192:;3192:0;3193:;3194\
    :;3195:;3195:0;3196:;3197:;3198:;3199:;3199:0;3200:;3201:;3200:0;3201:0;3202:;3203:;3204:;\
    3205:;3204:0;3205:0;3206:;3207:;3208:;3209:;3210:;3211:;3211:0;3212:;3213:;3214:;3214:0;32\
    15:;3216:;3217:;3218:;3218:0;3219:;3220:;3220:0;3221:;3222:;3223:;3224:;3225:;3225:0;3226:\
    \x3b3227:;3228:;3228:0;3229:;3230:;3231:;3232:;3233:;3234:;3235:;3236:;3237:;3238:;3239:;3\
    240:;3241:;3242:;3243:;3244:;3245:;3246:;3247:;3248:;3249:;3250:;3251:;3252:;3253:;3254:;3\
    255:;3256:;3257:;3258:;3259:;3260:;3261:;3262:;3263:;3264:;3265:;3266:;3267:;3268:;3269:;3\
    270:;3271:;3272:;3234:0;3233:0;3235:0;3237:0;3236:0;3238:0;3239:0;3240:0;3241:0;3243:0;324\
    2:0;3244:0;3245:0;3247:0;3246:0;3248:0;3249:0;3250:0;3251:0;3253:0;3252:0;3254:0;3256:0;32\
    55:0;3257:0;3258:0;3259:0;3260:0;3261:0;3263:0;3262:0;3264:0;3265:0;3267:0;3266:0;3268:0;3\
    269:0;3270:0;3271:0;3272:0;3273:;3273:0;3274:;3275:;3275:0;3276:;3277:;3278:;3278:0;3279:;\
    3280:;3280:0;3281:;3282:;3283:;3283:0;3284:;3285:;3286:;3286:0;3287:;3288:;3288:0;3289:;32\
    90:;3290:0;3291:;3292:;3293:;3294:;3294:0;3295:;3296:;3296:0;3297:;3298:;3299:;3299:0;3300\
    :;3301:;3302:;3303:;3303:0;3304:"
/-- The recorded number of reversed routes for row 021. -/
def RouteRow021Reversals : ℕ := 32766

/-- The route validity condition for a column of row 021. -/
abbrev RouteRow021Check (j : Fin 318) : Prop :=
  let route := (RouteRow021[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow021Reversals j.val == 1)
    (21, 21 + j.val) = true

theorem RouteRow021OK : ∀ j : Fin 318, RouteRow021Check j :=
  Scan346350.checkRow (w := 318) RouteRow021 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow021Reversals j == 1)
    (21, 21 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 037. -/
def RouteRow037 : Array (Route 2) := doubleRoutes% "3305:;3306:;3307:;3308:;3309:;3310:;3311:;3312\
    :;3313:;3314:;3315:;3316:;3317:;3318:;3319:;3320:;3321:;3322:;3323:;3324:;3325:;3326:;3327:;33\
    28:;3329:;3330:;3331:;3332:;3333:;3334:;3335:;3336:;3337:;3338:;3339:;3340:;3341:;3342:;3343:;\
    3344:;3345:;3346:;3347:;3348:;3349:;3350:;3351:;3352:;3353:;3354:;3355:;3356:;3357:;3358:;3359\
    :;3360:;3361:;3362:;3363:;3364:;3365:;3366:;3367:;3368:;3369:;3370:;3371:;3372:;3373:;3374:;33\
    75:;3376:;3377:;3378:;3379:;3380:;3381:;3382:;3383:;3384:;3385:;3386:;3387:;3388:;3389:;3390:;\
    3391:;3392:;3393:;3394:;3395:;3396:;3397:;3398:;3399:;3400:;3401:;3402:;3403:;3404:;3405:;3406\
    :;3407:;3408:;3409:;3410:;3411:;3412:;3413:;3414:;3415:;3416:;3417:;3418:;3419:;3420:;3421:;34\
    22:;3423:;3424:;3425:;3426:;3427:;3428:;3429:;3430:;3431:;3432:;3433:;3434:;3435:;3436:;3437:;\
    3438:;3439:;3440:;3441:;3442:;3443:;3444:;3445:;3446:;3447:;3448:;3449:;3450:;3451:;3452:;3453\
    :;3454:;3455:;3456:;3457:;3458:;3459:;3460:;3461:;3462:;3463:;3464:;3465:;3466:;3467:;3468:;34\
    69:;3470:;3471:;3472:;3473:;3474:;3475:;3476:;3477:;3478:;3479:;3480:;3481:;3482:;3483:;3484:;\
    3485:;3486:;3487:;3488:;3489:;3490:;3491:;3492:;3493:;3494:;3495:;3496:;3497:;3498:;3499:;3500\
    :;3501:;3502:;3503:;3504:;3505:;3506:;3507:;3508:;3509:;3510:;3511:;3512:;3513:;3514:;3515:;35\
    16:;3517:;3518:;3519:;3520:;3521:;3522:;3523:;3524:;3525:;3526:;3527:;3528:;3529:;3530:;3531:;\
    3532:;3533:;3534:;3535:;3536:;3537:;3538:;3539:;3540:;3541:;3542:;3543:;3544:;3545:;3546:;3547\
    :;3548:;3549:;3550:;3551:;3552:;3553:;3554:;3555:;3556:;3557:;3558:;3559:;3560:;3561:;3562:;35\
    63:;3564:;3565:;3566:;3567:;3568:;3569:;3570:;3571:;3572:;3573:;3574:;3575:;3576:;3577:;3578:;\
    3579:;3580:;3581:;3582:;3583:;3584:;3585:;3586:;3587:;3588:;3589:;3590:;3591:;3592:;3593:;3594\
    :;3595:;3596:;3597:;3598:;3599:;3600:;3601:;3602:;3603:;3604:;3605:;3606:"
/-- The recorded number of reversed routes for row 037. -/
def RouteRow037Reversals : ℕ := 0

/-- The route validity condition for a column of row 037. -/
abbrev RouteRow037Check (j : Fin 302) : Prop :=
  let route := (RouteRow037[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow037Reversals j.val == 1)
    (37, 37 + j.val) = true

theorem RouteRow037OK : ∀ j : Fin 302, RouteRow037Check j :=
  Scan346350.checkRow (w := 302) RouteRow037 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow037Reversals j == 1)
    (37, 37 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 039. -/
def RouteRow039 : Array (Route 2) := doubleRoutes% "3607:;3608:;3311:1;3311:10;3609:;3610:;361\
    1:;3612:;3613:;3614:;3615:;3616:;3617:;3618:;3619:;3620:;3621:;3622:;3623:;3624:;3625:;362\
    6:;3627:;3628:;3629:;3630:;3631:;3632:;3633:;3634:;3635:;3636:;3637:;3638:;3639:;3640:;364\
    1:;3642:;3643:;3644:;3645:;3646:;3647:;3648:;3649:;3650:;3651:;3652:;3653:;3654:;3614:0;36\
    15:0;3612:0;3613:0;3616:0;3617:0;3620:0;3621:0;3618:0;3619:0;3622:0;3623:0;3624:0;3625:0;3\
    626:0;3628:0;3627:0;3629:0;3630:0;3632:0;3631:0;3633:0;3634:0;3635:0;3637:0;3636:0;3638:0;\
    3640:0;3639:0;3641:0;3642:0;3643:0;3644:0;3646:0;3645:0;3647:0;3648:0;3650:0;3649:0;3651:0\
    \x3b3652:0;3653:0;3654:0;3655:;3655:0;3656:;3657:;3657:0;3658:;3659:;3660:;3660:0;3661:;36\
    61:0;3662:;3663:;3664:;3664:0;3665:;3666:;3667:;3667:0;3668:;3668:0;3669:;3670:;3670:0;367\
    1:;3672:;3673:;3674:;3674:0;3675:;3675:0;3676:;3677:;3678:;3678:0;3679:;3680:;3681:;3682:;\
    3682:0;3683:;3684:;3683:0;3684:0;3685:;3686:;3687:;3688:;3687:0;3688:0;3689:;3690:;3691:;3\
    692:;3693:;3694:;3694:0;3695:;3696:;3697:;3697:0;3698:;3699:;3700:;3701:;3701:0;3702:;3703\
    :;3703:0;3704:;3705:;3706:;3707:;3708:;3708:0;3709:;3710:;3711:;3711:0;3712:;3713:;3714:;3\
    715:;3716:;3717:;3718:;3719:;3720:;3721:;3722:;3723:;3724:;3725:;3726:;3727:;3728:;3729:;3\
    730:;3731:;3732:;3733:;3734:;3735:;3736:;3737:;3738:;3739:;3740:;3741:;3742:;3743:;3744:;3\
    745:;3746:;3747:;3748:;3749:;3750:;3751:;3752:;3753:;3754:;3755:;3717:0;3716:0;3718:0;3720\
    :0;3719:0;3721:0;3722:0;3723:0;3724:0;3726:0;3725:0;3727:0;3728:0;3730:0;3729:0;3731:0;373\
    2:0;3733:0;3734:0;3736:0;3735:0;3737:0;3739:0;3738:0;3740:0;3741:0;3742:0;3743:0;3744:0;37\
    46:0;3745:0;3747:0;3748:0;3750:0;3749:0;3751:0;3752:0;3753:0;3754:0;3755:0;3756:;3756:0;37\
    57:;3758:;3758:0;3759:;3760:;3761:;3761:0;3762:;3763:;3763:0;3764:;3765:;3766:;3766:0;3767\
    :;3768:;3769:;3769:0;3770:;3771:;3771:0;3772:;3773:;3773:0;3774:;3775:;3776:;3777:;3777:0;\
    3778:;3779:;3779:0;3780:;3781:;3782:;3782:0;3783:;3784:;3785:;3786:;3786:0;3787:"
/-- The recorded number of reversed routes for row 039. -/
def RouteRow039Reversals : ℕ := 12

/-- The route validity condition for a column of row 039. -/
abbrev RouteRow039Check (j : Fin 300) : Prop :=
  let route := (RouteRow039[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow039Reversals j.val == 1)
    (39, 39 + j.val) = true

theorem RouteRow039OK : ∀ j : Fin 300, RouteRow039Check j :=
  Scan346350.checkRow (w := 300) RouteRow039 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow039Reversals j == 1)
    (39, 39 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block346
end

section
namespace EN.Certificate.ReplayFlagActions.Block346


open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The flag-action routes for row index 040. -/
def RouteRow040 : Array (Route 2) := doubleRoutes% "3788:;3312:1;3312:10;3610:1;3789:;3790:;37\
    91:;3792:;3793:;3794:;3795:;3796:;3797:;3798:;3799:;3800:;3801:;3802:;3803:;3804:;3805:;38\
    06:;3807:;3808:;3809:;3810:;3811:;3812:;3813:;3814:;3815:;3816:;3817:;3818:;3819:;3820:;38\
    21:;3822:;3823:;3824:;3825:;3826:;3827:;3828:;3829:;3830:;3831:;3832:;3833:;3793:0;3794:0;\
    3791:0;3792:0;3795:0;3796:0;3799:0;3800:0;3797:0;3798:0;3801:0;3802:0;3803:0;3804:0;3805:0\
    \x3b3807:0;3806:0;3808:0;3809:0;3811:0;3810:0;3812:0;3813:0;3814:0;3816:0;3815:0;3817:0;38\
    19:0;3818:0;3820:0;3821:0;3822:0;3823:0;3825:0;3824:0;3826:0;3827:0;3829:0;3828:0;3830:0;3\
    831:0;3832:0;3833:0;3834:;3834:0;3835:;3836:;3836:0;3837:;3838:;3839:;3839:0;3840:;3840:0;\
    3841:;3842:;3843:;3843:0;3844:;3845:;3846:;3846:0;3847:;3847:0;3848:;3849:;3849:0;3850:;38\
    51:;3852:;3853:;3853:0;3854:;3854:0;3855:;3856:;3857:;3857:0;3858:;3859:;3860:;3861:;3861:\
    0;3862:;3863:;3862:0;3863:0;3864:;3865:;3866:;3867:;3866:0;3867:0;3868:;3869:;3870:;3871:;\
    3872:;3873:;3873:0;3874:;3875:;3876:;3876:0;3877:;3878:;3879:;3880:;3880:0;3881:;3882:;388\
    2:0;3883:;3884:;3885:;3886:;3887:;3887:0;3888:;3889:;3890:;3890:0;3891:;3892:;3893:;3894:;\
    3895:;3896:;3897:;3898:;3899:;3900:;3901:;3902:;3903:;3904:;3905:;3906:;3907:;3908:;3909:;\
    3910:;3911:;3912:;3913:;3914:;3915:;3916:;3917:;3918:;3919:;3920:;3921:;3922:;3923:;3924:;\
    3925:;3926:;3927:;3928:;3929:;3930:;3931:;3932:;3933:;3934:;3896:0;3895:0;3897:0;3899:0;38\
    98:0;3900:0;3901:0;3902:0;3903:0;3905:0;3904:0;3906:0;3907:0;3909:0;3908:0;3910:0;3911:0;3\
    912:0;3913:0;3915:0;3914:0;3916:0;3918:0;3917:0;3919:0;3920:0;3921:0;3922:0;3923:0;3925:0;\
    3924:0;3926:0;3927:0;3929:0;3928:0;3930:0;3931:0;3932:0;3933:0;3934:0;3935:;3935:0;3936:;3\
    937:;3937:0;3938:;3939:;3940:;3940:0;3941:;3942:;3942:0;3943:;3944:;3945:;3945:0;3946:;394\
    7:;3948:;3948:0;3949:;3950:;3950:0;3951:;3952:;3952:0;3953:;3954:;3955:;3956:;3956:0;3957:\
    \x3b3958:;3958:0;3959:;3960:;3961:;3961:0;3962:;3963:;3964:;3965:;3965:0;3966:"
/-- The recorded number of reversed routes for row 040. -/
def RouteRow040Reversals : ℕ := 14

/-- The route validity condition for a column of row 040. -/
abbrev RouteRow040Check (j : Fin 299) : Prop :=
  let route := (RouteRow040[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow040Reversals j.val == 1)
    (40, 40 + j.val) = true

theorem RouteRow040OK : ∀ j : Fin 299, RouteRow040Check j :=
  Scan346350.checkRow (w := 299) RouteRow040 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow040Reversals j == 1)
    (40, 40 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 045. -/
def RouteRow045 : Array (Route 2) := doubleRoutes% "3967:;3968:;3969:;3970:;3971:;3972:;3973:;\
    3968:1;3969:1;3970:1;3971:1;3972:1;3973:1;3974:;3975:;3976:;3977:;3978:;3979:;3980:;3981:;\
    3982:;3983:;3984:;3985:;3981:1;3982:1;3983:1;3977:1;3978:1;3979:1;3980:1;3984:1;3985:1;398\
    6:;3987:;3988:;3989:;3986:1;3987:1;3988:1;3989:1;3990:;3991:;3970:0;3971:0;3968:0;3969:0;3\
    972:0;3973:0;3970:10;3971:10;3968:10;3969:10;3972:10;3973:10;3974:0;3975:0;3976:0;3978:0;3\
    977:0;3979:0;3980:0;3982:0;3981:0;3983:0;3984:0;3985:0;3982:10;3981:10;3983:10;3978:10;397\
    7:10;3979:10;3980:10;3984:10;3985:10;3987:0;3986:0;3988:0;3989:0;3987:10;3986:10;3988:10;3\
    989:10;3990:0;3991:0;3992:;3992:0;3993:;3992:1;3992:10;3993:1;3994:;3995:;3995:0;3996:;399\
    6:0;3997:;3998:;3999:;3999:0;4000:;4001:;4002:;4002:0;3999:1;3999:10;4000:1;3996:1;3996:10\
    \x3b3997:1;3998:1;4001:1;4002:1;4002:10;4003:;4003:0;4004:;4005:;4003:1;4003:10;4004:1;400\
    5:1;4006:;4007:;4007:0;4008:;4009:;4008:0;4009:0;4010:;4011:;4008:1;4009:1;4008:10;4009:10\
    \x3b4010:1;4011:1;4012:;4013:;4014:;4015:;4015:0;4016:;4017:;4018:;4018:0;4019:;4020:;4021\
    :;4018:1;4018:10;4019:1;4015:1;4015:10;4016:1;4017:1;4020:1;4021:1;4022:;4022:0;4023:;4024\
    :;4022:1;4022:10;4023:1;4024:1;4025:;4026:;4027:;4028:;4029:;4027:1;4028:1;4029:1;4030:;40\
    31:;4032:;4033:;4034:;4035:;4036:;4037:;4038:;4039:;4040:;4041:;4042:;4037:1;4038:1;4039:1\
    \x3b4033:1;4034:1;4035:1;4036:1;4040:1;4041:1;4042:1;4043:;4044:;4045:;4046:;4043:1;4044:1\
    \x3b4045:1;4046:1;4047:;4048:;4049:;4028:0;4027:0;4029:0;4028:10;4027:10;4029:10;4030:0;40\
    31:0;4032:0;4034:0;4033:0;4035:0;4036:0;4038:0;4037:0;4039:0;4040:0;4041:0;4042:0;4038:10;\
    4037:10;4039:10;4034:10;4033:10;4035:10;4036:10;4040:10;4041:10;4042:10;4044:0;4043:0;4045\
    :0;4046:0;4044:10;4043:10;4045:10;4046:10;4047:0;4048:0;4049:0;4050:;4050:0;4051:;4050:1;4\
    050:10;4051:1;4052:;4053:;4053:0;4054:;4055:;4055:0;4056:;4057:;4058:;4058:0;4059:;4060:;4\
    061:;4061:0;4062:;4058:1;4058:10;4059:1;4055:1;4055:10;4056:1;4057:1;4060:1;4061:1;4061:10\
    \x3b4062:1;4063:;4063:0;4064:;4065:;4063:1;4063:10;4064:1;4065:1;4066:;4067:;4067:0;4068:"
/-- The recorded number of reversed routes for row 045. -/
def RouteRow045Reversals : ℕ := 0

/-- The route validity condition for a column of row 045. -/
abbrev RouteRow045Check (j : Fin 294) : Prop :=
  let route := (RouteRow045[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow045Reversals j.val == 1)
    (45, 45 + j.val) = true

theorem RouteRow045OK : ∀ j : Fin 294, RouteRow045Check j :=
  Scan346350.checkRow (w := 294) RouteRow045 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow045Reversals j == 1)
    (45, 45 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 046. -/
def RouteRow046 : Array (Route 2) := doubleRoutes% "4069:;4070:;4071:;4072:;4073:;4074:;4075:;4076\
    :;4077:;4078:;4079:;4080:;4081:;4082:;4083:;4084:;4085:;4086:;4087:;4088:;4089:;4090:;4091:;40\
    92:;4093:;4094:;4095:;4096:;4097:;4098:;4099:;4100:;4101:;4102:;4103:;4104:;4105:;4106:;4107:;\
    4108:;4109:;4110:;4111:;4112:;4113:;4114:;4115:;4116:;4117:;4118:;4119:;4120:;4121:;4122:;4123\
    :;4124:;4125:;4126:;4127:;4128:;4129:;4130:;4131:;4132:;4133:;4134:;4135:;4136:;4137:;4138:;41\
    39:;4140:;4141:;4142:;4143:;4144:;4145:;4146:;4147:;4148:;4149:;4150:;4151:;4152:;4153:;4154:;\
    4155:;4156:;4157:;4158:;4159:;4160:;4161:;4162:;4163:;4164:;4165:;4166:;4167:;4168:;4169:;4170\
    :;4171:;4172:;4173:;4174:;4175:;4176:;4177:;4178:;4179:;4180:;4181:;4182:;4183:;4184:;4185:;41\
    86:;4187:;4188:;4189:;4190:;4191:;4192:;4193:;4194:;4195:;4196:;4197:;4198:;4199:;4200:;4201:;\
    4202:;4203:;4204:;4205:;4206:;4207:;4208:;4209:;4210:;4211:;4212:;4213:;4214:;4215:;4216:;4217\
    :;4218:;4219:;4220:;4221:;4222:;4223:;4224:;4225:;4226:;4227:;4228:;4229:;4230:;4231:;4232:;42\
    33:;4234:;4235:;4236:;4237:;4238:;4239:;4240:;4241:;4242:;4243:;4244:;4245:;4246:;4247:;4248:;\
    4249:;4250:;4251:;4252:;4253:;4254:;4255:;4256:;4257:;4258:;4259:;4260:;4261:;4262:;4263:;4264\
    :;4265:;4266:;4267:;4268:;4269:;4270:;4271:;4272:;4273:;4274:;4275:;4276:;4277:;4278:;4279:;42\
    80:;4281:;4282:;4283:;4284:;4285:;4286:;4287:;4288:;4289:;4290:;4291:;4292:;4293:;4294:;4295:;\
    4296:;4297:;4298:;4299:;4300:;4301:;4302:;4303:;4304:;4305:;4306:;4307:;4308:;4309:;4310:;4311\
    :;4312:;4313:;4314:;4315:;4316:;4317:;4318:;4319:;4320:;4321:;4322:;4323:;4324:;4325:;4326:;43\
    27:;4328:;4329:;4330:;4331:;4332:;4333:;4334:;4335:;4336:;4337:;4338:;4339:;4340:;4341:;4342:;\
    4343:;4344:;4345:;4346:;4347:;4348:;4349:;4350:;4351:;4352:;4353:;4354:;4355:;4356:;4357:;4358\
    :;4359:;4360:;4361:"
/-- The recorded number of reversed routes for row 046. -/
def RouteRow046Reversals : ℕ := 0

/-- The route validity condition for a column of row 046. -/
abbrev RouteRow046Check (j : Fin 293) : Prop :=
  let route := (RouteRow046[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow046Reversals j.val == 1)
    (46, 46 + j.val) = true

theorem RouteRow046OK : ∀ j : Fin 293, RouteRow046Check j :=
  Scan346350.checkRow (w := 293) RouteRow046 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow046Reversals j == 1)
    (46, 46 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 047. -/
def RouteRow047 : Array (Route 2) := doubleRoutes% "4362:;4363:;4364:;4365:;4366:;4076:1;4367:\
    \x3b4368:;4369:;4370:;4371:;4372:;4373:;4374:;4375:;4376:;4377:;4378:;4379:;4380:;4381:;43\
    82:;4383:;4384:;4385:;4386:;4387:;4388:;4389:;4390:;4391:;4392:;4393:;4394:;4395:;4396:;43\
    97:;4398:;4399:;4400:;4401:;4402:;4403:;4404:;4115:0;4405:;4406:;4407:;4408:;4409:;4121:10\
    \x3b4410:;4411:;4412:;4413:;4414:;4415:;4416:;4417:;4418:;4419:;4420:;4421:;4422:;4423:;44\
    24:;4425:;4426:;4427:;4428:;4429:;4430:;4431:;4432:;4433:;4434:;4435:;4436:;4437:;4438:;44\
    39:;4440:;4441:;4442:;4443:;4444:;4445:;4446:;4447:;4448:;4449:;4450:;4451:;4452:;4453:;44\
    54:;4455:;4456:;4457:;4458:;4459:;4460:;4461:;4462:;4463:;4464:;4465:;4466:;4467:;4468:;44\
    69:;4470:;4471:;4472:;4473:;4474:;4475:;4476:;4477:;4478:;4479:;4480:;4481:;4482:;4483:;44\
    84:;4485:;4486:;4487:;4488:;4489:;4490:;4491:;4492:;4493:;4494:;4495:;4496:;4497:;4498:;44\
    99:;4500:;4501:;4502:;4503:;4504:;4505:;4506:;4507:;4508:;4509:;4510:;4511:;4512:;4513:;45\
    14:;4515:;4516:;4517:;4518:;4519:;4520:;4521:;4522:;4523:;4524:;4525:;4526:;4527:;4528:;45\
    29:;4530:;4531:;4532:;4533:;4534:;4535:;4536:;4537:;4538:;4539:;4540:;4541:;4542:;4543:;45\
    44:;4545:;4546:;4547:;4548:;4549:;4550:;4551:;4552:;4553:;4554:;4555:;4556:;4557:;4558:;45\
    59:;4560:;4561:;4562:;4563:;4564:;4565:;4566:;4567:;4568:;4569:;4570:;4571:;4572:;4573:;45\
    74:;4575:;4576:;4577:;4578:;4579:;4580:;4581:;4582:;4583:;4584:;4585:;4586:;4587:;4588:;45\
    89:;4590:;4591:;4592:;4593:;4594:;4595:;4596:;4597:;4598:;4599:;4600:;4601:;4602:;4603:;46\
    04:;4605:;4606:;4607:;4608:;4609:;4610:;4611:;4612:;4613:;4614:;4615:;4616:;4617:;4618:;46\
    19:;4620:;4621:;4622:;4623:;4624:;4625:;4626:;4627:;4628:;4629:;4630:;4631:;4632:;4633:;46\
    34:;4635:;4636:;4637:;4638:;4639:;4640:;4641:;4642:;4643:;4644:;4645:;4646:;4647:;4648:;46\
    49:;4650:"
/-- The recorded number of reversed routes for row 047. -/
def RouteRow047Reversals : ℕ := 1143492092887072

/-- The route validity condition for a column of row 047. -/
abbrev RouteRow047Check (j : Fin 292) : Prop :=
  let route := (RouteRow047[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow047Reversals j.val == 1)
    (47, 47 + j.val) = true

theorem RouteRow047OK : ∀ j : Fin 292, RouteRow047Check j :=
  Scan346350.checkRow (w := 292) RouteRow047 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow047Reversals j == 1)
    (47, 47 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block346
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block346


open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The flag-action routes for row index 048. -/
def RouteRow048 : Array (Route 2) := doubleRoutes% "4651:;4652:;4653:;4654:;4077:1;4368:1;4655:;46\
    56:;4657:;4658:;4659:;4660:;4661:;4662:;4663:;4664:;4665:;4666:;4667:;4668:;4669:;4670:;4671:;\
    4672:;4673:;4674:;4675:;4676:;4677:;4678:;4679:;4680:;4681:;4682:;4683:;4684:;4685:;4686:;4687\
    :;4688:;4689:;4690:;4691:;4112:0;4403:0;4692:;4693:;4694:;4695:;4118:10;4408:10;4696:;4697:;46\
    98:;4699:;4700:;4701:;4702:;4703:;4704:;4705:;4706:;4707:;4708:;4709:;4710:;4711:;4712:;4713:;\
    4714:;4715:;4716:;4717:;4718:;4719:;4720:;4721:;4722:;4723:;4724:;4725:;4726:;4727:;4728:;4729\
    :;4730:;4731:;4732:;4733:;4734:;4735:;4736:;4737:;4738:;4739:;4740:;4741:;4742:;4743:;4744:;47\
    45:;4746:;4747:;4748:;4749:;4750:;4751:;4752:;4753:;4754:;4755:;4756:;4757:;4758:;4759:;4760:;\
    4761:;4762:;4763:;4764:;4765:;4766:;4767:;4768:;4769:;4770:;4771:;4772:;4773:;4774:;4775:;4776\
    :;4777:;4778:;4779:;4780:;4781:;4782:;4783:;4784:;4785:;4786:;4787:;4788:;4789:;4790:;4791:;47\
    92:;4793:;4794:;4795:;4796:;4797:;4798:;4799:;4800:;4801:;4802:;4803:;4804:;4805:;4806:;4807:;\
    4808:;4809:;4810:;4811:;4812:;4813:;4814:;4815:;4816:;4817:;4818:;4819:;4820:;4821:;4822:;4823\
    :;4824:;4825:;4826:;4827:;4828:;4829:;4830:;4831:;4832:;4833:;4834:;4835:;4836:;4837:;4838:;48\
    39:;4840:;4841:;4842:;4843:;4844:;4845:;4846:;4847:;4848:;4849:;4850:;4851:;4852:;4853:;4854:;\
    4855:;4856:;4857:;4858:;4859:;4860:;4861:;4862:;4863:;4864:;4865:;4866:;4867:;4868:;4869:;4870\
    :;4871:;4872:;4873:;4874:;4875:;4876:;4877:;4878:;4879:;4880:;4881:;4882:;4883:;4884:;4885:;48\
    86:;4887:;4888:;4889:;4890:;4891:;4892:;4893:;4894:;4895:;4896:;4897:;4898:;4899:;4900:;4901:;\
    4902:;4903:;4904:;4905:;4906:;4907:;4908:;4909:;4910:;4911:;4912:;4913:;4914:;4915:;4916:;4917\
    :;4918:;4919:;4920:;4921:;4922:;4923:;4924:;4925:;4926:;4927:;4928:;4929:;4930:;4931:;4932:;49\
    33:;4934:;4935:"
/-- The recorded number of reversed routes for row 048. -/
def RouteRow048Reversals : ℕ := 1715238139330608

/-- The route validity condition for a column of row 048. -/
abbrev RouteRow048Check (j : Fin 291) : Prop :=
  let route := (RouteRow048[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow048Reversals j.val == 1)
    (48, 48 + j.val) = true

theorem RouteRow048OK : ∀ j : Fin 291, RouteRow048Check j :=
  Scan346350.checkRow (w := 291) RouteRow048 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow048Reversals j == 1)
    (48, 48 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 049. -/
def RouteRow049 : Array (Route 2) := doubleRoutes% "4936:;4937:;4938:;4078:1;4369:1;4656:1;493\
    9:;4940:;4941:;4942:;4943:;4944:;4945:;4946:;4947:;4948:;4949:;4950:;4951:;4952:;4953:;495\
    4:;4955:;4956:;4957:;4958:;4959:;4960:;4961:;4962:;4963:;4964:;4965:;4966:;4967:;4968:;496\
    9:;4970:;4971:;4972:;4691:0;4973:;4113:0;4404:0;4974:;4975:;4695:10;4976:;4119:10;4409:10;\
    4977:;4978:;4979:;4980:;4981:;4982:;4983:;4984:;4985:;4986:;4987:;4988:;4989:;4990:;4991:;\
    4992:;4993:;4994:;4995:;4996:;4997:;4998:;4999:;5000:;5001:;5002:;5003:;5004:;5005:;5006:;\
    5007:;5008:;5009:;5010:;5011:;5012:;5013:;5014:;5015:;5016:;5017:;5018:;5019:;5020:;5021:;\
    5022:;5023:;5024:;5025:;5026:;5027:;5028:;5029:;5030:;5031:;5032:;5033:;5034:;5035:;5036:;\
    5037:;5038:;5039:;5040:;5041:;5042:;5043:;5044:;5045:;5046:;5047:;5048:;5049:;5050:;5051:;\
    5052:;5053:;5054:;5055:;5056:;5057:;5058:;5059:;5060:;5061:;5062:;5063:;5064:;5065:;5066:;\
    5067:;5068:;5069:;5070:;5071:;5072:;5073:;5074:;5075:;5076:;5077:;5078:;5079:;5080:;5081:;\
    5082:;5083:;5084:;5085:;5086:;5087:;5088:;5089:;5090:;5091:;5092:;5093:;5094:;5095:;5096:;\
    5097:;5098:;5099:;5100:;5101:;5102:;5103:;5104:;5105:;5106:;5107:;5108:;5109:;5110:;5111:;\
    5112:;5113:;5114:;5115:;5116:;5117:;5118:;5119:;5120:;5121:;5122:;5123:;5124:;5125:;5126:;\
    5127:;5128:;5129:;5130:;5131:;5132:;5133:;5134:;5135:;5136:;5137:;5138:;5139:;5140:;5141:;\
    5142:;5143:;5144:;5145:;5146:;5147:;5148:;5149:;5150:;5151:;5152:;5153:;5154:;5155:;5156:;\
    5157:;5158:;5159:;5160:;5161:;5162:;5163:;5164:;5165:;5166:;5167:;5168:;5169:;5170:;5171:;\
    5172:;5173:;5174:;5175:;5176:;5177:;5178:;5179:;5180:;5181:;5182:;5183:;5184:;5185:;5186:;\
    5187:;5188:;5189:;5190:;5191:;5192:;5193:;5194:;5195:;5196:;5197:;5198:;5199:;5200:;5201:;\
    5202:;5203:;5204:;5205:;5206:;5207:;5208:;5209:;5210:;5211:;5212:;5213:;5214:;5215:;5216:"
/-- The recorded number of reversed routes for row 049. -/
def RouteRow049Reversals : ℕ := 929087325470776

/-- The route validity condition for a column of row 049. -/
abbrev RouteRow049Check (j : Fin 290) : Prop :=
  let route := (RouteRow049[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow049Reversals j.val == 1)
    (49, 49 + j.val) = true

theorem RouteRow049OK : ∀ j : Fin 290, RouteRow049Check j :=
  Scan346350.checkRow (w := 290) RouteRow049 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow049Reversals j == 1)
    (49, 49 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 050. -/
def RouteRow050 : Array (Route 2) := doubleRoutes% "5217:;5218:;4079:1;4370:1;4657:1;4940:1;5219:;\
    5220:;5221:;5222:;5223:;5224:;5225:;5226:;5227:;5228:;5229:;5230:;5231:;5232:;5233:;5234:;5235\
    :;5236:;5237:;5238:;5239:;5240:;5241:;5242:;5243:;5244:;5245:;5246:;5247:;5248:;5249:;5250:;52\
    51:;4692:0;4974:0;4116:0;4406:0;5252:;5253:;4696:10;4977:10;4122:10;4411:10;5254:;5255:;5256:;\
    5257:;5258:;5259:;5260:;5261:;5262:;5263:;5264:;5265:;5266:;5267:;5268:;5269:;5270:;5271:;5272\
    :;5273:;5274:;5275:;5276:;5277:;5278:;5279:;5280:;5281:;5282:;5283:;5284:;5285:;5286:;5287:;52\
    88:;5289:;5290:;5291:;5292:;5293:;5294:;5295:;5296:;5297:;5298:;5299:;5300:;5301:;5302:;5303:;\
    5304:;5305:;5306:;5307:;5308:;5309:;5310:;5311:;5312:;5313:;5314:;5315:;5316:;5317:;5318:;5319\
    :;5320:;5321:;5322:;5323:;5324:;5325:;5326:;5327:;5328:;5329:;5330:;5331:;5332:;5333:;5334:;53\
    35:;5336:;5337:;5338:;5339:;5340:;5341:;5342:;5343:;5344:;5345:;5346:;5347:;5348:;5349:;5350:;\
    5351:;5352:;5353:;5354:;5355:;5356:;5357:;5358:;5359:;5360:;5361:;5362:;5363:;5364:;5365:;5366\
    :;5367:;5368:;5369:;5370:;5371:;5372:;5373:;5374:;5375:;5376:;5377:;5378:;5379:;5380:;5381:;53\
    82:;5383:;5384:;5385:;5386:;5387:;5388:;5389:;5390:;5391:;5392:;5393:;5394:;5395:;5396:;5397:;\
    5398:;5399:;5400:;5401:;5402:;5403:;5404:;5405:;5406:;5407:;5408:;5409:;5410:;5411:;5412:;5413\
    :;5414:;5415:;5416:;5417:;5418:;5419:;5420:;5421:;5422:;5423:;5424:;5425:;5426:;5427:;5428:;54\
    29:;5430:;5431:;5432:;5433:;5434:;5435:;5436:;5437:;5438:;5439:;5440:;5441:;5442:;5443:;5444:;\
    5445:;5446:;5447:;5448:;5449:;5450:;5451:;5452:;5453:;5454:;5455:;5456:;5457:;5458:;5459:;5460\
    :;5461:;5462:;5463:;5464:;5465:;5466:;5467:;5468:;5469:;5470:;5471:;5472:;5473:;5474:;5475:;54\
    76:;5477:;5478:;5479:;5480:;5481:;5482:;5483:;5484:;5485:;5486:;5487:;5488:;5489:;5490:;5491:;\
    5492:;5493:"
/-- The recorded number of reversed routes for row 050. -/
def RouteRow050Reversals : ℕ := 536011918540860

/-- The route validity condition for a column of row 050. -/
abbrev RouteRow050Check (j : Fin 289) : Prop :=
  let route := (RouteRow050[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow050Reversals j.val == 1)
    (50, 50 + j.val) = true

theorem RouteRow050OK : ∀ j : Fin 289, RouteRow050Check j :=
  Scan346350.checkRow (w := 289) RouteRow050 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow050Reversals j == 1)
    (50, 50 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 051. -/
def RouteRow051 : Array (Route 2) := doubleRoutes% "5494:;4080:1;4371:1;4658:1;4941:1;5220:1;5\
    495:;5496:;5497:;5498:;5499:;5500:;5501:;5502:;5503:;5504:;5505:;5506:;5507:;5508:;5509:;5\
    510:;5511:;5512:;5513:;5514:;5515:;5516:;5517:;5518:;5519:;5520:;5521:;5522:;5523:;5524:;5\
    525:;5526:;4693:0;4975:0;4117:0;4407:0;5253:0;5527:;4697:10;4978:10;4123:10;4412:10;5255:1\
    0;5528:;5529:;5530:;5531:;5532:;5533:;5534:;5535:;5536:;5537:;5538:;5539:;5540:;5541:;5542\
    :;5543:;5544:;5545:;5546:;5547:;5548:;5549:;5550:;5551:;5552:;5553:;5554:;5555:;5556:;5557\
    :;5558:;5559:;5560:;5561:;5562:;5563:;5564:;5565:;5566:;5567:;5568:;5569:;5570:;5571:;5572\
    :;5573:;5574:;5575:;5576:;5577:;5578:;5579:;5580:;5581:;5582:;5583:;5584:;5585:;5586:;5587\
    :;5588:;5589:;5590:;5591:;5592:;5593:;5594:;5595:;5596:;5597:;5598:;5599:;5600:;5601:;5602\
    :;5603:;5604:;5605:;5606:;5607:;5608:;5609:;5610:;5611:;5612:;5613:;5614:;5615:;5616:;5617\
    :;5618:;5619:;5620:;5621:;5622:;5623:;5624:;5625:;5626:;5627:;5628:;5629:;5630:;5631:;5632\
    :;5633:;5634:;5635:;5636:;5637:;5638:;5639:;5640:;5641:;5642:;5643:;5644:;5645:;5646:;5647\
    :;5648:;5649:;5650:;5651:;5652:;5653:;5654:;5655:;5656:;5657:;5658:;5659:;5660:;5661:;5662\
    :;5663:;5664:;5665:;5666:;5667:;5668:;5669:;5670:;5671:;5672:;5673:;5674:;5675:;5676:;5677\
    :;5678:;5679:;5680:;5681:;5682:;5683:;5684:;5685:;5686:;5687:;5688:;5689:;5690:;5691:;5692\
    :;5693:;5694:;5695:;5696:;5697:;5698:;5699:;5700:;5701:;5702:;5703:;5704:;5705:;5706:;5707\
    :;5708:;5709:;5710:;5711:;5712:;5713:;5714:;5715:;5716:;5717:;5718:;5719:;5720:;5721:;5722\
    :;5723:;5724:;5725:;5726:;5727:;5728:;5729:;5730:;5731:;5732:;5733:;5734:;5735:;5736:;5737\
    :;5738:;5739:;5740:;5741:;5742:;5743:;5744:;5745:;5746:;5747:;5748:;5749:;5750:;5751:;5752\
    :;5753:;5754:;5755:;5756:;5757:;5758:;5759:;5760:;5761:;5762:;5763:;5764:;5765:;5766:"
/-- The recorded number of reversed routes for row 051. -/
def RouteRow051Reversals : ℕ := 553878982492222

/-- The route validity condition for a column of row 051. -/
abbrev RouteRow051Check (j : Fin 288) : Prop :=
  let route := (RouteRow051[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow051Reversals j.val == 1)
    (51, 51 + j.val) = true

theorem RouteRow051OK : ∀ j : Fin 288, RouteRow051Check j :=
  Scan346350.checkRow (w := 288) RouteRow051 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow051Reversals j == 1)
    (51, 51 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block346
end

section
namespace EN.Certificate.ReplayFlagActions.Block346


open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The flag-action routes for row index 058. -/
def RouteRow058 : Array (Route 2) := doubleRoutes% "5767:;5768:;5769:;5770:;5771:;5772:;5773:;\
    5774:;5775:;5776:;5777:;5778:;5774:1;5775:1;5776:1;5770:1;5771:1;5772:1;5773:1;5777:1;5778\
    :1;5779:;5780:;5781:;5782:;5779:1;5780:1;5781:1;5782:1;5783:;5784:;4698:0;4979:0;4124:0;44\
    13:0;5256:0;5529:0;4698:10;4979:10;4124:10;4413:10;5256:10;5529:10;5785:;5786:;5787:;5788:\
    \x3b5789:;5790:;5791:;5792:;5793:;5794:;5795:;5796:;5792:1;5793:1;5794:1;5788:1;5789:1;579\
    0:1;5791:1;5795:1;5796:1;5797:;5798:;5799:;5800:;5797:1;5798:1;5799:1;5800:1;5801:;5802:;5\
    803:;5804:;5805:;5803:1;5804:1;5805:1;5806:;5807:;5808:;5809:;5810:;5811:;5812:;5813:;5814\
    :;5815:;5816:;5817:;5818:;5813:1;5814:1;5815:1;5809:1;5810:1;5811:1;5812:1;5816:1;5817:1;5\
    818:1;5819:;5820:;5821:;5822:;5819:1;5820:1;5821:1;5822:1;5823:;5824:;5825:;5826:;5827:;58\
    28:;5829:;5830:;5831:;5826:1;5827:1;5828:1;5829:1;5830:1;5831:1;5832:;5833:;5834:;5835:;58\
    36:;5837:;5838:;5839:;5840:;5841:;5842:;5843:;5839:1;5840:1;5841:1;5835:1;5836:1;5837:1;58\
    38:1;5842:1;5843:1;5844:;5845:;5846:;5847:;5844:1;5845:1;5846:1;5847:1;5848:;5849:;5850:;5\
    851:;5852:;5850:1;5851:1;5852:1;5853:;5854:;5855:;5856:;5857:;5858:;5859:;5860:;5861:;5862\
    :;5863:;5864:;5865:;5860:1;5861:1;5862:1;5856:1;5857:1;5858:1;5859:1;5863:1;5864:1;5865:1;\
    5866:;5867:;5868:;5869:;5866:1;5867:1;5868:1;5869:1;5870:;5871:;5872:;5873:;5874:;5875:;58\
    73:1;5874:1;5875:1;5876:;5877:;5878:;5879:;5880:;5881:;5882:;5883:;5884:;5885:;5886:;5887:\
    \x3b5888:;5883:1;5884:1;5885:1;5879:1;5880:1;5881:1;5882:1;5886:1;5887:1;5888:1;5889:;5890\
    :;5891:;5892:;5889:1;5890:1;5891:1;5892:1;5893:;5894:;5895:;5896:;5897:;5898:;5896:1;5897:\
    1;5898:1;5899:;5900:;5901:;5902:;5903:;5904:;5905:;5906:;5907:;5908:;5909:;5910:;5911:;591\
    2:;5913:;5907:1;5908:1;5909:1;5903:1;5904:1;5905:1;5906:1;5910:1;5911:1;5912:1;5913:1;5914\
    :;5915:;5916:;5917:;5914:1;5915:1;5916:1;5917:1;5918:;5919:;5920:;5921:"
/-- The recorded number of reversed routes for row 058. -/
def RouteRow058Reversals : ℕ := 8793945538560

/-- The route validity condition for a column of row 058. -/
abbrev RouteRow058Check (j : Fin 281) : Prop :=
  let route := (RouteRow058[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow058Reversals j.val == 1)
    (58, 58 + j.val) = true

theorem RouteRow058OK : ∀ j : Fin 281, RouteRow058Check j :=
  Scan346350.checkRow (w := 281) RouteRow058 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow058Reversals j == 1)
    (58, 58 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 059. -/
def RouteRow059 : Array (Route 2) := doubleRoutes% "5922:;5923:;5924:;5925:;5926:;5927:;5928:;\
    5929:;5930:;5931:;5932:;5928:1;5929:1;5930:1;5924:1;5925:1;5926:1;5927:1;5931:1;5932:1;593\
    3:;5934:;5935:;5936:;5933:1;5934:1;5935:1;5936:1;5937:;5938:;4699:0;4980:0;4125:0;4414:0;5\
    257:0;5530:0;4699:10;4980:10;4125:10;4414:10;5257:10;5530:10;5786:0;5939:;5940:;5941:;5942\
    :;5943:;5944:;5945:;5946:;5947:;5948:;5949:;5945:1;5946:1;5947:1;5941:1;5942:1;5943:1;5944\
    :1;5948:1;5949:1;5950:;5951:;5952:;5953:;5950:1;5951:1;5952:1;5953:1;5954:;5955:;5956:;595\
    7:;5958:;5956:1;5957:1;5958:1;5959:;5960:;5961:;5962:;5963:;5964:;5965:;5966:;5967:;5968:;\
    5969:;5970:;5971:;5966:1;5967:1;5968:1;5962:1;5963:1;5964:1;5965:1;5969:1;5970:1;5971:1;59\
    72:;5973:;5974:;5975:;5972:1;5973:1;5974:1;5975:1;5976:;5977:;5978:;5979:;5980:;5981:;5982\
    :;5983:;5984:;5979:1;5980:1;5981:1;5982:1;5983:1;5984:1;5985:;5986:;5987:;5988:;5989:;5990\
    :;5991:;5992:;5993:;5994:;5995:;5996:;5992:1;5993:1;5994:1;5988:1;5989:1;5990:1;5991:1;599\
    5:1;5996:1;5997:;5998:;5999:;6000:;5997:1;5998:1;5999:1;6000:1;6001:;6002:;6003:;6004:;600\
    5:;6003:1;6004:1;6005:1;6006:;6007:;6008:;6009:;6010:;6011:;6012:;6013:;6014:;6015:;6016:;\
    6017:;6018:;6013:1;6014:1;6015:1;6009:1;6010:1;6011:1;6012:1;6016:1;6017:1;6018:1;6019:;60\
    20:;6021:;6022:;6019:1;6020:1;6021:1;6022:1;6023:;6024:;6025:;6026:;6027:;6028:;6026:1;602\
    7:1;6028:1;6029:;6030:;6031:;6032:;6033:;6034:;6035:;6036:;6037:;6038:;6039:;6040:;6041:;6\
    036:1;6037:1;6038:1;6032:1;6033:1;6034:1;6035:1;6039:1;6040:1;6041:1;6042:;6043:;6044:;604\
    5:;6042:1;6043:1;6044:1;6045:1;6046:;6047:;6048:;6049:;6050:;6051:;6049:1;6050:1;6051:1;60\
    52:;6053:;6054:;6055:;6056:;6057:;6058:;6059:;6060:;6061:;6062:;6063:;6064:;6065:;6066:;60\
    60:1;6061:1;6062:1;6056:1;6057:1;6058:1;6059:1;6063:1;6064:1;6065:1;6066:1;6067:;6068:;606\
    9:;6070:;6067:1;6068:1;6069:1;6070:1;6071:;6072:;6073:;6074:"
/-- The recorded number of reversed routes for row 059. -/
def RouteRow059Reversals : ℕ := 8795019280384

/-- The route validity condition for a column of row 059. -/
abbrev RouteRow059Check (j : Fin 280) : Prop :=
  let route := (RouteRow059[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow059Reversals j.val == 1)
    (59, 59 + j.val) = true

theorem RouteRow059OK : ∀ j : Fin 280, RouteRow059Check j :=
  Scan346350.checkRow (w := 280) RouteRow059 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow059Reversals j == 1)
    (59, 59 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 060. -/
def RouteRow060 : Array (Route 2) := doubleRoutes% "6075:;6076:;6077:;6078:;6079:;6080:;6081:;\
    6082:;6083:;6084:;6080:1;6081:1;6082:1;6076:1;6077:1;6078:1;6079:1;6083:1;6084:1;6085:;608\
    6:;6087:;6088:;6085:1;6086:1;6087:1;6088:1;6089:;6090:;4700:0;4981:0;4126:0;4415:0;5258:0;\
    5531:0;4700:10;4981:10;4126:10;4415:10;5258:10;5531:10;5787:0;5940:0;6091:;6092:;6093:;609\
    4:;6095:;6096:;6097:;6098:;6099:;6100:;6096:1;6097:1;6098:1;6092:1;6093:1;6094:1;6095:1;60\
    99:1;6100:1;6101:;6102:;6103:;6104:;6101:1;6102:1;6103:1;6104:1;6105:;6106:;6107:;6108:;61\
    09:;6107:1;6108:1;6109:1;6110:;6111:;6112:;6113:;6114:;6115:;6116:;6117:;6118:;6119:;6120:\
    \x3b6121:;6122:;6117:1;6118:1;6119:1;6113:1;6114:1;6115:1;6116:1;6120:1;6121:1;6122:1;6123\
    :;6124:;6125:;6126:;6123:1;6124:1;6125:1;6126:1;6127:;6128:;6129:;6130:;6131:;6132:;6133:;\
    6134:;6135:;6130:1;6131:1;6132:1;6133:1;6134:1;6135:1;6136:;6137:;6138:;6139:;6140:;6141:;\
    6142:;6143:;6144:;6145:;6146:;6147:;6143:1;6144:1;6145:1;6139:1;6140:1;6141:1;6142:1;6146:\
    1;6147:1;6148:;6149:;6150:;6151:;6148:1;6149:1;6150:1;6151:1;6152:;6153:;6154:;6155:;6156:\
    \x3b6154:1;6155:1;6156:1;6157:;6158:;6159:;6160:;6161:;6162:;6163:;6164:;6165:;6166:;6167:\
    \x3b6168:;6169:;6164:1;6165:1;6166:1;6160:1;6161:1;6162:1;6163:1;6167:1;6168:1;6169:1;6170\
    :;6171:;6172:;6173:;6170:1;6171:1;6172:1;6173:1;6174:;6175:;6176:;6177:;6178:;6179:;6177:1\
    \x3b6178:1;6179:1;6180:;6181:;6182:;6183:;6184:;6185:;6186:;6187:;6188:;6189:;6190:;6191:;\
    6192:;6187:1;6188:1;6189:1;6183:1;6184:1;6185:1;6186:1;6190:1;6191:1;6192:1;6193:;6194:;61\
    95:;6196:;6193:1;6194:1;6195:1;6196:1;6197:;6198:;6199:;6200:;6201:;6202:;6200:1;6201:1;62\
    02:1;6203:;6204:;6205:;6206:;6207:;6208:;6209:;6210:;6211:;6212:;6213:;6214:;6215:;6216:;6\
    217:;6211:1;6212:1;6213:1;6207:1;6208:1;6209:1;6210:1;6214:1;6215:1;6216:1;6217:1;6218:;62\
    19:;6220:;6221:;6218:1;6219:1;6220:1;6221:1;6222:;6223:;6224:;6225:"
/-- The recorded number of reversed routes for row 060. -/
def RouteRow060Reversals : ℕ := 8795556151296

/-- The route validity condition for a column of row 060. -/
abbrev RouteRow060Check (j : Fin 279) : Prop :=
  let route := (RouteRow060[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow060Reversals j.val == 1)
    (60, 60 + j.val) = true

theorem RouteRow060OK : ∀ j : Fin 279, RouteRow060Check j :=
  Scan346350.checkRow (w := 279) RouteRow060 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow060Reversals j == 1)
    (60, 60 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 061. -/
def RouteRow061 : Array (Route 2) := doubleRoutes% "6226:;6227:;6228:;6229:;6230:;6231:;6232:;\
    6233:;6234:;6235:;6236:;6237:;6238:;6239:;6240:;6241:;6242:;6243:;6244:;6245:;6246:;6247:;\
    6248:;6249:;6250:;6251:;6252:;6253:;4702:0;4983:0;4128:0;4417:0;5260:0;5533:0;4714:10;4995\
    :10;4140:10;4429:10;5272:10;5545:10;5789:0;5942:0;6093:0;6254:;6255:;6256:;6257:;6258:;625\
    9:;6260:;6261:;6262:;6263:;6264:;6265:;6266:;6267:;6268:;6269:;6270:;6271:;6272:;6273:;627\
    4:;6275:;6276:;6277:;6278:;6279:;6280:;6281:;6282:;6283:;6284:;6285:;6286:;6287:;6288:;628\
    9:;6290:;6291:;6292:;6293:;6294:;6295:;6296:;6297:;6298:;6299:;6300:;6301:;6302:;6303:;630\
    4:;6305:;6306:;6307:;6308:;6309:;6310:;6311:;6312:;6313:;6314:;6315:;6316:;6317:;6318:;631\
    9:;6320:;6321:;6322:;6323:;6324:;6325:;6326:;6327:;6328:;6329:;6330:;6331:;6332:;6333:;633\
    4:;6335:;6336:;6337:;6338:;6339:;6340:;6341:;6342:;6343:;6344:;6345:;6346:;6347:;6348:;634\
    9:;6350:;6351:;6352:;6353:;6354:;6355:;6356:;6357:;6358:;6359:;6360:;6361:;6362:;6363:;636\
    4:;6365:;6366:;6367:;6368:;6369:;6370:;6371:;6372:;6373:;6374:;6375:;6376:;6377:;6378:;637\
    9:;6380:;6381:;6382:;6383:;6384:;6385:;6386:;6387:;6388:;6389:;6390:;6391:;6392:;6393:;639\
    4:;6395:;6396:;6397:;6398:;6399:;6400:;6401:;6402:;6403:;6404:;6405:;6406:;6407:;6408:;640\
    9:;6410:;6411:;6412:;6413:;6414:;6415:;6416:;6417:;6418:;6419:;6420:;6421:;6422:;6423:;642\
    4:;6425:;6426:;6427:;6428:;6429:;6430:;6431:;6432:;6433:;6434:;6435:;6436:;6437:;6438:;643\
    9:;6440:;6441:;6442:;6443:;6444:;6445:;6446:;6447:;6448:;6449:;6450:;6451:;6452:;6453:;645\
    4:;6455:;6456:;6457:;6458:;6459:;6460:;6461:;6462:;6463:;6464:;6465:;6466:;6467:;6468:;646\
    9:;6470:;6471:;6472:;6473:;6474:;6475:;6476:;6477:;6478:;6479:;6480:;6481:;6482:;6483:;648\
    4:;6485:;6486:;6487:;6488:"
/-- The recorded number of reversed routes for row 061. -/
def RouteRow061Reversals : ℕ := 8795824586752

/-- The route validity condition for a column of row 061. -/
abbrev RouteRow061Check (j : Fin 278) : Prop :=
  let route := (RouteRow061[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow061Reversals j.val == 1)
    (61, 61 + j.val) = true

theorem RouteRow061OK : ∀ j : Fin 278, RouteRow061Check j :=
  Scan346350.checkRow (w := 278) RouteRow061 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow061Reversals j == 1)
    (61, 61 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block346
end

section
namespace EN.Certificate.ReplayFlagActions.Block346


open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The flag-action routes for row index 062. -/
def RouteRow062 : Array (Route 2) := doubleRoutes% "6489:;6490:;6491:;6492:;6493:;6494:;6495:;\
    6496:;6497:;6498:;6499:;6239:1;6500:;6501:;6502:;6503:;6504:;6505:;6506:;6507:;6508:;6509:\
    \x3b6510:;6511:;6512:;6513:;6514:;4701:0;4982:0;4127:0;4416:0;5259:0;5532:0;4713:10;4994:1\
    0;4139:10;4428:10;5271:10;5544:10;5788:0;5941:0;6092:0;6515:;6254:0;6516:;6517:;6518:;6519\
    :;6520:;6521:;6522:;6523:;6524:;6525:;6526:;6266:10;6527:;6528:;6529:;6530:;6531:;6532:;65\
    33:;6534:;6535:;6536:;6537:;6538:;6539:;6540:;6541:;6542:;6543:;6544:;6545:;6546:;6547:;65\
    48:;6549:;6550:;6551:;6552:;6553:;6554:;6555:;6556:;6557:;6558:;6559:;6560:;6561:;6562:;65\
    63:;6564:;6565:;6566:;6567:;6568:;6569:;6570:;6571:;6572:;6573:;6574:;6575:;6576:;6577:;65\
    78:;6579:;6580:;6581:;6582:;6583:;6584:;6585:;6586:;6587:;6588:;6589:;6590:;6591:;6592:;65\
    93:;6594:;6595:;6596:;6597:;6598:;6599:;6600:;6601:;6602:;6603:;6604:;6605:;6606:;6607:;66\
    08:;6609:;6610:;6611:;6612:;6613:;6614:;6615:;6616:;6617:;6618:;6619:;6620:;6621:;6622:;66\
    23:;6624:;6625:;6626:;6627:;6628:;6629:;6630:;6631:;6632:;6633:;6634:;6635:;6636:;6637:;66\
    38:;6639:;6640:;6641:;6642:;6643:;6644:;6645:;6646:;6647:;6648:;6649:;6650:;6651:;6652:;66\
    53:;6654:;6655:;6656:;6657:;6658:;6659:;6660:;6661:;6662:;6663:;6664:;6665:;6666:;6667:;66\
    68:;6669:;6670:;6671:;6672:;6673:;6674:;6675:;6676:;6677:;6678:;6679:;6680:;6681:;6682:;66\
    83:;6684:;6685:;6686:;6687:;6688:;6689:;6690:;6691:;6692:;6693:;6694:;6695:;6696:;6697:;66\
    98:;6699:;6700:;6701:;6702:;6703:;6704:;6705:;6706:;6707:;6708:;6709:;6710:;6711:;6712:;67\
    13:;6714:;6715:;6716:;6717:;6718:;6719:;6720:;6721:;6722:;6723:;6724:;6725:;6726:;6727:;67\
    28:;6729:;6730:;6731:;6732:;6733:;6734:;6735:;6736:;6737:;6738:;6739:;6740:;6741:;6742:;67\
    43:;6744:;6745:;6746:;6747:"
/-- The recorded number of reversed routes for row 062. -/
def RouteRow062Reversals : ℕ := 36041991024281600

/-- The route validity condition for a column of row 062. -/
abbrev RouteRow062Check (j : Fin 277) : Prop :=
  let route := (RouteRow062[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow062Reversals j.val == 1)
    (62, 62 + j.val) = true

theorem RouteRow062OK : ∀ j : Fin 277, RouteRow062Check j :=
  Scan346350.checkRow (w := 277) RouteRow062 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow062Reversals j == 1)
    (62, 62 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 063. -/
def RouteRow063 : Array (Route 2) := doubleRoutes% "6748:;6749:;6750:;6751:;6752:;6753:;6754:;\
    6755:;6756:;6757:;6240:1;6501:1;6758:;6759:;6760:;6761:;6762:;6763:;6764:;6765:;6766:;6767\
    :;6768:;6769:;6770:;6771:;4703:0;4984:0;4129:0;4418:0;5261:0;5534:0;4715:10;4996:10;4141:1\
    0;4430:10;5273:10;5546:10;5790:0;5943:0;6094:0;6516:0;6256:0;6772:;6773:;6774:;6775:;6776:\
    \x3b6777:;6778:;6779:;6780:;6781:;6527:10;6268:10;6782:;6783:;6784:;6785:;6786:;6787:;6788\
    :;6789:;6790:;6791:;6792:;6793:;6794:;6795:;6796:;6797:;6798:;6799:;6800:;6801:;6802:;6803\
    :;6804:;6805:;6806:;6807:;6808:;6809:;6810:;6811:;6812:;6813:;6814:;6815:;6816:;6817:;6818\
    :;6819:;6820:;6821:;6822:;6823:;6824:;6825:;6826:;6827:;6828:;6829:;6830:;6831:;6832:;6833\
    :;6834:;6835:;6836:;6837:;6838:;6839:;6840:;6841:;6842:;6843:;6844:;6845:;6846:;6847:;6848\
    :;6849:;6850:;6851:;6852:;6853:;6854:;6855:;6856:;6857:;6858:;6859:;6860:;6861:;6862:;6863\
    :;6864:;6865:;6866:;6867:;6868:;6869:;6870:;6871:;6872:;6873:;6874:;6875:;6876:;6877:;6878\
    :;6879:;6880:;6881:;6882:;6883:;6884:;6885:;6886:;6887:;6888:;6889:;6890:;6891:;6892:;6893\
    :;6894:;6895:;6896:;6897:;6898:;6899:;6900:;6901:;6902:;6903:;6904:;6905:;6906:;6907:;6908\
    :;6909:;6910:;6911:;6912:;6913:;6914:;6915:;6916:;6917:;6918:;6919:;6920:;6921:;6922:;6923\
    :;6924:;6925:;6926:;6927:;6928:;6929:;6930:;6931:;6932:;6933:;6934:;6935:;6936:;6937:;6938\
    :;6939:;6940:;6941:;6942:;6943:;6944:;6945:;6946:;6947:;6948:;6949:;6950:;6951:;6952:;6953\
    :;6954:;6955:;6956:;6957:;6958:;6959:;6960:;6961:;6962:;6963:;6964:;6965:;6966:;6967:;6968\
    :;6969:;6970:;6971:;6972:;6973:;6974:;6975:;6976:;6977:;6978:;6979:;6980:;6981:;6982:;6983\
    :;6984:;6985:;6986:;6987:;6988:;6989:;6990:;6991:;6992:;6993:;6994:;6995:;6996:;6997:;6998\
    :;6999:;7000:;7001:;7002:"
/-- The recorded number of reversed routes for row 063. -/
def RouteRow063Reversals : ℕ := 27030393790139392

/-- The route validity condition for a column of row 063. -/
abbrev RouteRow063Check (j : Fin 276) : Prop :=
  let route := (RouteRow063[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow063Reversals j.val == 1)
    (63, 63 + j.val) = true

theorem RouteRow063OK : ∀ j : Fin 276, RouteRow063Check j :=
  Scan346350.checkRow (w := 276) RouteRow063 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow063Reversals j == 1)
    (63, 63 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 064. -/
def RouteRow064 : Array (Route 2) := doubleRoutes% "7003:;7004:;7005:;7006:;7007:;7008:;7009:;\
    7010:;7011:;6241:1;6502:1;6759:1;7012:;7013:;7014:;7015:;7016:;7017:;7018:;7019:;7020:;702\
    1:;7022:;7023:;7024:;4704:0;4985:0;4130:0;4419:0;5262:0;5535:0;4716:10;4997:10;4142:10;443\
    1:10;5274:10;5547:10;5791:0;5944:0;6095:0;6517:0;6257:0;6773:0;7025:;7026:;7027:;7028:;702\
    9:;7030:;7031:;7032:;7033:;6528:10;6269:10;6783:10;7034:;7035:;7036:;7037:;7038:;7039:;704\
    0:;7041:;7042:;7043:;7044:;7045:;7046:;7047:;7048:;7049:;7050:;7051:;7052:;7053:;7054:;705\
    5:;7056:;7057:;7058:;7059:;7060:;7061:;7062:;7063:;7064:;7065:;7066:;7067:;7068:;7069:;707\
    0:;7071:;7072:;7073:;7074:;7075:;7076:;7077:;7078:;7079:;7080:;7081:;7082:;7083:;7084:;708\
    5:;7086:;7087:;7088:;7089:;7090:;7091:;7092:;7093:;7094:;7095:;7096:;7097:;7098:;7099:;710\
    0:;7101:;7102:;7103:;7104:;7105:;7106:;7107:;7108:;7109:;7110:;7111:;7112:;7113:;7114:;711\
    5:;7116:;7117:;7118:;7119:;7120:;7121:;7122:;7123:;7124:;7125:;7126:;7127:;7128:;7129:;713\
    0:;7131:;7132:;7133:;7134:;7135:;7136:;7137:;7138:;7139:;7140:;7141:;7142:;7143:;7144:;714\
    5:;7146:;7147:;7148:;7149:;7150:;7151:;7152:;7153:;7154:;7155:;7156:;7157:;7158:;7159:;716\
    0:;7161:;7162:;7163:;7164:;7165:;7166:;7167:;7168:;7169:;7170:;7171:;7172:;7173:;7174:;717\
    5:;7176:;7177:;7178:;7179:;7180:;7181:;7182:;7183:;7184:;7185:;7186:;7187:;7188:;7189:;719\
    0:;7191:;7192:;7193:;7194:;7195:;7196:;7197:;7198:;7199:;7200:;7201:;7202:;7203:;7204:;720\
    5:;7206:;7207:;7208:;7209:;7210:;7211:;7212:;7213:;7214:;7215:;7216:;7217:;7218:;7219:;722\
    0:;7221:;7222:;7223:;7224:;7225:;7226:;7227:;7228:;7229:;7230:;7231:;7232:;7233:;7234:;723\
    5:;7236:;7237:;7238:;7239:;7240:;7241:;7242:;7243:;7244:;7245:;7246:;7247:;7248:;7249:;725\
    0:;7251:;7252:;7253:"
/-- The recorded number of reversed routes for row 064. -/
def RouteRow064Reversals : ℕ := 31533993451064832

/-- The route validity condition for a column of row 064. -/
abbrev RouteRow064Check (j : Fin 275) : Prop :=
  let route := (RouteRow064[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow064Reversals j.val == 1)
    (64, 64 + j.val) = true

theorem RouteRow064OK : ∀ j : Fin 275, RouteRow064Check j :=
  Scan346350.checkRow (w := 275) RouteRow064 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow064Reversals j == 1)
    (64, 64 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 065. -/
def RouteRow065 : Array (Route 2) := doubleRoutes% "7254:;7255:;7256:;7257:;7258:;7259:;7260:;\
    7261:;6235:1;6497:1;6755:1;7009:1;7262:;7263:;7264:;7265:;7266:;7267:;7268:;7269:;7270:;72\
    71:;7272:;7273:;4706:0;4987:0;4132:0;4421:0;5264:0;5537:0;4711:10;4992:10;4137:10;4426:10;\
    5269:10;5542:10;5793:0;5946:0;6097:0;6519:0;6259:0;6775:0;7027:0;7274:;7275:;7276:;7277:;7\
    278:;7279:;7280:;7281:;6524:10;6264:10;6780:10;7032:10;7282:;7283:;7284:;7285:;7286:;7287:\
    \x3b7288:;7289:;7290:;7291:;7292:;7293:;7294:;7295:;7296:;7297:;7298:;7299:;7300:;7301:;73\
    02:;7303:;7304:;7305:;7306:;7307:;7308:;7309:;7310:;7311:;7312:;7313:;7314:;7315:;7316:;73\
    17:;7318:;7319:;7320:;7321:;7322:;7323:;7324:;7325:;7326:;7327:;7328:;7329:;7330:;7331:;73\
    32:;7333:;7334:;7335:;7336:;7337:;7338:;7339:;7340:;7341:;7342:;7343:;7344:;7345:;7346:;73\
    47:;7348:;7349:;7350:;7351:;7352:;7353:;7354:;7355:;7356:;7357:;7358:;7359:;7360:;7361:;73\
    62:;7363:;7364:;7365:;7366:;7367:;7368:;7369:;7370:;7371:;7372:;7373:;7374:;7375:;7376:;73\
    77:;7378:;7379:;7380:;7381:;7382:;7383:;7384:;7385:;7386:;7387:;7388:;7389:;7390:;7391:;73\
    92:;7393:;7394:;7395:;7396:;7397:;7398:;7399:;7400:;7401:;7402:;7403:;7404:;7405:;7406:;74\
    07:;7408:;7409:;7410:;7411:;7412:;7413:;7414:;7415:;7416:;7417:;7418:;7419:;7420:;7421:;74\
    22:;7423:;7424:;7425:;7426:;7427:;7428:;7429:;7430:;7431:;7432:;7433:;7434:;7435:;7436:;74\
    37:;7438:;7439:;7440:;7441:;7442:;7443:;7444:;7445:;7446:;7447:;7448:;7449:;7450:;7451:;74\
    52:;7453:;7454:;7455:;7456:;7457:;7458:;7459:;7460:;7461:;7462:;7463:;7464:;7465:;7466:;74\
    67:;7468:;7469:;7470:;7471:;7472:;7473:;7474:;7475:;7476:;7477:;7478:;7479:;7480:;7481:;74\
    82:;7483:;7484:;7485:;7486:;7487:;7488:;7489:;7490:;7491:;7492:;7493:;7494:;7495:;7496:;74\
    97:;7498:;7499:;7500:"
/-- The recorded number of reversed routes for row 065. -/
def RouteRow065Reversals : ℕ := 33785793281527552

/-- The route validity condition for a column of row 065. -/
abbrev RouteRow065Check (j : Fin 274) : Prop :=
  let route := (RouteRow065[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow065Reversals j.val == 1)
    (65, 65 + j.val) = true

theorem RouteRow065OK : ∀ j : Fin 274, RouteRow065Check j :=
  Scan346350.checkRow (w := 274) RouteRow065 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow065Reversals j == 1)
    (65, 65 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block346
end

section
namespace EN.Certificate.ReplayFlagActions.Block346


open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The flag-action routes for row index 066. -/
def RouteRow066 : Array (Route 2) := doubleRoutes% "7501:;7502:;7503:;7504:;7260:1;7505:;7506:\
    \x3b6236:1;6498:1;6756:1;7010:1;7507:;7508:;7509:;7510:;7511:;7512:;7513:;7514:;7515:;7516\
    :;7517:;7518:;4705:0;4986:0;4131:0;4420:0;5263:0;5536:0;4710:10;4991:10;4136:10;4425:10;52\
    68:10;5541:10;5792:0;5945:0;6096:0;6518:0;6258:0;6774:0;7026:0;7519:;7274:0;7520:;7521:;75\
    22:;7523:;7279:10;7524:;6523:10;6263:10;6779:10;7031:10;7525:;7526:;7527:;7528:;7529:;7530\
    :;7531:;7532:;7533:;7534:;7535:;7536:;7537:;7538:;7539:;7540:;7541:;7542:;7543:;7544:;7545\
    :;7546:;7547:;7548:;7549:;7550:;7551:;7552:;7553:;7554:;7555:;7556:;7557:;7558:;7559:;7560\
    :;7561:;7562:;7563:;7564:;7565:;7566:;7567:;7568:;7569:;7570:;7571:;7572:;7573:;7574:;7575\
    :;7576:;7577:;7578:;7579:;7580:;7581:;7582:;7583:;7584:;7585:;7586:;7587:;7588:;7589:;7590\
    :;7591:;7592:;7593:;7594:;7595:;7596:;7597:;7598:;7599:;7600:;7601:;7602:;7603:;7604:;7605\
    :;7606:;7607:;7608:;7609:;7610:;7611:;7612:;7613:;7614:;7615:;7616:;7617:;7618:;7619:;7620\
    :;7621:;7622:;7623:;7624:;7625:;7626:;7627:;7628:;7629:;7630:;7631:;7632:;7633:;7634:;7635\
    :;7636:;7637:;7638:;7639:;7640:;7641:;7642:;7643:;7644:;7645:;7646:;7647:;7648:;7649:;7650\
    :;7651:;7652:;7653:;7654:;7655:;7656:;7657:;7658:;7659:;7660:;7661:;7662:;7663:;7664:;7665\
    :;7666:;7667:;7668:;7669:;7670:;7671:;7672:;7673:;7674:;7675:;7676:;7677:;7678:;7679:;7680\
    :;7681:;7682:;7683:;7684:;7685:;7686:;7687:;7688:;7689:;7690:;7691:;7692:;7693:;7694:;7695\
    :;7696:;7697:;7698:;7699:;7700:;7701:;7702:;7703:;7704:;7705:;7706:;7707:;7708:;7709:;7710\
    :;7711:;7712:;7713:;7714:;7715:;7716:;7717:;7718:;7719:;7720:;7721:;7722:;7723:;7724:;7725\
    :;7726:;7727:;7728:;7729:;7730:;7731:;7732:;7733:;7734:;7735:;7736:;7737:;7738:;7739:;7740\
    :;7741:;7742:;7743:"
/-- The recorded number of reversed routes for row 066. -/
def RouteRow066Reversals : ℕ := 17183167710496656

/-- The route validity condition for a column of row 066. -/
abbrev RouteRow066Check (j : Fin 273) : Prop :=
  let route := (RouteRow066[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow066Reversals j.val == 1)
    (66, 66 + j.val) = true

theorem RouteRow066OK : ∀ j : Fin 273, RouteRow066Check j :=
  Scan346350.checkRow (w := 273) RouteRow066 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow066Reversals j == 1)
    (66, 66 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 067. -/
def RouteRow067 : Array (Route 2) := doubleRoutes% "7744:;7745:;7746:;7261:1;7506:1;7747:;6237\
    :1;6499:1;6757:1;7011:1;7748:;7749:;7750:;7751:;7752:;7753:;7754:;7755:;7756:;7757:;7758:;\
    7759:;4707:0;4988:0;4133:0;4422:0;5265:0;5538:0;4712:10;4993:10;4138:10;4427:10;5270:10;55\
    43:10;5794:0;5947:0;6098:0;6520:0;6260:0;6776:0;7028:0;7520:0;7276:0;7760:;7761:;7762:;752\
    4:10;7281:10;7763:;6525:10;6265:10;6781:10;7033:10;7764:;7765:;7766:;7767:;7768:;7769:;777\
    0:;7771:;7772:;7773:;7774:;7775:;7776:;7777:;7778:;7779:;7780:;7781:;7782:;7783:;7784:;778\
    5:;7786:;7787:;7788:;7789:;7790:;7791:;7792:;7793:;7794:;7795:;7796:;7797:;7798:;7799:;780\
    0:;7801:;7802:;7803:;7804:;7805:;7806:;7807:;7808:;7809:;7810:;7811:;7812:;7813:;7814:;781\
    5:;7816:;7817:;7818:;7819:;7820:;7821:;7822:;7823:;7824:;7825:;7826:;7827:;7828:;7829:;783\
    0:;7831:;7832:;7833:;7834:;7835:;7836:;7837:;7838:;7839:;7840:;7841:;7842:;7843:;7844:;784\
    5:;7846:;7847:;7848:;7849:;7850:;7851:;7852:;7853:;7854:;7855:;7856:;7857:;7858:;7859:;786\
    0:;7861:;7862:;7863:;7864:;7865:;7866:;7867:;7868:;7869:;7870:;7871:;7872:;7873:;7874:;787\
    5:;7876:;7877:;7878:;7879:;7880:;7881:;7882:;7883:;7884:;7885:;7886:;7887:;7888:;7889:;789\
    0:;7891:;7892:;7893:;7894:;7895:;7896:;7897:;7898:;7899:;7900:;7901:;7902:;7903:;7904:;790\
    5:;7906:;7907:;7908:;7909:;7910:;7911:;7912:;7913:;7914:;7915:;7916:;7917:;7918:;7919:;792\
    0:;7921:;7922:;7923:;7924:;7925:;7926:;7927:;7928:;7929:;7930:;7931:;7932:;7933:;7934:;793\
    5:;7936:;7937:;7938:;7939:;7940:;7941:;7942:;7943:;7944:;7945:;7946:;7947:;7948:;7949:;795\
    0:;7951:;7952:;7953:;7954:;7955:;7956:;7957:;7958:;7959:;7960:;7961:;7962:;7963:;7964:;796\
    5:;7966:;7967:;7968:;7969:;7970:;7971:;7972:;7973:;7974:;7975:;7976:;7977:;7978:;7979:;798\
    0:;7981:;7982:"
/-- The recorded number of reversed routes for row 067. -/
def RouteRow067Reversals : ℕ := 8664151622681560

/-- The route validity condition for a column of row 067. -/
abbrev RouteRow067Check (j : Fin 272) : Prop :=
  let route := (RouteRow067[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow067Reversals j.val == 1)
    (67, 67 + j.val) = true

theorem RouteRow067OK : ∀ j : Fin 272, RouteRow067Check j :=
  Scan346350.checkRow (w := 272) RouteRow067 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow067Reversals j == 1)
    (67, 67 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 068. -/
def RouteRow068 : Array (Route 2) := doubleRoutes% "7983:;7984:;7262:1;7507:1;7748:1;6242:1;65\
    03:1;6760:1;7013:1;7985:;7986:;7987:;7988:;7989:;7990:;7991:;7992:;7993:;7994:;7995:;7996:\
    \x3b4708:0;4989:0;4134:0;4423:0;5266:0;5539:0;4717:10;4998:10;4143:10;4432:10;5275:10;5548\
    :10;5795:0;5948:0;6099:0;6521:0;6261:0;6777:0;7029:0;7521:0;7277:0;7761:0;7997:;7998:;7525\
    :10;7282:10;7764:10;6529:10;6270:10;6784:10;7035:10;7999:;8000:;8001:;8002:;8003:;8004:;80\
    05:;8006:;8007:;8008:;8009:;8010:;8011:;8012:;8013:;8014:;8015:;8016:;8017:;8018:;8019:;80\
    20:;8021:;8022:;8023:;8024:;8025:;8026:;8027:;8028:;8029:;8030:;8031:;8032:;8033:;8034:;80\
    35:;8036:;8037:;8038:;8039:;8040:;8041:;8042:;8043:;8044:;8045:;8046:;8047:;8048:;8049:;80\
    50:;8051:;8052:;8053:;8054:;8055:;8056:;8057:;8058:;8059:;8060:;8061:;8062:;8063:;8064:;80\
    65:;8066:;8067:;8068:;8069:;8070:;8071:;8072:;8073:;8074:;8075:;8076:;8077:;8078:;8079:;80\
    80:;8081:;8082:;8083:;8084:;8085:;8086:;8087:;8088:;8089:;8090:;8091:;8092:;8093:;8094:;80\
    95:;8096:;8097:;8098:;8099:;8100:;8101:;8102:;8103:;8104:;8105:;8106:;8107:;8108:;8109:;81\
    10:;8111:;8112:;8113:;8114:;8115:;8116:;8117:;8118:;8119:;8120:;8121:;8122:;8123:;8124:;81\
    25:;8126:;8127:;8128:;8129:;8130:;8131:;8132:;8133:;8134:;8135:;8136:;8137:;8138:;8139:;81\
    40:;8141:;8142:;8143:;8144:;8145:;8146:;8147:;8148:;8149:;8150:;8151:;8152:;8153:;8154:;81\
    55:;8156:;8157:;8158:;8159:;8160:;8161:;8162:;8163:;8164:;8165:;8166:;8167:;8168:;8169:;81\
    70:;8171:;8172:;8173:;8174:;8175:;8176:;8177:;8178:;8179:;8180:;8181:;8182:;8183:;8184:;81\
    85:;8186:;8187:;8188:;8189:;8190:;8191:;8192:;8193:;8194:;8195:;8196:;8197:;8198:;8199:;82\
    00:;8201:;8202:;8203:;8204:;8205:;8206:;8207:;8208:;8209:;8210:;8211:;8212:;8213:;8214:;82\
    15:;8216:;8217:"
/-- The recorded number of reversed routes for row 068. -/
def RouteRow068Reversals : ℕ := 4477211346207228

/-- The route validity condition for a column of row 068. -/
abbrev RouteRow068Check (j : Fin 271) : Prop :=
  let route := (RouteRow068[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow068Reversals j.val == 1)
    (68, 68 + j.val) = true

theorem RouteRow068OK : ∀ j : Fin 271, RouteRow068Check j :=
  Scan346350.checkRow (w := 271) RouteRow068 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow068Reversals j == 1)
    (68, 68 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 069. -/
def RouteRow069 : Array (Route 2) := doubleRoutes% "8218:;7263:1;7508:1;7749:1;6243:1;6504:1;6\
    761:1;7014:1;7986:1;8219:;8220:;8221:;8222:;8223:;8224:;8225:;8226:;8227:;8228:;8229:;4709\
    :0;4990:0;4135:0;4424:0;5267:0;5540:0;4718:10;4999:10;4144:10;4433:10;5276:10;5549:10;5796\
    :0;5949:0;6100:0;6522:0;6262:0;6778:0;7030:0;7522:0;7278:0;7762:0;7998:0;8230:;7526:10;728\
    3:10;7765:10;6530:10;6271:10;6785:10;7036:10;8000:10;8231:;8232:;8233:;8234:;8235:;8236:;8\
    237:;8238:;8239:;8240:;8241:;8242:;8243:;8244:;8245:;8246:;8247:;8248:;8249:;8250:;8251:;8\
    252:;8253:;8254:;8255:;8256:;8257:;8258:;8259:;8260:;8261:;8262:;8263:;8264:;8265:;8266:;8\
    267:;8268:;8269:;8270:;8271:;8272:;8273:;8274:;8275:;8276:;8277:;8278:;8279:;8280:;8281:;8\
    282:;8283:;8284:;8285:;8286:;8287:;8288:;8289:;8290:;8291:;8292:;8293:;8294:;8295:;8296:;8\
    297:;8298:;8299:;8300:;8301:;8302:;8303:;8304:;8305:;8306:;8307:;8308:;8309:;8310:;8311:;8\
    312:;8313:;8314:;8315:;8316:;8317:;8318:;8319:;8320:;8321:;8322:;8323:;8324:;8325:;8326:;8\
    327:;8328:;8329:;8330:;8331:;8332:;8333:;8334:;8335:;8336:;8337:;8338:;8339:;8340:;8341:;8\
    342:;8343:;8344:;8345:;8346:;8347:;8348:;8349:;8350:;8351:;8352:;8353:;8354:;8355:;8356:;8\
    357:;8358:;8359:;8360:;8361:;8362:;8363:;8364:;8365:;8366:;8367:;8368:;8369:;8370:;8371:;8\
    372:;8373:;8374:;8375:;8376:;8377:;8378:;8379:;8380:;8381:;8382:;8383:;8384:;8385:;8386:;8\
    387:;8388:;8389:;8390:;8391:;8392:;8393:;8394:;8395:;8396:;8397:;8398:;8399:;8400:;8401:;8\
    402:;8403:;8404:;8405:;8406:;8407:;8408:;8409:;8410:;8411:;8412:;8413:;8414:;8415:;8416:;8\
    417:;8418:;8419:;8420:;8421:;8422:;8423:;8424:;8425:;8426:;8427:;8428:;8429:;8430:;8431:;8\
    432:;8433:;8434:;8435:;8436:;8437:;8438:;8439:;8440:;8441:;8442:;8443:;8444:;8445:;8446:;8\
    447:;8448:"
/-- The recorded number of reversed routes for row 069. -/
def RouteRow069Reversals : ℕ := 4494803533300222

/-- The route validity condition for a column of row 069. -/
abbrev RouteRow069Check (j : Fin 270) : Prop :=
  let route := (RouteRow069[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow069Reversals j.val == 1)
    (69, 69 + j.val) = true

theorem RouteRow069OK : ∀ j : Fin 270, RouteRow069Check j :=
  Scan346350.checkRow (w := 270) RouteRow069 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow069Reversals j == 1)
    (69, 69 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block346
end

section
namespace EN.Certificate.ReplayFlagActions.Block346


open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The flag-action routes for row index 079. -/
def RouteRow079 : Array (Route 2) := doubleRoutes% "8449:;8450:;8451:;8452:;8453:;8454:;8455:;8456\
    :;8457:;8458:;4720:0;5001:0;4146:0;4435:0;5278:0;5551:0;4724:10;5005:10;4150:10;4439:10;5282:1\
    0;5555:10;5798:0;5951:0;6102:0;6532:0;6273:0;6787:0;7038:0;7528:0;7285:0;7767:0;8002:0;8233:0;\
    7532:10;7289:10;7771:10;6536:10;6277:10;6791:10;7042:10;8006:10;8237:10;8459:;8460:;8461:;8462\
    :;8463:;8464:;8465:;8466:;8467:;8468:;8469:;8470:;8471:;8472:;8473:;8474:;8475:;8476:;8477:;84\
    78:;8479:;8480:;8481:;8482:;8483:;8484:;8485:;8486:;8487:;8488:;8489:;8490:;8491:;8492:;8493:;\
    8494:;8495:;8496:;8497:;8498:;8499:;8500:;8501:;8502:;8503:;8504:;8505:;8506:;8507:;8508:;8509\
    :;8510:;8511:;8512:;8513:;8514:;8515:;8516:;8517:;8518:;8519:;8520:;8521:;8522:;8523:;8524:;85\
    25:;8526:;8527:;8528:;8529:;8530:;8531:;8532:;8533:;8534:;8535:;8536:;8537:;8538:;8539:;8540:;\
    8541:;8542:;8543:;8544:;8545:;8546:;8547:;8548:;8549:;8550:;8551:;8552:;8553:;8554:;8555:;8556\
    :;8557:;8558:;8559:;8560:;8561:;8562:;8563:;8564:;8565:;8566:;8567:;8568:;8569:;8570:;8571:;85\
    72:;8573:;8574:;8575:;8576:;8577:;8578:;8579:;8580:;8581:;8582:;8583:;8584:;8585:;8586:;8587:;\
    8588:;8589:;8590:;8591:;8592:;8593:;8594:;8595:;8596:;8597:;8598:;8599:;8600:;8601:;8602:;8603\
    :;8604:;8605:;8606:;8607:;8608:;8609:;8610:;8611:;8612:;8613:;8614:;8615:;8616:;8617:;8618:;86\
    19:;8620:;8621:;8622:;8623:;8624:;8625:;8626:;8627:;8628:;8629:;8630:;8631:;8632:;8633:;8634:;\
    8635:;8636:;8637:;8638:;8639:;8640:;8641:;8642:;8643:;8644:;8645:;8646:;8647:;8648:;8649:;8650\
    :;8651:;8652:;8653:;8654:;8655:;8656:;8657:;8658:;8659:;8660:;8661:;8662:;8663:;8664:;8665:;86\
    66:;8667:;8668:;8669:;8670:;8671:;8672:;8673:;8674:;8675:"
/-- The recorded number of reversed routes for row 079. -/
def RouteRow079Reversals : ℕ := 8796093021184

/-- The route validity condition for a column of row 079. -/
abbrev RouteRow079Check (j : Fin 260) : Prop :=
  let route := (RouteRow079[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow079Reversals j.val == 1)
    (79, 79 + j.val) = true

theorem RouteRow079OK : ∀ j : Fin 260, RouteRow079Check j :=
  Scan346350.checkRow (w := 260) RouteRow079 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow079Reversals j == 1)
    (79, 79 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 080. -/
def RouteRow080 : Array (Route 2) := doubleRoutes% "8676:;8677:;8678:;8454:1;8679:;8680:;8681:;868\
    2:;8683:;4719:0;5000:0;4145:0;4434:0;5277:0;5550:0;4723:10;5004:10;4149:10;4438:10;5281:10;555\
    4:10;5797:0;5950:0;6101:0;6531:0;6272:0;6786:0;7037:0;7527:0;7284:0;7766:0;8001:0;8232:0;7531:\
    10;7288:10;7770:10;6535:10;6276:10;6790:10;7041:10;8005:10;8236:10;8684:;8459:0;8685:;8686:;86\
    87:;8463:10;8688:;8689:;8690:;8691:;8692:;8693:;8694:;8695:;8696:;8697:;8698:;8699:;8700:;8701\
    :;8702:;8703:;8704:;8705:;8706:;8707:;8708:;8709:;8710:;8711:;8712:;8713:;8714:;8715:;8716:;87\
    17:;8718:;8719:;8720:;8721:;8722:;8723:;8724:;8725:;8726:;8727:;8728:;8729:;8730:;8731:;8732:;\
    8733:;8734:;8735:;8736:;8737:;8738:;8739:;8740:;8741:;8742:;8743:;8744:;8745:;8746:;8747:;8748\
    :;8749:;8750:;8751:;8752:;8753:;8754:;8755:;8756:;8757:;8758:;8759:;8760:;8761:;8762:;8763:;87\
    64:;8765:;8766:;8767:;8768:;8769:;8770:;8771:;8772:;8773:;8774:;8775:;8776:;8777:;8778:;8779:;\
    8780:;8781:;8782:;8783:;8784:;8785:;8786:;8787:;8788:;8789:;8790:;8791:;8792:;8793:;8794:;8795\
    :;8796:;8797:;8798:;8799:;8800:;8801:;8802:;8803:;8804:;8805:;8806:;8807:;8808:;8809:;8810:;88\
    11:;8812:;8813:;8814:;8815:;8816:;8817:;8818:;8819:;8820:;8821:;8822:;8823:;8824:;8825:;8826:;\
    8827:;8828:;8829:;8830:;8831:;8832:;8833:;8834:;8835:;8836:;8837:;8838:;8839:;8840:;8841:;8842\
    :;8843:;8844:;8845:;8846:;8847:;8848:;8849:;8850:;8851:;8852:;8853:;8854:;8855:;8856:;8857:;88\
    58:;8859:;8860:;8861:;8862:;8863:;8864:;8865:;8866:;8867:;8868:;8869:;8870:;8871:;8872:;8873:;\
    8874:;8875:;8876:;8877:;8878:;8879:;8880:;8881:;8882:;8883:;8884:;8885:;8886:;8887:;8888:;8889\
    :;8890:;8891:;8892:;8893:;8894:;8895:;8896:;8897:;8898:"
/-- The recorded number of reversed routes for row 080. -/
def RouteRow080Reversals : ℕ := 153931627888136

/-- The route validity condition for a column of row 080. -/
abbrev RouteRow080Check (j : Fin 259) : Prop :=
  let route := (RouteRow080[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow080Reversals j.val == 1)
    (80, 80 + j.val) = true

theorem RouteRow080OK : ∀ j : Fin 259, RouteRow080Check j :=
  Scan346350.checkRow (w := 259) RouteRow080 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow080Reversals j == 1)
    (80, 80 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 081. -/
def RouteRow081 : Array (Route 2) := doubleRoutes% "8899:;8900:;8455:1;8680:1;8901:;8902:;8903:;89\
    04:;4721:0;5002:0;4147:0;4436:0;5279:0;5552:0;4725:10;5006:10;4151:10;4440:10;5283:10;5556:10;\
    5799:0;5952:0;6103:0;6533:0;6274:0;6788:0;7039:0;7529:0;7286:0;7768:0;8003:0;8234:0;7533:10;72\
    90:10;7772:10;6537:10;6278:10;6792:10;7043:10;8007:10;8238:10;8685:0;8461:0;8905:;8906:;8688:1\
    0;8465:10;8907:;8908:;8909:;8910:;8911:;8912:;8913:;8914:;8915:;8916:;8917:;8918:;8919:;8920:;\
    8921:;8922:;8923:;8924:;8925:;8926:;8927:;8928:;8929:;8930:;8931:;8932:;8933:;8934:;8935:;8936\
    :;8937:;8938:;8939:;8940:;8941:;8942:;8943:;8944:;8945:;8946:;8947:;8948:;8949:;8950:;8951:;89\
    52:;8953:;8954:;8955:;8956:;8957:;8958:;8959:;8960:;8961:;8962:;8963:;8964:;8965:;8966:;8967:;\
    8968:;8969:;8970:;8971:;8972:;8973:;8974:;8975:;8976:;8977:;8978:;8979:;8980:;8981:;8982:;8983\
    :;8984:;8985:;8986:;8987:;8988:;8989:;8990:;8991:;8992:;8993:;8994:;8995:;8996:;8997:;8998:;89\
    99:;9000:;9001:;9002:;9003:;9004:;9005:;9006:;9007:;9008:;9009:;9010:;9011:;9012:;9013:;9014:;\
    9015:;9016:;9017:;9018:;9019:;9020:;9021:;9022:;9023:;9024:;9025:;9026:;9027:;9028:;9029:;9030\
    :;9031:;9032:;9033:;9034:;9035:;9036:;9037:;9038:;9039:;9040:;9041:;9042:;9043:;9044:;9045:;90\
    46:;9047:;9048:;9049:;9050:;9051:;9052:;9053:;9054:;9055:;9056:;9057:;9058:;9059:;9060:;9061:;\
    9062:;9063:;9064:;9065:;9066:;9067:;9068:;9069:;9070:;9071:;9072:;9073:;9074:;9075:;9076:;9077\
    :;9078:;9079:;9080:;9081:;9082:;9083:;9084:;9085:;9086:;9087:;9088:;9089:;9090:;9091:;9092:;90\
    93:;9094:;9095:;9096:;9097:;9098:;9099:;9100:;9101:;9102:;9103:;9104:;9105:;9106:;9107:;9108:;\
    9109:;9110:;9111:;9112:;9113:;9114:;9115:;9116:;9117:"
/-- The recorded number of reversed routes for row 081. -/
def RouteRow081Reversals : ℕ := 114349209288460

/-- The route validity condition for a column of row 081. -/
abbrev RouteRow081Check (j : Fin 258) : Prop :=
  let route := (RouteRow081[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow081Reversals j.val == 1)
    (81, 81 + j.val) = true

theorem RouteRow081OK : ∀ j : Fin 258, RouteRow081Check j :=
  Scan346350.checkRow (w := 258) RouteRow081 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow081Reversals j == 1)
    (81, 81 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 082. -/
def RouteRow082 : Array (Route 2) := doubleRoutes% "9118:;8456:1;8681:1;8902:1;9119:;9120:;912\
    1:;4722:0;5003:0;4148:0;4437:0;5280:0;5553:0;4726:10;5007:10;4152:10;4441:10;5284:10;5557:\
    10;5800:0;5953:0;6104:0;6534:0;6275:0;6789:0;7040:0;7530:0;7287:0;7769:0;8004:0;8235:0;753\
    4:10;7291:10;7773:10;6538:10;6279:10;6793:10;7044:10;8008:10;8239:10;8686:0;8462:0;8906:0;\
    9122:;8689:10;8466:10;8908:10;9123:;9124:;9125:;9126:;9127:;9128:;9129:;9130:;9131:;9132:;\
    9133:;9134:;9135:;9136:;9137:;9138:;9139:;9140:;9141:;9142:;9143:;9144:;9145:;9146:;9147:;\
    9148:;9149:;9150:;9151:;9152:;9153:;9154:;9155:;9156:;9157:;9158:;9159:;9160:;9161:;9162:;\
    9163:;9164:;9165:;9166:;9167:;9168:;9169:;9170:;9171:;9172:;9173:;9174:;9175:;9176:;9177:;\
    9178:;9179:;9180:;9181:;9182:;9183:;9184:;9185:;9186:;9187:;9188:;9189:;9190:;9191:;9192:;\
    9193:;9194:;9195:;9196:;9197:;9198:;9199:;9200:;9201:;9202:;9203:;9204:;9205:;9206:;9207:;\
    9208:;9209:;9210:;9211:;9212:;9213:;9214:;9215:;9216:;9217:;9218:;9219:;9220:;9221:;9222:;\
    9223:;9224:;9225:;9226:;9227:;9228:;9229:;9230:;9231:;9232:;9233:;9234:;9235:;9236:;9237:;\
    9238:;9239:;9240:;9241:;9242:;9243:;9244:;9245:;9246:;9247:;9248:;9249:;9250:;9251:;9252:;\
    9253:;9254:;9255:;9256:;9257:;9258:;9259:;9260:;9261:;9262:;9263:;9264:;9265:;9266:;9267:;\
    9268:;9269:;9270:;9271:;9272:;9273:;9274:;9275:;9276:;9277:;9278:;9279:;9280:;9281:;9282:;\
    9283:;9284:;9285:;9286:;9287:;9288:;9289:;9290:;9291:;9292:;9293:;9294:;9295:;9296:;9297:;\
    9298:;9299:;9300:;9301:;9302:;9303:;9304:;9305:;9306:;9307:;9308:;9309:;9310:;9311:;9312:;\
    9313:;9314:;9315:;9316:;9317:;9318:;9319:;9320:;9321:;9322:;9323:;9324:;9325:;9326:;9327:;\
    9328:;9329:;9330:;9331:;9332:"
/-- The recorded number of reversed routes for row 082. -/
def RouteRow082Reversals : ℕ := 131941395333006

/-- The route validity condition for a column of row 082. -/
abbrev RouteRow082Check (j : Fin 257) : Prop :=
  let route := (RouteRow082[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow082Reversals j.val == 1)
    (82, 82 + j.val) = true

theorem RouteRow082OK : ∀ j : Fin 257, RouteRow082Check j :=
  Scan346350.checkRow (w := 257) RouteRow082 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow082Reversals j == 1)
    (82, 82 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block346
end

section
namespace EN.Certificate.ReplayFlagActions.Block346


open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The flag-action routes for row index 087. -/
def RouteRow087 : Array (Route 2) := doubleRoutes% "9333:;9334:;4727:0;5008:0;4153:0;4442:0;52\
    85:0;5558:0;4727:10;5008:10;4153:10;4442:10;5285:10;5558:10;5801:0;5954:0;6105:0;6539:0;62\
    80:0;6794:0;7045:0;7535:0;7292:0;7774:0;8009:0;8240:0;7535:10;7292:10;7774:10;6539:10;6280\
    :10;6794:10;7045:10;8009:10;8240:10;8690:0;8467:0;8909:0;9124:0;8690:10;8467:10;8909:10;91\
    24:10;9335:;9336:;9337:;9338:;9339:;9337:1;9338:1;9339:1;9340:;9341:;9342:;9343:;9344:;934\
    5:;9346:;9347:;9348:;9349:;9350:;9351:;9352:;9347:1;9348:1;9349:1;9343:1;9344:1;9345:1;934\
    6:1;9350:1;9351:1;9352:1;9353:;9354:;9355:;9356:;9353:1;9354:1;9355:1;9356:1;9357:;9358:;9\
    359:;9360:;9361:;9362:;9363:;9364:;9365:;9360:1;9361:1;9362:1;9363:1;9364:1;9365:1;9366:;9\
    367:;9368:;9369:;9370:;9371:;9372:;9373:;9374:;9375:;9376:;9377:;9373:1;9374:1;9375:1;9369\
    :1;9370:1;9371:1;9372:1;9376:1;9377:1;9378:;9379:;9380:;9381:;9378:1;9379:1;9380:1;9381:1;\
    9382:;9383:;9384:;9385:;9386:;9384:1;9385:1;9386:1;9387:;9388:;9389:;9390:;9391:;9392:;939\
    3:;9394:;9395:;9396:;9397:;9398:;9399:;9394:1;9395:1;9396:1;9390:1;9391:1;9392:1;9393:1;93\
    97:1;9398:1;9399:1;9400:;9401:;9402:;9403:;9400:1;9401:1;9402:1;9403:1;9404:;9405:;9406:;9\
    407:;9408:;9409:;9407:1;9408:1;9409:1;9410:;9411:;9412:;9413:;9414:;9415:;9416:;9417:;9418\
    :;9419:;9420:;9421:;9422:;9417:1;9418:1;9419:1;9413:1;9414:1;9415:1;9416:1;9420:1;9421:1;9\
    422:1;9423:;9424:;9425:;9426:;9423:1;9424:1;9425:1;9426:1;9427:;9428:;9429:;9430:;9431:;94\
    32:;9430:1;9431:1;9432:1;9433:;9434:;9435:;9436:;9437:;9438:;9439:;9440:;9441:;9442:;9443:\
    \x3b9444:;9445:;9446:;9447:;9441:1;9442:1;9443:1;9437:1;9438:1;9439:1;9440:1;9444:1;9445:1\
    \x3b9446:1;9447:1;9448:;9449:;9450:;9451:;9448:1;9449:1;9450:1;9451:1;9452:;9453:;9454:;94\
    55:"
/-- The recorded number of reversed routes for row 087. -/
def RouteRow087Reversals : ℕ := 8796093022204

/-- The route validity condition for a column of row 087. -/
abbrev RouteRow087Check (j : Fin 252) : Prop :=
  let route := (RouteRow087[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow087Reversals j.val == 1)
    (87, 87 + j.val) = true

theorem RouteRow087OK : ∀ j : Fin 252, RouteRow087Check j :=
  Scan346350.checkRow (w := 252) RouteRow087 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow087Reversals j == 1)
    (87, 87 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 088. -/
def RouteRow088 : Array (Route 2) := doubleRoutes% "9456:;4728:0;5009:0;4154:0;4443:0;5286:0;5\
    559:0;4728:10;5009:10;4154:10;4443:10;5286:10;5559:10;5802:0;5955:0;6106:0;6540:0;6281:0;6\
    795:0;7046:0;7536:0;7293:0;7775:0;8010:0;8241:0;7536:10;7293:10;7775:10;6540:10;6281:10;67\
    95:10;7046:10;8010:10;8241:10;8691:0;8468:0;8910:0;9125:0;8691:10;8468:10;8910:10;9125:10;\
    9336:0;9457:;9458:;9459:;9460:;9458:1;9459:1;9460:1;9461:;9462:;9463:;9464:;9465:;9466:;94\
    67:;9468:;9469:;9470:;9471:;9472:;9473:;9468:1;9469:1;9470:1;9464:1;9465:1;9466:1;9467:1;9\
    471:1;9472:1;9473:1;9474:;9475:;9476:;9477:;9474:1;9475:1;9476:1;9477:1;9478:;9479:;9480:;\
    9481:;9482:;9483:;9484:;9485:;9486:;9481:1;9482:1;9483:1;9484:1;9485:1;9486:1;9487:;9488:;\
    9489:;9490:;9491:;9492:;9493:;9494:;9495:;9496:;9497:;9498:;9494:1;9495:1;9496:1;9490:1;94\
    91:1;9492:1;9493:1;9497:1;9498:1;9499:;9500:;9501:;9502:;9499:1;9500:1;9501:1;9502:1;9503:\
    \x3b9504:;9505:;9506:;9507:;9505:1;9506:1;9507:1;9508:;9509:;9510:;9511:;9512:;9513:;9514:\
    \x3b9515:;9516:;9517:;9518:;9519:;9520:;9515:1;9516:1;9517:1;9511:1;9512:1;9513:1;9514:1;9\
    518:1;9519:1;9520:1;9521:;9522:;9523:;9524:;9521:1;9522:1;9523:1;9524:1;9525:;9526:;9527:;\
    9528:;9529:;9530:;9528:1;9529:1;9530:1;9531:;9532:;9533:;9534:;9535:;9536:;9537:;9538:;953\
    9:;9540:;9541:;9542:;9543:;9538:1;9539:1;9540:1;9534:1;9535:1;9536:1;9537:1;9541:1;9542:1;\
    9543:1;9544:;9545:;9546:;9547:;9544:1;9545:1;9546:1;9547:1;9548:;9549:;9550:;9551:;9552:;9\
    553:;9551:1;9552:1;9553:1;9554:;9555:;9556:;9557:;9558:;9559:;9560:;9561:;9562:;9563:;9564\
    :;9565:;9566:;9567:;9568:;9562:1;9563:1;9564:1;9558:1;9559:1;9560:1;9561:1;9565:1;9566:1;9\
    567:1;9568:1;9569:;9570:;9571:;9572:;9569:1;9570:1;9571:1;9572:1;9573:;9574:;9575:;9576:"
/-- The recorded number of reversed routes for row 088. -/
def RouteRow088Reversals : ℕ := 8796093022206

/-- The route validity condition for a column of row 088. -/
abbrev RouteRow088Check (j : Fin 251) : Prop :=
  let route := (RouteRow088[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow088Reversals j.val == 1)
    (88, 88 + j.val) = true

theorem RouteRow088OK : ∀ j : Fin 251, RouteRow088Check j :=
  Scan346350.checkRow (w := 251) RouteRow088 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow088Reversals j == 1)
    (88, 88 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 132. -/
def RouteRow132 : Array (Route 2) := doubleRoutes% "9577:;9578:;9579:;9580:;9581:;9582:;9583:;9584\
    :;9585:;9586:;9587:;9588:;9589:;9590:;9591:;9592:;9593:;9594:;9595:;9596:;9597:;9598:;9599:;96\
    00:;9601:;9602:;9603:;9604:;9605:;9606:;9607:;9608:;9609:;9610:;9611:;9612:;9613:;9614:;9615:;\
    9616:;9617:;9618:;9619:;9620:;9621:;9622:;9623:;9624:;9625:;9626:;9627:;9628:;9629:;9630:;9631\
    :;9632:;9633:;9634:;9635:;9636:;9637:;9638:;9639:;9640:;9641:;9642:;9643:;9644:;9645:;9646:;96\
    47:;9648:;9649:;9650:;9651:;9652:;9653:;9654:;9655:;9656:;9657:;9658:;9659:;9660:;9661:;9662:;\
    9663:;9664:;9665:;9666:;9667:;9668:;9669:;9670:;9671:;9672:;9673:;9674:;9675:;9676:;9677:;9678\
    :;9679:;9680:;9681:;9682:;9683:;9684:;9685:;9686:;9687:;9688:;9689:;9690:;9691:;9692:;9693:;96\
    94:;9695:;9696:;9697:;9698:;9699:;9700:;9701:;9702:;9703:;9704:;9705:;9706:;9707:;9708:;9709:;\
    9710:;9711:;9712:;9713:;9714:;9715:;9716:;9717:;9718:;9719:;9720:;9721:;9722:;9723:;9724:;9725\
    :;9726:;9727:;9728:;9729:;9730:;9731:;9732:;9733:;9734:;9735:;9736:;9737:;9738:;9739:;9740:;97\
    41:;9742:;9743:;9744:;9745:;9746:;9747:;9748:;9749:;9750:;9751:;9752:;9753:;9754:;9755:;9756:;\
    9757:;9758:;9759:;9760:;9761:;9762:;9763:;9764:;9765:;9766:;9767:;9768:;9769:;9770:;9771:;9772\
    :;9773:;9774:;9775:;9776:;9777:;9778:;9779:;9780:;9781:;9782:;9783:"
/-- The recorded number of reversed routes for row 132. -/
def RouteRow132Reversals : ℕ := 0

/-- The route validity condition for a column of row 132. -/
abbrev RouteRow132Check (j : Fin 207) : Prop :=
  let route := (RouteRow132[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow132Reversals j.val == 1)
    (132, 132 + j.val) = true

theorem RouteRow132OK : ∀ j : Fin 207, RouteRow132Check j :=
  Scan346350.checkRow (w := 207) RouteRow132 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow132Reversals j == 1)
    (132, 132 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 134. -/
def RouteRow134 : Array (Route 2) := doubleRoutes% "9784:;9582:1;9582:10;9785:;9786:;9787:;978\
    7:0;9788:;9788:0;9789:;9790:;9791:;9791:0;9792:;9793:;9794:;9794:0;9795:;9795:0;9796:;9797\
    :;9797:0;9798:;9799:;9800:;9801:;9801:0;9802:;9802:0;9803:;9804:;9805:;9805:0;9806:;9807:;\
    9808:;9809:;9809:0;9810:;9811:;9810:0;9811:0;9812:;9813:;9814:;9815:;9814:0;9815:0;9816:;9\
    817:;9818:;9819:;9820:;9821:;9821:0;9822:;9823:;9824:;9824:0;9825:;9826:;9827:;9828:;9828:\
    0;9829:;9830:;9830:0;9831:;9832:;9833:;9834:;9835:;9835:0;9836:;9837:;9838:;9838:0;9839:;9\
    840:;9841:;9842:;9843:;9844:;9845:;9846:;9847:;9848:;9849:;9850:;9851:;9852:;9853:;9854:;9\
    855:;9856:;9857:;9858:;9859:;9860:;9861:;9862:;9863:;9864:;9865:;9866:;9867:;9868:;9869:;9\
    870:;9871:;9872:;9873:;9874:;9875:;9876:;9877:;9878:;9879:;9880:;9881:;9882:;9844:0;9843:0\
    \x3b9845:0;9847:0;9846:0;9848:0;9849:0;9850:0;9851:0;9853:0;9852:0;9854:0;9855:0;9857:0;98\
    56:0;9858:0;9859:0;9860:0;9861:0;9863:0;9862:0;9864:0;9866:0;9865:0;9867:0;9868:0;9869:0;9\
    870:0;9871:0;9873:0;9872:0;9874:0;9875:0;9877:0;9876:0;9878:0;9879:0;9880:0;9881:0;9882:0;\
    9883:;9883:0;9884:;9885:;9885:0;9886:;9887:;9888:;9888:0;9889:;9890:;9890:0;9891:;9892:;98\
    93:;9893:0;9894:;9895:;9896:;9896:0;9897:;9898:;9898:0;9899:;9900:;9900:0;9901:;9902:;9903\
    :;9904:;9904:0;9905:;9906:;9906:0;9907:;9908:;9909:;9909:0;9910:;9911:;9912:;9913:;9913:0;\
    9914:"
/-- The recorded number of reversed routes for row 134. -/
def RouteRow134Reversals : ℕ := 6

/-- The route validity condition for a column of row 134. -/
abbrev RouteRow134Check (j : Fin 205) : Prop :=
  let route := (RouteRow134[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow134Reversals j.val == 1)
    (134, 134 + j.val) = true

theorem RouteRow134OK : ∀ j : Fin 205, RouteRow134Check j :=
  Scan346350.checkRow (w := 205) RouteRow134 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow134Reversals j == 1)
    (134, 134 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block346
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block346


open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The flag-action routes for row index 138. -/
def RouteRow138 : Array (Route 2) := doubleRoutes% "9915:;9916:;9916:0;9917:;9917:0;9918:;9919\
    :;9920:;9920:0;9921:;9922:;9923:;9923:0;9920:1;9920:10;9921:1;9917:1;9917:10;9918:1;9919:1\
    \x3b9922:1;9923:1;9923:10;9924:;9924:0;9925:;9926:;9924:1;9924:10;9925:1;9926:1;9927:;9928\
    :;9928:0;9929:;9930:;9929:0;9930:0;9931:;9932:;9929:1;9930:1;9929:10;9930:10;9931:1;9932:1\
    \x3b9933:;9934:;9935:;9936:;9936:0;9937:;9938:;9939:;9939:0;9940:;9941:;9942:;9939:1;9939:\
    10;9940:1;9936:1;9936:10;9937:1;9938:1;9941:1;9942:1;9943:;9943:0;9944:;9945:;9943:1;9943:\
    10;9944:1;9945:1;9946:;9947:;9948:;9949:;9950:;9948:1;9949:1;9950:1;9951:;9952:;9953:;9954\
    :;9955:;9956:;9957:;9958:;9959:;9960:;9961:;9962:;9963:;9958:1;9959:1;9960:1;9954:1;9955:1\
    \x3b9956:1;9957:1;9961:1;9962:1;9963:1;9964:;9965:;9966:;9967:;9964:1;9965:1;9966:1;9967:1\
    \x3b9968:;9969:;9970:;9949:0;9948:0;9950:0;9949:10;9948:10;9950:10;9951:0;9952:0;9953:0;99\
    55:0;9954:0;9956:0;9957:0;9959:0;9958:0;9960:0;9961:0;9962:0;9963:0;9959:10;9958:10;9960:1\
    0;9955:10;9954:10;9956:10;9957:10;9961:10;9962:10;9963:10;9965:0;9964:0;9966:0;9967:0;9965\
    :10;9964:10;9966:10;9967:10;9968:0;9969:0;9970:0;9971:;9971:0;9972:;9971:1;9971:10;9972:1;\
    9973:;9974:;9974:0;9975:;9976:;9976:0;9977:;9978:;9979:;9979:0;9980:;9981:;9982:;9982:0;99\
    83:;9979:1;9979:10;9980:1;9976:1;9976:10;9977:1;9978:1;9981:1;9982:1;9982:10;9983:1;9984:;\
    9984:0;9985:;9986:;9984:1;9984:10;9985:1;9986:1;9987:;9988:;9988:0;9989:"
/-- The recorded number of reversed routes for row 138. -/
def RouteRow138Reversals : ℕ := 0

/-- The route validity condition for a column of row 138. -/
abbrev RouteRow138Check (j : Fin 201) : Prop :=
  let route := (RouteRow138[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow138Reversals j.val == 1)
    (138, 138 + j.val) = true

theorem RouteRow138OK : ∀ j : Fin 201, RouteRow138Check j :=
  Scan346350.checkRow (w := 201) RouteRow138 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow138Reversals j == 1)
    (138, 138 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 139. -/
def RouteRow139 : Array (Route 2) := doubleRoutes% "9990:;9991:;9992:;9993:;9994:;9995:;9996:;\
    9997:;9998:;9999:;10000:;10001:;9996:1;9997:1;9998:1;9992:1;9993:1;9994:1;9995:1;9999:1;10\
    000:1;10001:1;10002:;10003:;10004:;10005:;10002:1;10003:1;10004:1;10005:1;10006:;10007:;10\
    008:;10009:;10010:;10011:;10012:;10013:;10014:;10009:1;10010:1;10011:1;10012:1;10013:1;100\
    14:1;10015:;10016:;10017:;10018:;10019:;10020:;10021:;10022:;10023:;10024:;10025:;10026:;1\
    0022:1;10023:1;10024:1;10018:1;10019:1;10020:1;10021:1;10025:1;10026:1;10027:;10028:;10029\
    :;10030:;10027:1;10028:1;10029:1;10030:1;10031:;10032:;10033:;10034:;10035:;10033:1;10034:\
    1;10035:1;10036:;10037:;10038:;10039:;10040:;10041:;10042:;10043:;10044:;10045:;10046:;100\
    47:;10048:;10043:1;10044:1;10045:1;10039:1;10040:1;10041:1;10042:1;10046:1;10047:1;10048:1\
    \x3b10049:;10050:;10051:;10052:;10049:1;10050:1;10051:1;10052:1;10053:;10054:;10055:;10056\
    :;10057:;10058:;10056:1;10057:1;10058:1;10059:;10060:;10061:;10062:;10063:;10064:;10065:;1\
    0066:;10067:;10068:;10069:;10070:;10071:;10066:1;10067:1;10068:1;10062:1;10063:1;10064:1;1\
    0065:1;10069:1;10070:1;10071:1;10072:;10073:;10074:;10075:;10072:1;10073:1;10074:1;10075:1\
    \x3b10076:;10077:;10078:;10079:;10080:;10081:;10079:1;10080:1;10081:1;10082:;10083:;10084:\
    \x3b10085:;10086:;10087:;10088:;10089:;10090:;10091:;10092:;10093:;10094:;10095:;10096:;10\
    090:1;10091:1;10092:1;10086:1;10087:1;10088:1;10089:1;10093:1;10094:1;10095:1;10096:1;1009\
    7:;10098:;10099:;10100:;10097:1;10098:1;10099:1;10100:1;10101:;10102:;10103:;10104:"
/-- The recorded number of reversed routes for row 139. -/
def RouteRow139Reversals : ℕ := 0

/-- The route validity condition for a column of row 139. -/
abbrev RouteRow139Check (j : Fin 200) : Prop :=
  let route := (RouteRow139[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow139Reversals j.val == 1)
    (139, 139 + j.val) = true

theorem RouteRow139OK : ∀ j : Fin 200, RouteRow139Check j :=
  Scan346350.checkRow (w := 200) RouteRow139 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow139Reversals j == 1)
    (139, 139 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 141. -/
def RouteRow141 : Array (Route 2) := doubleRoutes% "10105:;10106:;10107:;10108:;10109:;10110:;\
    10111:;10112:;10113:;10114:;10115:;10116:;10117:;10118:;10119:;10120:;10121:;10122:;10123:\
    \x3b10124:;10125:;10126:;10127:;10128:;10129:;10130:;10131:;10132:;10133:;10134:;10135:;10\
    136:;10137:;10138:;10139:;10140:;10141:;10142:;10143:;10144:;10145:;10146:;10147:;10148:;1\
    0149:;10150:;10151:;10152:;10153:;10154:;10155:;10156:;10157:;10158:;10159:;10160:;10161:;\
    10162:;10163:;10164:;10165:;10166:;10167:;10168:;10169:;10170:;10171:;10172:;10173:;10174:\
    \x3b10175:;10176:;10177:;10178:;10179:;10180:;10181:;10182:;10183:;10184:;10185:;10186:;10\
    187:;10188:;10189:;10190:;10191:;10192:;10193:;10194:;10195:;10196:;10197:;10198:;10199:;1\
    0200:;10201:;10202:;10203:;10204:;10205:;10206:;10207:;10208:;10209:;10210:;10211:;10212:;\
    10213:;10214:;10215:;10216:;10217:;10218:;10219:;10220:;10221:;10222:;10223:;10224:;10225:\
    \x3b10226:;10227:;10228:;10229:;10230:;10231:;10232:;10233:;10234:;10235:;10236:;10237:;10\
    238:;10239:;10240:;10241:;10242:;10243:;10244:;10245:;10246:;10247:;10248:;10249:;10250:;1\
    0251:;10252:;10253:;10254:;10255:;10256:;10257:;10258:;10259:;10260:;10261:;10262:;10263:;\
    10264:;10265:;10266:;10267:;10268:;10269:;10270:;10271:;10272:;10273:;10274:;10275:;10276:\
    \x3b10277:;10278:;10279:;10280:;10281:;10282:;10283:;10284:;10285:;10286:;10287:;10288:;10\
    289:;10290:;10291:;10292:;10293:;10294:;10295:;10296:;10297:;10298:;10299:;10300:;10301:;1\
    0302:"
/-- The recorded number of reversed routes for row 141. -/
def RouteRow141Reversals : ℕ := 0

/-- The route validity condition for a column of row 141. -/
abbrev RouteRow141Check (j : Fin 198) : Prop :=
  let route := (RouteRow141[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow141Reversals j.val == 1)
    (141, 141 + j.val) = true

theorem RouteRow141OK : ∀ j : Fin 198, RouteRow141Check j :=
  Scan346350.checkRow (w := 198) RouteRow141 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow141Reversals j == 1)
    (141, 141 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 143. -/
def RouteRow143 : Array (Route 2) := doubleRoutes% "10303:;10304:;10305:;10305:0;10306:;10307:\
    \x3b10308:;10308:0;10309:;10309:0;10310:;10120:1;10120:10;10311:;10312:;10313:;10314:;1031\
    4:0;10315:;10315:0;10316:;10317:;10318:;10318:0;10319:;10320:;10321:;10322:;10322:0;10323:\
    \x3b10324:;10323:0;10324:0;10325:;10326:;10327:;10328:;10327:0;10328:0;10329:;10330:;10331\
    :;10332:;10333:;10334:;10334:0;10335:;10336:;10337:;10337:0;10338:;10339:;10340:;10341:;10\
    341:0;10342:;10343:;10343:0;10344:;10345:;10346:;10347:;10348:;10348:0;10349:;10350:;10351\
    :;10351:0;10352:;10353:;10354:;10355:;10356:;10357:;10358:;10359:;10360:;10361:;10362:;103\
    63:;10364:;10365:;10366:;10367:;10368:;10369:;10370:;10371:;10372:;10373:;10374:;10375:;10\
    376:;10377:;10378:;10379:;10380:;10381:;10382:;10383:;10384:;10385:;10386:;10387:;10388:;1\
    0389:;10390:;10391:;10392:;10393:;10394:;10395:;10357:0;10356:0;10358:0;10360:0;10359:0;10\
    361:0;10362:0;10363:0;10364:0;10366:0;10365:0;10367:0;10368:0;10370:0;10369:0;10371:0;1037\
    2:0;10373:0;10374:0;10376:0;10375:0;10377:0;10379:0;10378:0;10380:0;10381:0;10382:0;10383:\
    0;10384:0;10386:0;10385:0;10387:0;10388:0;10390:0;10389:0;10391:0;10392:0;10393:0;10394:0;\
    10395:0;10396:;10396:0;10397:;10398:;10398:0;10399:;10400:;10401:;10401:0;10402:;10403:;10\
    403:0;10404:;10405:;10406:;10406:0;10407:;10408:;10409:;10409:0;10410:;10411:;10411:0;1041\
    2:;10413:;10413:0;10414:;10415:;10416:;10417:;10417:0;10418:;10419:;10419:0;10420:;10421:;\
    10422:;10422:0;10423:;10424:;10425:;10426:;10426:0;10427:"
/-- The recorded number of reversed routes for row 143. -/
def RouteRow143Reversals : ℕ := 6144

/-- The route validity condition for a column of row 143. -/
abbrev RouteRow143Check (j : Fin 196) : Prop :=
  let route := (RouteRow143[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow143Reversals j.val == 1)
    (143, 143 + j.val) = true

theorem RouteRow143OK : ∀ j : Fin 196, RouteRow143Check j :=
  Scan346350.checkRow (w := 196) RouteRow143 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow143Reversals j == 1)
    (143, 143 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block346
end

section
namespace EN.Certificate.ReplayFlagActions.Block346


open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The flag-action routes for row index 144. -/
def RouteRow144 : Array (Route 2) := doubleRoutes% "10428:;10429:;10429:0;10430:;10431:;10432:;104\
    32:0;10433:;10433:0;10434:;10121:1;10121:10;10312:1;10435:;10436:;10437:;10437:0;10438:;10438:\
    0;10439:;10440:;10441:;10441:0;10442:;10443:;10444:;10445:;10445:0;10446:;10447:;10446:0;10447\
    :0;10448:;10449:;10450:;10451:;10450:0;10451:0;10452:;10453:;10454:;10455:;10456:;10457:;10457\
    :0;10458:;10459:;10460:;10460:0;10461:;10462:;10463:;10464:;10464:0;10465:;10466:;10466:0;1046\
    7:;10468:;10469:;10470:;10471:;10471:0;10472:;10473:;10474:;10474:0;10475:;10476:;10477:;10478\
    :;10479:;10480:;10481:;10482:;10483:;10484:;10485:;10486:;10487:;10488:;10489:;10490:;10491:;1\
    0492:;10493:;10494:;10495:;10496:;10497:;10498:;10499:;10500:;10501:;10502:;10503:;10504:;1050\
    5:;10506:;10507:;10508:;10509:;10510:;10511:;10512:;10513:;10514:;10515:;10516:;10517:;10518:;\
    10480:0;10479:0;10481:0;10483:0;10482:0;10484:0;10485:0;10486:0;10487:0;10489:0;10488:0;10490:\
    0;10491:0;10493:0;10492:0;10494:0;10495:0;10496:0;10497:0;10499:0;10498:0;10500:0;10502:0;1050\
    1:0;10503:0;10504:0;10505:0;10506:0;10507:0;10509:0;10508:0;10510:0;10511:0;10513:0;10512:0;10\
    514:0;10515:0;10516:0;10517:0;10518:0;10519:;10519:0;10520:;10521:;10521:0;10522:;10523:;10524\
    :;10524:0;10525:;10526:;10526:0;10527:;10528:;10529:;10529:0;10530:;10531:;10532:;10532:0;1053\
    3:;10534:;10534:0;10535:;10536:;10536:0;10537:;10538:;10539:;10540:;10540:0;10541:;10542:;1054\
    2:0;10543:;10544:;10545:;10545:0;10546:;10547:;10548:;10549:;10549:0;10550:"
/-- The recorded number of reversed routes for row 144. -/
def RouteRow144Reversals : ℕ := 7168

/-- The route validity condition for a column of row 144. -/
abbrev RouteRow144Check (j : Fin 195) : Prop :=
  let route := (RouteRow144[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow144Reversals j.val == 1)
    (144, 144 + j.val) = true

theorem RouteRow144OK : ∀ j : Fin 195, RouteRow144Check j :=
  Scan346350.checkRow (w := 195) RouteRow144 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow144Reversals j == 1)
    (144, 144 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 145. -/
def RouteRow145 : Array (Route 2) := doubleRoutes% "10551:;10552:;10553:;10554:;10555:;10556:;\
    10557:;10558:;10559:;10115:1;10116:10;10309:1;10433:1;10560:;10561:;10562:;10563:;10564:;1\
    0565:;10566:;10567:;10568:;10569:;10570:;10571:;10572:;10573:;10574:;10575:;10576:;10577:;\
    10578:;10579:;10580:;10581:;10582:;10583:;10584:;10585:;10586:;10587:;10588:;10589:;10590:\
    \x3b10591:;10592:;10593:;10594:;10595:;10596:;10597:;10598:;10599:;10600:;10601:;10602:;10\
    603:;10604:;10605:;10606:;10607:;10608:;10609:;10610:;10611:;10612:;10613:;10614:;10615:;1\
    0616:;10617:;10618:;10619:;10620:;10621:;10622:;10623:;10624:;10625:;10626:;10627:;10628:;\
    10629:;10630:;10631:;10632:;10633:;10634:;10635:;10636:;10637:;10638:;10639:;10640:;10641:\
    \x3b10642:;10643:;10644:;10645:;10646:;10647:;10648:;10649:;10650:;10651:;10652:;10653:;10\
    654:;10655:;10656:;10657:;10658:;10659:;10660:;10661:;10662:;10663:;10664:;10665:;10666:;1\
    0667:;10668:;10669:;10670:;10671:;10672:;10673:;10674:;10675:;10676:;10677:;10678:;10679:;\
    10680:;10681:;10682:;10683:;10684:;10685:;10686:;10687:;10688:;10689:;10690:;10691:;10692:\
    \x3b10693:;10694:;10695:;10696:;10697:;10698:;10699:;10700:;10701:;10702:;10703:;10704:;10\
    705:;10706:;10707:;10708:;10709:;10710:;10711:;10712:;10713:;10714:;10715:;10716:;10717:;1\
    0718:;10719:;10720:;10721:;10722:;10723:;10724:;10725:;10726:;10727:;10728:;10729:;10730:;\
    10731:;10732:;10733:;10734:;10735:;10736:;10737:;10738:;10739:;10740:"
/-- The recorded number of reversed routes for row 145. -/
def RouteRow145Reversals : ℕ := 7680

/-- The route validity condition for a column of row 145. -/
abbrev RouteRow145Check (j : Fin 194) : Prop :=
  let route := (RouteRow145[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow145Reversals j.val == 1)
    (145, 145 + j.val) = true

theorem RouteRow145OK : ∀ j : Fin 194, RouteRow145Check j :=
  Scan346350.checkRow (w := 194) RouteRow145 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow145Reversals j == 1)
    (145, 145 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 147. -/
def RouteRow147 : Array (Route 2) := doubleRoutes% "10741:;10742:;10743:;10743:0;10559:1;10559\
    :10;10744:;10117:1;10117:10;10310:1;10434:1;10745:;10746:;10746:0;10747:;10747:0;10748:;10\
    749:;10750:;10750:0;10751:;10752:;10753:;10754:;10754:0;10755:;10756:;10755:0;10756:0;1075\
    7:;10758:;10759:;10760:;10759:0;10760:0;10761:;10762:;10763:;10764:;10765:;10766:;10766:0;\
    10767:;10768:;10769:;10769:0;10770:;10771:;10772:;10773:;10773:0;10774:;10775:;10775:0;107\
    76:;10777:;10778:;10779:;10780:;10780:0;10781:;10782:;10783:;10783:0;10784:;10785:;10786:;\
    10787:;10788:;10789:;10790:;10791:;10792:;10793:;10794:;10795:;10796:;10797:;10798:;10799:\
    \x3b10800:;10801:;10802:;10803:;10804:;10805:;10806:;10807:;10808:;10809:;10810:;10811:;10\
    812:;10813:;10814:;10815:;10816:;10817:;10818:;10819:;10820:;10821:;10822:;10823:;10824:;1\
    0825:;10826:;10827:;10789:0;10788:0;10790:0;10792:0;10791:0;10793:0;10794:0;10795:0;10796:\
    0;10798:0;10797:0;10799:0;10800:0;10802:0;10801:0;10803:0;10804:0;10805:0;10806:0;10808:0;\
    10807:0;10809:0;10811:0;10810:0;10812:0;10813:0;10814:0;10815:0;10816:0;10818:0;10817:0;10\
    819:0;10820:0;10822:0;10821:0;10823:0;10824:0;10825:0;10826:0;10827:0;10828:;10828:0;10829\
    :;10830:;10830:0;10831:;10832:;10833:;10833:0;10834:;10835:;10835:0;10836:;10837:;10838:;1\
    0838:0;10839:;10840:;10841:;10841:0;10842:;10843:;10843:0;10844:;10845:;10845:0;10846:;108\
    47:;10848:;10849:;10849:0;10850:;10851:;10851:0;10852:;10853:;10854:;10854:0;10855:;10856:\
    \x3b10857:;10858:;10858:0;10859:"
/-- The recorded number of reversed routes for row 147. -/
def RouteRow147Reversals : ℕ := 1968

/-- The route validity condition for a column of row 147. -/
abbrev RouteRow147Check (j : Fin 192) : Prop :=
  let route := (RouteRow147[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow147Reversals j.val == 1)
    (147, 147 + j.val) = true

theorem RouteRow147OK : ∀ j : Fin 192, RouteRow147Check j :=
  Scan346350.checkRow (w := 192) RouteRow147 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow147Reversals j == 1)
    (147, 147 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 148. -/
def RouteRow148 : Array (Route 2) := doubleRoutes% "10860:;10861:;10861:0;10560:1;10560:10;107\
    45:1;10122:1;10122:10;10313:1;10436:1;10862:;10863:;10863:0;10864:;10864:0;10865:;10866:;1\
    0867:;10867:0;10868:;10869:;10870:;10871:;10871:0;10872:;10873:;10872:0;10873:0;10874:;108\
    75:;10876:;10877:;10876:0;10877:0;10878:;10879:;10880:;10881:;10882:;10883:;10883:0;10884:\
    \x3b10885:;10886:;10886:0;10887:;10888:;10889:;10890:;10890:0;10891:;10892:;10892:0;10893:\
    \x3b10894:;10895:;10896:;10897:;10897:0;10898:;10899:;10900:;10900:0;10901:;10902:;10903:;\
    10904:;10905:;10906:;10907:;10908:;10909:;10910:;10911:;10912:;10913:;10914:;10915:;10916:\
    \x3b10917:;10918:;10919:;10920:;10921:;10922:;10923:;10924:;10925:;10926:;10927:;10928:;10\
    929:;10930:;10931:;10932:;10933:;10934:;10935:;10936:;10937:;10938:;10939:;10940:;10941:;1\
    0942:;10943:;10944:;10906:0;10905:0;10907:0;10909:0;10908:0;10910:0;10911:0;10912:0;10913:\
    0;10915:0;10914:0;10916:0;10917:0;10919:0;10918:0;10920:0;10921:0;10922:0;10923:0;10925:0;\
    10924:0;10926:0;10928:0;10927:0;10929:0;10930:0;10931:0;10932:0;10933:0;10935:0;10934:0;10\
    936:0;10937:0;10939:0;10938:0;10940:0;10941:0;10942:0;10943:0;10944:0;10945:;10945:0;10946\
    :;10947:;10947:0;10948:;10949:;10950:;10950:0;10951:;10952:;10952:0;10953:;10954:;10955:;1\
    0955:0;10956:;10957:;10958:;10958:0;10959:;10960:;10960:0;10961:;10962:;10962:0;10963:;109\
    64:;10965:;10966:;10966:0;10967:;10968:;10968:0;10969:;10970:;10971:;10971:0;10972:;10973:\
    \x3b10974:;10975:;10975:0;10976:"
/-- The recorded number of reversed routes for row 148. -/
def RouteRow148Reversals : ℕ := 1016

/-- The route validity condition for a column of row 148. -/
abbrev RouteRow148Check (j : Fin 191) : Prop :=
  let route := (RouteRow148[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow148Reversals j.val == 1)
    (148, 148 + j.val) = true

theorem RouteRow148OK : ∀ j : Fin 191, RouteRow148Check j :=
  Scan346350.checkRow (w := 191) RouteRow148 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow148Reversals j == 1)
    (148, 148 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block346
end

section
namespace EN.Certificate.ReplayFlagActions.Block346


open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The flag-action routes for row index 149. -/
def RouteRow149 : Array (Route 2) := doubleRoutes% "10977:;10978:;10561:1;10562:10;10746:1;101\
    23:1;10124:10;10314:1;10437:1;10863:1;10979:;10980:;10981:;10982:;10983:;10984:;10985:;109\
    86:;10987:;10988:;10989:;10990:;10991:;10992:;10993:;10994:;10995:;10996:;10997:;10998:;10\
    999:;11000:;11001:;11002:;11003:;11004:;11005:;11006:;11007:;11008:;11009:;11010:;11011:;1\
    1012:;11013:;11014:;11015:;11016:;11017:;11018:;11019:;11020:;11021:;11022:;11023:;11024:;\
    11025:;11026:;11027:;11028:;11029:;11030:;11031:;11032:;11033:;11034:;11035:;11036:;11037:\
    \x3b11038:;11039:;11040:;11041:;11042:;11043:;11044:;11045:;11046:;11047:;11048:;11049:;11\
    050:;11051:;11052:;11053:;11054:;11055:;11056:;11057:;11058:;11059:;11060:;11061:;11062:;1\
    1063:;11064:;11065:;11066:;11067:;11068:;11069:;11070:;11071:;11072:;11073:;11074:;11075:;\
    11076:;11077:;11078:;11079:;11080:;11081:;11082:;11083:;11084:;11085:;11086:;11087:;11088:\
    \x3b11089:;11090:;11091:;11092:;11093:;11094:;11095:;11096:;11097:;11098:;11099:;11100:;11\
    101:;11102:;11103:;11104:;11105:;11106:;11107:;11108:;11109:;11110:;11111:;11112:;11113:;1\
    1114:;11115:;11116:;11117:;11118:;11119:;11120:;11121:;11122:;11123:;11124:;11125:;11126:;\
    11127:;11128:;11129:;11130:;11131:;11132:;11133:;11134:;11135:;11136:;11137:;11138:;11139:\
    \x3b11140:;11141:;11142:;11143:;11144:;11145:;11146:;11147:;11148:;11149:;11150:;11151:;11\
    152:;11153:;11154:;11155:;11156:;11157:;11158:"
/-- The recorded number of reversed routes for row 149. -/
def RouteRow149Reversals : ℕ := 1020

/-- The route validity condition for a column of row 149. -/
abbrev RouteRow149Check (j : Fin 190) : Prop :=
  let route := (RouteRow149[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow149Reversals j.val == 1)
    (149, 149 + j.val) = true

theorem RouteRow149OK : ∀ j : Fin 190, RouteRow149Check j :=
  Scan346350.checkRow (w := 190) RouteRow149 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow149Reversals j == 1)
    (149, 149 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 161. -/
def RouteRow161 : Array (Route 2) := doubleRoutes% "11159:;11160:;11161:;11162:;11163:;11164:;\
    11165:;11166:;11167:;11168:;11169:;11170:;11171:;11172:;11173:;11174:;11175:;11176:;11177:\
    \x3b11178:;11179:;11180:;11181:;11182:;11183:;11184:;11185:;11186:;11187:;11188:;11189:;11\
    190:;11191:;11192:;11193:;11194:;11195:;11196:;11197:;11198:;11199:;11200:;11201:;11202:;1\
    1203:;11204:;11205:;11206:;11207:;11208:;11209:;11210:;11211:;11212:;11213:;11214:;11215:;\
    11216:;11217:;11218:;11219:;11220:;11221:;11222:;11223:;11224:;11225:;11226:;11227:;11228:\
    \x3b11229:;11230:;11231:;11232:;11233:;11234:;11235:;11236:;11237:;11238:;11239:;11240:;11\
    241:;11242:;11243:;11244:;11245:;11246:;11247:;11248:;11249:;11250:;11251:;11252:;11253:;1\
    1254:;11255:;11256:;11257:;11258:;11259:;11260:;11261:;11262:;11263:;11264:;11265:;11266:;\
    11267:;11268:;11269:;11270:;11271:;11272:;11273:;11274:;11275:;11276:;11277:;11278:;11279:\
    \x3b11280:;11281:;11282:;11283:;11284:;11285:;11286:;11287:;11288:;11289:;11290:;11291:;11\
    292:;11293:;11294:;11295:;11296:;11297:;11298:;11299:;11300:;11301:;11302:;11303:;11304:;1\
    1305:;11306:;11307:;11308:;11309:;11310:;11311:;11312:;11313:;11314:;11315:;11316:;11317:;\
    11318:;11319:;11320:;11321:;11322:;11323:;11324:;11325:;11326:;11327:;11328:;11329:;11330:\
    \x3b11331:;11332:;11333:;11334:;11335:;11336:"
/-- The recorded number of reversed routes for row 161. -/
def RouteRow161Reversals : ℕ := 0

/-- The route validity condition for a column of row 161. -/
abbrev RouteRow161Check (j : Fin 178) : Prop :=
  let route := (RouteRow161[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow161Reversals j.val == 1)
    (161, 161 + j.val) = true

theorem RouteRow161OK : ∀ j : Fin 178, RouteRow161Check j :=
  Scan346350.checkRow (w := 178) RouteRow161 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow161Reversals j == 1)
    (161, 161 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 163. -/
def RouteRow163 : Array (Route 2) := doubleRoutes% "11337:;11338:;11165:1;11165:10;11339:;1134\
    0:;11341:;11342:;11342:0;11343:;11344:;11343:0;11344:0;11345:;11346:;11347:;11348:;11347:0\
    \x3b11348:0;11349:;11350:;11351:;11352:;11353:;11354:;11354:0;11355:;11356:;11357:;11357:0\
    \x3b11358:;11359:;11360:;11361:;11361:0;11362:;11363:;11363:0;11364:;11365:;11366:;11367:;\
    11368:;11368:0;11369:;11370:;11371:;11371:0;11372:;11373:;11374:;11375:;11376:;11377:;1137\
    8:;11379:;11380:;11381:;11382:;11383:;11384:;11385:;11386:;11387:;11388:;11389:;11390:;113\
    91:;11392:;11393:;11394:;11395:;11396:;11397:;11398:;11399:;11400:;11401:;11402:;11403:;11\
    404:;11405:;11406:;11407:;11408:;11409:;11410:;11411:;11412:;11413:;11414:;11415:;11377:0;\
    11376:0;11378:0;11380:0;11379:0;11381:0;11382:0;11383:0;11384:0;11386:0;11385:0;11387:0;11\
    388:0;11390:0;11389:0;11391:0;11392:0;11393:0;11394:0;11396:0;11395:0;11397:0;11399:0;1139\
    8:0;11400:0;11401:0;11402:0;11403:0;11404:0;11406:0;11405:0;11407:0;11408:0;11410:0;11409:\
    0;11411:0;11412:0;11413:0;11414:0;11415:0;11416:;11416:0;11417:;11418:;11418:0;11419:;1142\
    0:;11421:;11421:0;11422:;11423:;11423:0;11424:;11425:;11426:;11426:0;11427:;11428:;11429:;\
    11429:0;11430:;11431:;11431:0;11432:;11433:;11433:0;11434:;11435:;11436:;11437:;11437:0;11\
    438:;11439:;11439:0;11440:;11441:;11442:;11442:0;11443:;11444:;11445:;11446:;11446:0;11447\
    :"
/-- The recorded number of reversed routes for row 163. -/
def RouteRow163Reversals : ℕ := 12

/-- The route validity condition for a column of row 163. -/
abbrev RouteRow163Check (j : Fin 176) : Prop :=
  let route := (RouteRow163[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow163Reversals j.val == 1)
    (163, 163 + j.val) = true

theorem RouteRow163OK : ∀ j : Fin 176, RouteRow163Check j :=
  Scan346350.checkRow (w := 176) RouteRow163 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow163Reversals j == 1)
    (163, 163 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 164. -/
def RouteRow164 : Array (Route 2) := doubleRoutes% "11448:;11166:1;11166:10;11340:1;11449:;114\
    50:;11451:;11451:0;11452:;11453:;11452:0;11453:0;11454:;11455:;11456:;11457:;11456:0;11457\
    :0;11458:;11459:;11460:;11461:;11462:;11463:;11463:0;11464:;11465:;11466:;11466:0;11467:;1\
    1468:;11469:;11470:;11470:0;11471:;11472:;11472:0;11473:;11474:;11475:;11476:;11477:;11477\
    :0;11478:;11479:;11480:;11480:0;11481:;11482:;11483:;11484:;11485:;11486:;11487:;11488:;11\
    489:;11490:;11491:;11492:;11493:;11494:;11495:;11496:;11497:;11498:;11499:;11500:;11501:;1\
    1502:;11503:;11504:;11505:;11506:;11507:;11508:;11509:;11510:;11511:;11512:;11513:;11514:;\
    11515:;11516:;11517:;11518:;11519:;11520:;11521:;11522:;11523:;11524:;11486:0;11485:0;1148\
    7:0;11489:0;11488:0;11490:0;11491:0;11492:0;11493:0;11495:0;11494:0;11496:0;11497:0;11499:\
    0;11498:0;11500:0;11501:0;11502:0;11503:0;11505:0;11504:0;11506:0;11508:0;11507:0;11509:0;\
    11510:0;11511:0;11512:0;11513:0;11515:0;11514:0;11516:0;11517:0;11519:0;11518:0;11520:0;11\
    521:0;11522:0;11523:0;11524:0;11525:;11525:0;11526:;11527:;11527:0;11528:;11529:;11530:;11\
    530:0;11531:;11532:;11532:0;11533:;11534:;11535:;11535:0;11536:;11537:;11538:;11538:0;1153\
    9:;11540:;11540:0;11541:;11542:;11542:0;11543:;11544:;11545:;11546:;11546:0;11547:;11548:;\
    11548:0;11549:;11550:;11551:;11551:0;11552:;11553:;11554:;11555:;11555:0;11556:"
/-- The recorded number of reversed routes for row 164. -/
def RouteRow164Reversals : ℕ := 14

/-- The route validity condition for a column of row 164. -/
abbrev RouteRow164Check (j : Fin 175) : Prop :=
  let route := (RouteRow164[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow164Reversals j.val == 1)
    (164, 164 + j.val) = true

theorem RouteRow164OK : ∀ j : Fin 175, RouteRow164Check j :=
  Scan346350.checkRow (w := 175) RouteRow164 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow164Reversals j == 1)
    (164, 164 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block346
end

section
namespace EN.Certificate.ReplayFlagActions.Block346


open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The flag-action routes for row index 169. -/
def RouteRow169 : Array (Route 2) := doubleRoutes% "11557:;11558:;11558:0;11559:;11560:;11559:\
    0;11560:0;11561:;11562:;11559:1;11560:1;11559:10;11560:10;11561:1;11562:1;11563:;11564:;11\
    565:;11566:;11566:0;11567:;11568:;11569:;11569:0;11570:;11571:;11572:;11569:1;11569:10;115\
    70:1;11566:1;11566:10;11567:1;11568:1;11571:1;11572:1;11573:;11573:0;11574:;11575:;11573:1\
    \x3b11573:10;11574:1;11575:1;11576:;11577:;11578:;11579:;11580:;11578:1;11579:1;11580:1;11\
    581:;11582:;11583:;11584:;11585:;11586:;11587:;11588:;11589:;11590:;11591:;11592:;11593:;1\
    1588:1;11589:1;11590:1;11584:1;11585:1;11586:1;11587:1;11591:1;11592:1;11593:1;11594:;1159\
    5:;11596:;11597:;11594:1;11595:1;11596:1;11597:1;11598:;11599:;11600:;11579:0;11578:0;1158\
    0:0;11579:10;11578:10;11580:10;11581:0;11582:0;11583:0;11585:0;11584:0;11586:0;11587:0;115\
    89:0;11588:0;11590:0;11591:0;11592:0;11593:0;11589:10;11588:10;11590:10;11585:10;11584:10;\
    11586:10;11587:10;11591:10;11592:10;11593:10;11595:0;11594:0;11596:0;11597:0;11595:10;1159\
    4:10;11596:10;11597:10;11598:0;11599:0;11600:0;11601:;11601:0;11602:;11601:1;11601:10;1160\
    2:1;11603:;11604:;11604:0;11605:;11606:;11606:0;11607:;11608:;11609:;11609:0;11610:;11611:\
    \x3b11612:;11612:0;11613:;11609:1;11609:10;11610:1;11606:1;11606:10;11607:1;11608:1;11611:\
    1;11612:1;11612:10;11613:1;11614:;11614:0;11615:;11616:;11614:1;11614:10;11615:1;11616:1;1\
    1617:;11618:;11618:0;11619:"
/-- The recorded number of reversed routes for row 169. -/
def RouteRow169Reversals : ℕ := 0

/-- The route validity condition for a column of row 169. -/
abbrev RouteRow169Check (j : Fin 170) : Prop :=
  let route := (RouteRow169[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow169Reversals j.val == 1)
    (169, 169 + j.val) = true

theorem RouteRow169OK : ∀ j : Fin 170, RouteRow169Check j :=
  Scan346350.checkRow (w := 170) RouteRow169 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow169Reversals j == 1)
    (169, 169 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 170. -/
def RouteRow170 : Array (Route 2) := doubleRoutes% "11620:;11621:;11622:;11623:;11624:;11625:;\
    11626:;11627:;11622:1;11623:1;11624:1;11625:1;11626:1;11627:1;11628:;11629:;11630:;11631:;\
    11632:;11633:;11634:;11635:;11636:;11637:;11638:;11639:;11635:1;11636:1;11637:1;11631:1;11\
    632:1;11633:1;11634:1;11638:1;11639:1;11640:;11641:;11642:;11643:;11640:1;11641:1;11642:1;\
    11643:1;11644:;11645:;11646:;11647:;11648:;11646:1;11647:1;11648:1;11649:;11650:;11651:;11\
    652:;11653:;11654:;11655:;11656:;11657:;11658:;11659:;11660:;11661:;11656:1;11657:1;11658:\
    1;11652:1;11653:1;11654:1;11655:1;11659:1;11660:1;11661:1;11662:;11663:;11664:;11665:;1166\
    2:1;11663:1;11664:1;11665:1;11666:;11667:;11668:;11669:;11670:;11671:;11669:1;11670:1;1167\
    1:1;11672:;11673:;11674:;11675:;11676:;11677:;11678:;11679:;11680:;11681:;11682:;11683:;11\
    684:;11679:1;11680:1;11681:1;11675:1;11676:1;11677:1;11678:1;11682:1;11683:1;11684:1;11685\
    :;11686:;11687:;11688:;11685:1;11686:1;11687:1;11688:1;11689:;11690:;11691:;11692:;11693:;\
    11694:;11692:1;11693:1;11694:1;11695:;11696:;11697:;11698:;11699:;11700:;11701:;11702:;117\
    03:;11704:;11705:;11706:;11707:;11708:;11709:;11703:1;11704:1;11705:1;11699:1;11700:1;1170\
    1:1;11702:1;11706:1;11707:1;11708:1;11709:1;11710:;11711:;11712:;11713:;11710:1;11711:1;11\
    712:1;11713:1;11714:;11715:;11716:;11717:"
/-- The recorded number of reversed routes for row 170. -/
def RouteRow170Reversals : ℕ := 0

/-- The route validity condition for a column of row 170. -/
abbrev RouteRow170Check (j : Fin 169) : Prop :=
  let route := (RouteRow170[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow170Reversals j.val == 1)
    (170, 170 + j.val) = true

theorem RouteRow170OK : ∀ j : Fin 169, RouteRow170Check j :=
  Scan346350.checkRow (w := 169) RouteRow170 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow170Reversals j == 1)
    (170, 170 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 172. -/
def RouteRow172 : Array (Route 2) := doubleRoutes% "11718:;11719:;11720:;11721:;11722:;11723:;\
    11724:;11725:;11726:;11727:;11728:;11729:;11730:;11731:;11732:;11733:;11734:;11735:;11736:\
    \x3b11737:;11738:;11739:;11740:;11741:;11742:;11743:;11744:;11745:;11746:;11747:;11748:;11\
    749:;11750:;11751:;11752:;11753:;11754:;11755:;11756:;11757:;11758:;11759:;11760:;11761:;1\
    1762:;11763:;11764:;11765:;11766:;11767:;11768:;11769:;11770:;11771:;11772:;11773:;11774:;\
    11775:;11776:;11777:;11778:;11779:;11780:;11781:;11782:;11783:;11784:;11785:;11786:;11787:\
    \x3b11788:;11789:;11790:;11791:;11792:;11793:;11794:;11795:;11796:;11797:;11798:;11799:;11\
    800:;11801:;11802:;11803:;11804:;11805:;11806:;11807:;11808:;11809:;11810:;11811:;11812:;1\
    1813:;11814:;11815:;11816:;11817:;11818:;11819:;11820:;11821:;11822:;11823:;11824:;11825:;\
    11826:;11827:;11828:;11829:;11830:;11831:;11832:;11833:;11834:;11835:;11836:;11837:;11838:\
    \x3b11839:;11840:;11841:;11842:;11843:;11844:;11845:;11846:;11847:;11848:;11849:;11850:;11\
    851:;11852:;11853:;11854:;11855:;11856:;11857:;11858:;11859:;11860:;11861:;11862:;11863:;1\
    1864:;11865:;11866:;11867:;11868:;11869:;11870:;11871:;11872:;11873:;11874:;11875:;11876:;\
    11877:;11878:;11879:;11880:;11881:;11882:;11883:;11884:"
/-- The recorded number of reversed routes for row 172. -/
def RouteRow172Reversals : ℕ := 0

/-- The route validity condition for a column of row 172. -/
abbrev RouteRow172Check (j : Fin 167) : Prop :=
  let route := (RouteRow172[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow172Reversals j.val == 1)
    (172, 172 + j.val) = true

theorem RouteRow172OK : ∀ j : Fin 167, RouteRow172Check j :=
  Scan346350.checkRow (w := 167) RouteRow172 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow172Reversals j == 1)
    (172, 172 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 173. -/
def RouteRow173 : Array (Route 2) := doubleRoutes% "11885:;11721:0;11886:;11887:;11888:;11725:\
    1;11889:;11727:10;11890:;11891:;11892:;11893:;11894:;11895:;11896:;11897:;11898:;11899:;11\
    900:;11901:;11902:;11903:;11904:;11905:;11906:;11907:;11908:;11909:;11910:;11911:;11912:;1\
    1913:;11914:;11915:;11916:;11917:;11918:;11919:;11920:;11921:;11922:;11923:;11924:;11925:;\
    11926:;11927:;11928:;11929:;11930:;11931:;11932:;11933:;11934:;11935:;11936:;11937:;11938:\
    \x3b11939:;11940:;11941:;11942:;11943:;11944:;11945:;11946:;11947:;11948:;11949:;11950:;11\
    951:;11952:;11953:;11954:;11955:;11956:;11957:;11958:;11959:;11960:;11961:;11962:;11963:;1\
    1964:;11965:;11966:;11967:;11968:;11969:;11970:;11971:;11972:;11973:;11974:;11975:;11976:;\
    11977:;11978:;11979:;11980:;11981:;11982:;11983:;11984:;11985:;11986:;11987:;11988:;11989:\
    \x3b11990:;11991:;11992:;11993:;11994:;11995:;11996:;11997:;11998:;11999:;12000:;12001:;12\
    002:;12003:;12004:;12005:;12006:;12007:;12008:;12009:;12010:;12011:;12012:;12013:;12014:;1\
    2015:;12016:;12017:;12018:;12019:;12020:;12021:;12022:;12023:;12024:;12025:;12026:;12027:;\
    12028:;12029:;12030:;12031:;12032:;12033:;12034:;12035:;12036:;12037:;12038:;12039:;12040:\
    \x3b12041:;12042:;12043:;12044:;12045:;12046:;12047:"
/-- The recorded number of reversed routes for row 173. -/
def RouteRow173Reversals : ℕ := 162

/-- The route validity condition for a column of row 173. -/
abbrev RouteRow173Check (j : Fin 166) : Prop :=
  let route := (RouteRow173[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow173Reversals j.val == 1)
    (173, 173 + j.val) = true

theorem RouteRow173OK : ∀ j : Fin 166, RouteRow173Check j :=
  Scan346350.checkRow (w := 166) RouteRow173 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow173Reversals j == 1)
    (173, 173 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block346
end

section
namespace EN.Certificate.ReplayFlagActions.Block346


open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The flag-action routes for row index 176. -/
def RouteRow176 : Array (Route 2) := doubleRoutes% "12048:;12049:;11728:1;11891:1;11728:10;118\
    91:10;12050:;12051:;12052:;12053:;12054:;12055:;12055:0;12056:;12057:;12058:;12058:0;12059\
    :;12060:;12061:;12062:;12062:0;12063:;12064:;12064:0;12065:;12066:;12067:;12068:;12069:;12\
    069:0;12070:;12071:;12072:;12072:0;12073:;12074:;12075:;12076:;12077:;12078:;12079:;12080:\
    \x3b12081:;12082:;12083:;12084:;12085:;12086:;12087:;12088:;12089:;12090:;12091:;12092:;12\
    093:;12094:;12095:;12096:;12097:;12098:;12099:;12100:;12101:;12102:;12103:;12104:;12105:;1\
    2106:;12107:;12108:;12109:;12110:;12111:;12112:;12113:;12114:;12115:;12116:;12078:0;12077:\
    0;12079:0;12081:0;12080:0;12082:0;12083:0;12084:0;12085:0;12087:0;12086:0;12088:0;12089:0;\
    12091:0;12090:0;12092:0;12093:0;12094:0;12095:0;12097:0;12096:0;12098:0;12100:0;12099:0;12\
    101:0;12102:0;12103:0;12104:0;12105:0;12107:0;12106:0;12108:0;12109:0;12111:0;12110:0;1211\
    2:0;12113:0;12114:0;12115:0;12116:0;12117:;12117:0;12118:;12119:;12119:0;12120:;12121:;121\
    22:;12122:0;12123:;12124:;12124:0;12125:;12126:;12127:;12127:0;12128:;12129:;12130:;12130:\
    0;12131:;12132:;12132:0;12133:;12134:;12134:0;12135:;12136:;12137:;12138:;12138:0;12139:;1\
    2140:;12140:0;12141:;12142:;12143:;12143:0;12144:;12145:;12146:;12147:;12147:0;12148:"
/-- The recorded number of reversed routes for row 176. -/
def RouteRow176Reversals : ℕ := 60

/-- The route validity condition for a column of row 176. -/
abbrev RouteRow176Check (j : Fin 163) : Prop :=
  let route := (RouteRow176[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow176Reversals j.val == 1)
    (176, 176 + j.val) = true

theorem RouteRow176OK : ∀ j : Fin 163, RouteRow176Check j :=
  Scan346350.checkRow (w := 163) RouteRow176 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow176Reversals j == 1)
    (176, 176 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 177. -/
def RouteRow177 : Array (Route 2) := doubleRoutes% "12149:;11729:1;11892:1;11729:10;11892:10;1\
    2051:1;12150:;12151:;12152:;12153:;12154:;12154:0;12155:;12156:;12157:;12157:0;12158:;1215\
    9:;12160:;12161:;12161:0;12162:;12163:;12163:0;12164:;12165:;12166:;12167:;12168:;12168:0;\
    12169:;12170:;12171:;12171:0;12172:;12173:;12174:;12175:;12176:;12177:;12178:;12179:;12180\
    :;12181:;12182:;12183:;12184:;12185:;12186:;12187:;12188:;12189:;12190:;12191:;12192:;1219\
    3:;12194:;12195:;12196:;12197:;12198:;12199:;12200:;12201:;12202:;12203:;12204:;12205:;122\
    06:;12207:;12208:;12209:;12210:;12211:;12212:;12213:;12214:;12215:;12177:0;12176:0;12178:0\
    \x3b12180:0;12179:0;12181:0;12182:0;12183:0;12184:0;12186:0;12185:0;12187:0;12188:0;12190:\
    0;12189:0;12191:0;12192:0;12193:0;12194:0;12196:0;12195:0;12197:0;12199:0;12198:0;12200:0;\
    12201:0;12202:0;12203:0;12204:0;12206:0;12205:0;12207:0;12208:0;12210:0;12209:0;12211:0;12\
    212:0;12213:0;12214:0;12215:0;12216:;12216:0;12217:;12218:;12218:0;12219:;12220:;12221:;12\
    221:0;12222:;12223:;12223:0;12224:;12225:;12226:;12226:0;12227:;12228:;12229:;12229:0;1223\
    0:;12231:;12231:0;12232:;12233:;12233:0;12234:;12235:;12236:;12237:;12237:0;12238:;12239:;\
    12239:0;12240:;12241:;12242:;12242:0;12243:;12244:;12245:;12246:;12246:0;12247:"
/-- The recorded number of reversed routes for row 177. -/
def RouteRow177Reversals : ℕ := 62

/-- The route validity condition for a column of row 177. -/
abbrev RouteRow177Check (j : Fin 162) : Prop :=
  let route := (RouteRow177[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow177Reversals j.val == 1)
    (177, 177 + j.val) = true

theorem RouteRow177OK : ∀ j : Fin 162, RouteRow177Check j :=
  Scan346350.checkRow (w := 162) RouteRow177 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow177Reversals j == 1)
    (177, 177 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 184. -/
def RouteRow184 : Array (Route 2) := doubleRoutes% "12248:;12249:;12250:;12251:;12251:0;12252:;122\
    53:;12254:;12254:0;12255:;12256:;12257:;12254:1;12254:10;12255:1;12251:1;12251:10;12252:1;1225\
    3:1;12256:1;12257:1;12258:;12258:0;12259:;12260:;12258:1;12258:10;12259:1;12260:1;12261:;12262\
    :;12263:;12264:;12265:;12263:1;12264:1;12265:1;12266:;12267:;12268:;12269:;12270:;12271:;12272\
    :;12273:;12274:;12275:;12276:;12277:;12278:;12273:1;12274:1;12275:1;12269:1;12270:1;12271:1;12\
    272:1;12276:1;12277:1;12278:1;12279:;12280:;12281:;12282:;12279:1;12280:1;12281:1;12282:1;1228\
    3:;12284:;12285:;12264:0;12263:0;12265:0;12264:10;12263:10;12265:10;12266:0;12267:0;12268:0;12\
    270:0;12269:0;12271:0;12272:0;12274:0;12273:0;12275:0;12276:0;12277:0;12278:0;12274:10;12273:1\
    0;12275:10;12270:10;12269:10;12271:10;12272:10;12276:10;12277:10;12278:10;12280:0;12279:0;1228\
    1:0;12282:0;12280:10;12279:10;12281:10;12282:10;12283:0;12284:0;12285:0;12286:;12286:0;12287:;\
    12286:1;12286:10;12287:1;12288:;12289:;12289:0;12290:;12291:;12291:0;12292:;12293:;12294:;1229\
    4:0;12295:;12296:;12297:;12297:0;12298:;12294:1;12294:10;12295:1;12291:1;12291:10;12292:1;1229\
    3:1;12296:1;12297:1;12297:10;12298:1;12299:;12299:0;12300:;12301:;12299:1;12299:10;12300:1;123\
    01:1;12302:;12303:;12303:0;12304:"
/-- The recorded number of reversed routes for row 184. -/
def RouteRow184Reversals : ℕ := 0

/-- The route validity condition for a column of row 184. -/
abbrev RouteRow184Check (j : Fin 155) : Prop :=
  let route := (RouteRow184[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow184Reversals j.val == 1)
    (184, 184 + j.val) = true

theorem RouteRow184OK : ∀ j : Fin 155, RouteRow184Check j :=
  Scan346350.checkRow (w := 155) RouteRow184 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow184Reversals j == 1)
    (184, 184 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 185. -/
def RouteRow185 : Array (Route 2) := doubleRoutes% "12305:;12306:;12307:;12307:0;12308:;12309:\
    \x3b12310:;12310:0;12311:;12312:;12313:;12310:1;12310:10;12311:1;12307:1;12307:10;12308:1;\
    12309:1;12312:1;12313:1;12314:;12314:0;12315:;12316:;12314:1;12314:10;12315:1;12316:1;1231\
    7:;12318:;12319:;12320:;12321:;12319:1;12320:1;12321:1;12322:;12323:;12324:;12325:;12326:;\
    12327:;12328:;12329:;12330:;12331:;12332:;12333:;12334:;12329:1;12330:1;12331:1;12325:1;12\
    326:1;12327:1;12328:1;12332:1;12333:1;12334:1;12335:;12336:;12337:;12338:;12335:1;12336:1;\
    12337:1;12338:1;12339:;12340:;12341:;12320:0;12319:0;12321:0;12320:10;12319:10;12321:10;12\
    322:0;12323:0;12324:0;12326:0;12325:0;12327:0;12328:0;12330:0;12329:0;12331:0;12332:0;1233\
    3:0;12334:0;12330:10;12329:10;12331:10;12326:10;12325:10;12327:10;12328:10;12332:10;12333:\
    10;12334:10;12336:0;12335:0;12337:0;12338:0;12336:10;12335:10;12337:10;12338:10;12339:0;12\
    340:0;12341:0;12342:;12342:0;12343:;12342:1;12342:10;12343:1;12344:;12345:;12345:0;12346:;\
    12347:;12347:0;12348:;12349:;12350:;12350:0;12351:;12352:;12353:;12353:0;12354:;12350:1;12\
    350:10;12351:1;12347:1;12347:10;12348:1;12349:1;12352:1;12353:1;12353:10;12354:1;12355:;12\
    355:0;12356:;12357:;12355:1;12355:10;12356:1;12357:1;12358:;12359:;12359:0;12360:"
/-- The recorded number of reversed routes for row 185. -/
def RouteRow185Reversals : ℕ := 0

/-- The route validity condition for a column of row 185. -/
abbrev RouteRow185Check (j : Fin 154) : Prop :=
  let route := (RouteRow185[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow185Reversals j.val == 1)
    (185, 185 + j.val) = true

theorem RouteRow185OK : ∀ j : Fin 154, RouteRow185Check j :=
  Scan346350.checkRow (w := 154) RouteRow185 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow185Reversals j == 1)
    (185, 185 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block346
end

section
namespace EN.Certificate.ReplayFlagActions.Block346


open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The flag-action routes for row index 186. -/
def RouteRow186 : Array (Route 2) := doubleRoutes% "12361:;12362:;12362:0;12363:;12364:;12365:;123\
    65:0;12366:;12367:;12368:;12365:1;12365:10;12366:1;12362:1;12362:10;12363:1;12364:1;12367:1;12\
    368:1;12369:;12369:0;12370:;12371:;12369:1;12369:10;12370:1;12371:1;12372:;12373:;12374:;12375\
    :;12376:;12374:1;12375:1;12376:1;12377:;12378:;12379:;12380:;12381:;12382:;12383:;12384:;12385\
    :;12386:;12387:;12388:;12389:;12384:1;12385:1;12386:1;12380:1;12381:1;12382:1;12383:1;12387:1;\
    12388:1;12389:1;12390:;12391:;12392:;12393:;12390:1;12391:1;12392:1;12393:1;12394:;12395:;1239\
    6:;12375:0;12374:0;12376:0;12375:10;12374:10;12376:10;12377:0;12378:0;12379:0;12381:0;12380:0;\
    12382:0;12383:0;12385:0;12384:0;12386:0;12387:0;12388:0;12389:0;12385:10;12384:10;12386:10;123\
    81:10;12380:10;12382:10;12383:10;12387:10;12388:10;12389:10;12391:0;12390:0;12392:0;12393:0;12\
    391:10;12390:10;12392:10;12393:10;12394:0;12395:0;12396:0;12397:;12397:0;12398:;12397:1;12397:\
    10;12398:1;12399:;12400:;12400:0;12401:;12402:;12402:0;12403:;12404:;12405:;12405:0;12406:;124\
    07:;12408:;12408:0;12409:;12405:1;12405:10;12406:1;12402:1;12402:10;12403:1;12404:1;12407:1;12\
    408:1;12408:10;12409:1;12410:;12410:0;12411:;12412:;12410:1;12410:10;12411:1;12412:1;12413:;12\
    414:;12414:0;12415:"
/-- The recorded number of reversed routes for row 186. -/
def RouteRow186Reversals : ℕ := 0

/-- The route validity condition for a column of row 186. -/
abbrev RouteRow186Check (j : Fin 153) : Prop :=
  let route := (RouteRow186[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow186Reversals j.val == 1)
    (186, 186 + j.val) = true

theorem RouteRow186OK : ∀ j : Fin 153, RouteRow186Check j :=
  Scan346350.checkRow (w := 153) RouteRow186 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow186Reversals j == 1)
    (186, 186 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 187. -/
def RouteRow187 : Array (Route 2) := doubleRoutes% "12416:;12417:;12418:;12419:;12420:;12421:;\
    12422:;12423:;12424:;12425:;12426:;12427:;12428:;12429:;12430:;12431:;12432:;12433:;12434:\
    \x3b12435:;12436:;12437:;12438:;12439:;12440:;12441:;12442:;12443:;12444:;12445:;12446:;12\
    447:;12448:;12449:;12450:;12451:;12452:;12453:;12454:;12455:;12456:;12457:;12458:;12459:;1\
    2460:;12461:;12462:;12463:;12464:;12465:;12466:;12467:;12468:;12469:;12470:;12471:;12472:;\
    12473:;12474:;12475:;12476:;12477:;12478:;12479:;12480:;12481:;12482:;12483:;12484:;12485:\
    \x3b12486:;12487:;12488:;12489:;12490:;12491:;12492:;12493:;12494:;12495:;12496:;12497:;12\
    498:;12499:;12500:;12501:;12502:;12503:;12504:;12505:;12506:;12507:;12508:;12509:;12510:;1\
    2511:;12512:;12513:;12514:;12515:;12516:;12517:;12518:;12519:;12520:;12521:;12522:;12523:;\
    12524:;12525:;12526:;12527:;12528:;12529:;12530:;12531:;12532:;12533:;12534:;12535:;12536:\
    \x3b12537:;12538:;12539:;12540:;12541:;12542:;12543:;12544:;12545:;12546:;12547:;12548:;12\
    549:;12550:;12551:;12552:;12553:;12554:;12555:;12556:;12557:;12558:;12559:;12560:;12561:;1\
    2562:;12563:;12564:;12565:;12566:;12567:"
/-- The recorded number of reversed routes for row 187. -/
def RouteRow187Reversals : ℕ := 0

/-- The route validity condition for a column of row 187. -/
abbrev RouteRow187Check (j : Fin 152) : Prop :=
  let route := (RouteRow187[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow187Reversals j.val == 1)
    (187, 187 + j.val) = true

theorem RouteRow187OK : ∀ j : Fin 152, RouteRow187Check j :=
  Scan346350.checkRow (w := 152) RouteRow187 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow187Reversals j == 1)
    (187, 187 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 189. -/
def RouteRow189 : Array (Route 2) := doubleRoutes% "12568:;12569:;12570:;12570:0;12571:;12572:\
    \x3b12573:;12574:;12574:0;12575:;12430:1;12430:10;12576:;12577:;12578:;12579:;12580:;12580\
    :0;12581:;12582:;12583:;12583:0;12584:;12585:;12586:;12587:;12588:;12589:;12590:;12591:;12\
    592:;12593:;12594:;12595:;12596:;12597:;12598:;12599:;12600:;12601:;12602:;12603:;12604:;1\
    2605:;12606:;12607:;12608:;12609:;12610:;12611:;12612:;12613:;12614:;12615:;12616:;12617:;\
    12618:;12619:;12620:;12621:;12622:;12623:;12624:;12625:;12626:;12627:;12589:0;12588:0;1259\
    0:0;12592:0;12591:0;12593:0;12594:0;12595:0;12596:0;12598:0;12597:0;12599:0;12600:0;12602:\
    0;12601:0;12603:0;12604:0;12605:0;12606:0;12608:0;12607:0;12609:0;12611:0;12610:0;12612:0;\
    12613:0;12614:0;12615:0;12616:0;12618:0;12617:0;12619:0;12620:0;12622:0;12621:0;12623:0;12\
    624:0;12625:0;12626:0;12627:0;12628:;12628:0;12629:;12630:;12630:0;12631:;12632:;12633:;12\
    633:0;12634:;12635:;12635:0;12636:;12637:;12638:;12638:0;12639:;12640:;12641:;12641:0;1264\
    2:;12643:;12643:0;12644:;12645:;12645:0;12646:;12647:;12648:;12649:;12649:0;12650:;12651:;\
    12651:0;12652:;12653:;12654:;12654:0;12655:;12656:;12657:;12658:;12658:0;12659:"
/-- The recorded number of reversed routes for row 189. -/
def RouteRow189Reversals : ℕ := 3072

/-- The route validity condition for a column of row 189. -/
abbrev RouteRow189Check (j : Fin 150) : Prop :=
  let route := (RouteRow189[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow189Reversals j.val == 1)
    (189, 189 + j.val) = true

theorem RouteRow189OK : ∀ j : Fin 150, RouteRow189Check j :=
  Scan346350.checkRow (w := 150) RouteRow189 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow189Reversals j == 1)
    (189, 189 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 190. -/
def RouteRow190 : Array (Route 2) := doubleRoutes% "12660:;12661:;12661:0;12662:;12663:;12664:\
    \x3b12665:;12665:0;12666:;12431:1;12431:10;12577:1;12667:;12668:;12669:;12670:;12670:0;126\
    71:;12672:;12673:;12673:0;12674:;12675:;12676:;12677:;12678:;12679:;12680:;12681:;12682:;1\
    2683:;12684:;12685:;12686:;12687:;12688:;12689:;12690:;12691:;12692:;12693:;12694:;12695:;\
    12696:;12697:;12698:;12699:;12700:;12701:;12702:;12703:;12704:;12705:;12706:;12707:;12708:\
    \x3b12709:;12710:;12711:;12712:;12713:;12714:;12715:;12716:;12717:;12679:0;12678:0;12680:0\
    \x3b12682:0;12681:0;12683:0;12684:0;12685:0;12686:0;12688:0;12687:0;12689:0;12690:0;12692:\
    0;12691:0;12693:0;12694:0;12695:0;12696:0;12698:0;12697:0;12699:0;12701:0;12700:0;12702:0;\
    12703:0;12704:0;12705:0;12706:0;12708:0;12707:0;12709:0;12710:0;12712:0;12711:0;12713:0;12\
    714:0;12715:0;12716:0;12717:0;12718:;12718:0;12719:;12720:;12720:0;12721:;12722:;12723:;12\
    723:0;12724:;12725:;12725:0;12726:;12727:;12728:;12728:0;12729:;12730:;12731:;12731:0;1273\
    2:;12733:;12733:0;12734:;12735:;12735:0;12736:;12737:;12738:;12739:;12739:0;12740:;12741:;\
    12741:0;12742:;12743:;12744:;12744:0;12745:;12746:;12747:;12748:;12748:0;12749:"
/-- The recorded number of reversed routes for row 190. -/
def RouteRow190Reversals : ℕ := 3584

/-- The route validity condition for a column of row 190. -/
abbrev RouteRow190Check (j : Fin 149) : Prop :=
  let route := (RouteRow190[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow190Reversals j.val == 1)
    (190, 190 + j.val) = true

theorem RouteRow190OK : ∀ j : Fin 149, RouteRow190Check j :=
  Scan346350.checkRow (w := 149) RouteRow190 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow190Reversals j == 1)
    (190, 190 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block346
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block346


open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The flag-action routes for row index 191. -/
def RouteRow191 : Array (Route 2) := doubleRoutes% "12750:;12751:;12752:;12753:;12754:;12755:;\
    12756:;12757:;12425:1;12426:10;12574:1;12665:1;12758:;12759:;12760:;12761:;12762:;12763:;1\
    2764:;12765:;12766:;12767:;12768:;12769:;12770:;12771:;12772:;12773:;12774:;12775:;12776:;\
    12777:;12778:;12779:;12780:;12781:;12782:;12783:;12784:;12785:;12786:;12787:;12788:;12789:\
    \x3b12790:;12791:;12792:;12793:;12794:;12795:;12796:;12797:;12798:;12799:;12800:;12801:;12\
    802:;12803:;12804:;12805:;12806:;12807:;12808:;12809:;12810:;12811:;12812:;12813:;12814:;1\
    2815:;12816:;12817:;12818:;12819:;12820:;12821:;12822:;12823:;12824:;12825:;12826:;12827:;\
    12828:;12829:;12830:;12831:;12832:;12833:;12834:;12835:;12836:;12837:;12838:;12839:;12840:\
    \x3b12841:;12842:;12843:;12844:;12845:;12846:;12847:;12848:;12849:;12850:;12851:;12852:;12\
    853:;12854:;12855:;12856:;12857:;12858:;12859:;12860:;12861:;12862:;12863:;12864:;12865:;1\
    2866:;12867:;12868:;12869:;12870:;12871:;12872:;12873:;12874:;12875:;12876:;12877:;12878:;\
    12879:;12880:;12881:;12882:;12883:;12884:;12885:;12886:;12887:;12888:;12889:;12890:;12891:\
    \x3b12892:;12893:"
/-- The recorded number of reversed routes for row 191. -/
def RouteRow191Reversals : ℕ := 3840

/-- The route validity condition for a column of row 191. -/
abbrev RouteRow191Check (j : Fin 148) : Prop :=
  let route := (RouteRow191[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow191Reversals j.val == 1)
    (191, 191 + j.val) = true

theorem RouteRow191OK : ∀ j : Fin 148, RouteRow191Check j :=
  Scan346350.checkRow (w := 148) RouteRow191 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow191Reversals j == 1)
    (191, 191 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 193. -/
def RouteRow193 : Array (Route 2) := doubleRoutes% "12894:;12895:;12896:;12757:1;12757:10;1289\
    7:;12427:1;12427:10;12575:1;12666:1;12898:;12899:;12900:;12900:0;12901:;12902:;12903:;1290\
    3:0;12904:;12905:;12906:;12907:;12908:;12909:;12910:;12911:;12912:;12913:;12914:;12915:;12\
    916:;12917:;12918:;12919:;12920:;12921:;12922:;12923:;12924:;12925:;12926:;12927:;12928:;1\
    2929:;12930:;12931:;12932:;12933:;12934:;12935:;12936:;12937:;12938:;12939:;12940:;12941:;\
    12942:;12943:;12944:;12945:;12946:;12947:;12909:0;12908:0;12910:0;12912:0;12911:0;12913:0;\
    12914:0;12915:0;12916:0;12918:0;12917:0;12919:0;12920:0;12922:0;12921:0;12923:0;12924:0;12\
    925:0;12926:0;12928:0;12927:0;12929:0;12931:0;12930:0;12932:0;12933:0;12934:0;12935:0;1293\
    6:0;12938:0;12937:0;12939:0;12940:0;12942:0;12941:0;12943:0;12944:0;12945:0;12946:0;12947:\
    0;12948:;12948:0;12949:;12950:;12950:0;12951:;12952:;12953:;12953:0;12954:;12955:;12955:0;\
    12956:;12957:;12958:;12958:0;12959:;12960:;12961:;12961:0;12962:;12963:;12963:0;12964:;129\
    65:;12965:0;12966:;12967:;12968:;12969:;12969:0;12970:;12971:;12971:0;12972:;12973:;12974:\
    \x3b12974:0;12975:;12976:;12977:;12978:;12978:0;12979:"
/-- The recorded number of reversed routes for row 193. -/
def RouteRow193Reversals : ℕ := 984

/-- The route validity condition for a column of row 193. -/
abbrev RouteRow193Check (j : Fin 146) : Prop :=
  let route := (RouteRow193[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow193Reversals j.val == 1)
    (193, 193 + j.val) = true

theorem RouteRow193OK : ∀ j : Fin 146, RouteRow193Check j :=
  Scan346350.checkRow (w := 146) RouteRow193 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow193Reversals j == 1)
    (193, 193 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 194. -/
def RouteRow194 : Array (Route 2) := doubleRoutes% "12980:;12981:;12758:1;12758:10;12898:1;124\
    32:1;12432:10;12578:1;12668:1;12982:;12983:;12984:;12984:0;12985:;12986:;12987:;12987:0;12\
    988:;12989:;12990:;12991:;12992:;12993:;12994:;12995:;12996:;12997:;12998:;12999:;13000:;1\
    3001:;13002:;13003:;13004:;13005:;13006:;13007:;13008:;13009:;13010:;13011:;13012:;13013:;\
    13014:;13015:;13016:;13017:;13018:;13019:;13020:;13021:;13022:;13023:;13024:;13025:;13026:\
    \x3b13027:;13028:;13029:;13030:;13031:;12993:0;12992:0;12994:0;12996:0;12995:0;12997:0;129\
    98:0;12999:0;13000:0;13002:0;13001:0;13003:0;13004:0;13006:0;13005:0;13007:0;13008:0;13009\
    :0;13010:0;13012:0;13011:0;13013:0;13015:0;13014:0;13016:0;13017:0;13018:0;13019:0;13020:0\
    \x3b13022:0;13021:0;13023:0;13024:0;13026:0;13025:0;13027:0;13028:0;13029:0;13030:0;13031:\
    0;13032:;13032:0;13033:;13034:;13034:0;13035:;13036:;13037:;13037:0;13038:;13039:;13039:0;\
    13040:;13041:;13042:;13042:0;13043:;13044:;13045:;13045:0;13046:;13047:;13047:0;13048:;130\
    49:;13049:0;13050:;13051:;13052:;13053:;13053:0;13054:;13055:;13055:0;13056:;13057:;13058:\
    \x3b13058:0;13059:;13060:;13061:;13062:;13062:0;13063:"
/-- The recorded number of reversed routes for row 194. -/
def RouteRow194Reversals : ℕ := 508

/-- The route validity condition for a column of row 194. -/
abbrev RouteRow194Check (j : Fin 145) : Prop :=
  let route := (RouteRow194[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow194Reversals j.val == 1)
    (194, 194 + j.val) = true

theorem RouteRow194OK : ∀ j : Fin 145, RouteRow194Check j :=
  Scan346350.checkRow (w := 145) RouteRow194 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow194Reversals j == 1)
    (194, 194 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 195. -/
def RouteRow195 : Array (Route 2) := doubleRoutes% "13064:;12759:1;12759:10;12899:1;12433:1;12433:\
    10;12579:1;12669:1;12983:1;13065:;13066:;13066:0;13067:;13068:;13069:;13069:0;13070:;13071:;13\
    072:;13073:;13074:;13075:;13076:;13077:;13078:;13079:;13080:;13081:;13082:;13083:;13084:;13085\
    :;13086:;13087:;13088:;13089:;13090:;13091:;13092:;13093:;13094:;13095:;13096:;13097:;13098:;1\
    3099:;13100:;13101:;13102:;13103:;13104:;13105:;13106:;13107:;13108:;13109:;13110:;13111:;1311\
    2:;13113:;13075:0;13074:0;13076:0;13078:0;13077:0;13079:0;13080:0;13081:0;13082:0;13084:0;1308\
    3:0;13085:0;13086:0;13088:0;13087:0;13089:0;13090:0;13091:0;13092:0;13094:0;13093:0;13095:0;13\
    097:0;13096:0;13098:0;13099:0;13100:0;13101:0;13102:0;13104:0;13103:0;13105:0;13106:0;13108:0;\
    13107:0;13109:0;13110:0;13111:0;13112:0;13113:0;13114:;13114:0;13115:;13116:;13116:0;13117:;13\
    118:;13119:;13119:0;13120:;13121:;13121:0;13122:;13123:;13124:;13124:0;13125:;13126:;13127:;13\
    127:0;13128:;13129:;13129:0;13130:;13131:;13131:0;13132:;13133:;13134:;13135:;13135:0;13136:;1\
    3137:;13137:0;13138:;13139:;13140:;13140:0;13141:;13142:;13143:;13144:;13144:0;13145:"
/-- The recorded number of reversed routes for row 195. -/
def RouteRow195Reversals : ℕ := 510

/-- The route validity condition for a column of row 195. -/
abbrev RouteRow195Check (j : Fin 144) : Prop :=
  let route := (RouteRow195[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow195Reversals j.val == 1)
    (195, 195 + j.val) = true

theorem RouteRow195OK : ∀ j : Fin 144, RouteRow195Check j :=
  Scan346350.checkRow (w := 144) RouteRow195 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow195Reversals j == 1)
    (195, 195 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block346
end

section
namespace EN.Certificate.ReplayFlagActions.Block346


open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The flag-action routes for row index 205. -/
def RouteRow205 : Array (Route 2) := doubleRoutes% "13146:;13147:;13148:;13149:;13150:;13151:;\
    13152:;13153:;13154:;13155:;13156:;13157:;13158:;13159:;13160:;13161:;13162:;13163:;13164:\
    \x3b13165:;13166:;13167:;13168:;13169:;13170:;13171:;13172:;13173:;13174:;13175:;13176:;13\
    177:;13178:;13179:;13180:;13181:;13182:;13183:;13184:;13185:;13186:;13187:;13188:;13189:;1\
    3190:;13191:;13192:;13193:;13194:;13195:;13196:;13197:;13198:;13199:;13200:;13201:;13202:;\
    13203:;13204:;13205:;13206:;13207:;13208:;13209:;13210:;13211:;13212:;13213:;13214:;13215:\
    \x3b13216:;13217:;13218:;13219:;13220:;13221:;13222:;13223:;13224:;13225:;13226:;13227:;13\
    228:;13229:;13230:;13231:;13232:;13233:;13234:;13235:;13236:;13237:;13238:;13239:;13240:;1\
    3241:;13242:;13243:;13244:;13245:;13246:;13247:;13248:;13249:;13250:;13251:;13252:;13253:;\
    13254:;13255:;13256:;13257:;13258:;13259:;13260:;13261:;13262:;13263:;13264:;13265:;13266:\
    \x3b13267:;13268:;13269:;13270:;13271:;13272:;13273:;13274:;13275:;13276:;13277:;13278:;13\
    279:"
/-- The recorded number of reversed routes for row 205. -/
def RouteRow205Reversals : ℕ := 0

/-- The route validity condition for a column of row 205. -/
abbrev RouteRow205Check (j : Fin 134) : Prop :=
  let route := (RouteRow205[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow205Reversals j.val == 1)
    (205, 205 + j.val) = true

theorem RouteRow205OK : ∀ j : Fin 134, RouteRow205Check j :=
  Scan346350.checkRow (w := 134) RouteRow205 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow205Reversals j == 1)
    (205, 205 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 207. -/
def RouteRow207 : Array (Route 2) := doubleRoutes% "13280:;13281:;13152:1;13152:10;13282:;1328\
    3:;13284:;13285:;13286:;13287:;13288:;13289:;13290:;13291:;13292:;13293:;13294:;13295:;132\
    96:;13297:;13298:;13299:;13300:;13301:;13302:;13303:;13304:;13305:;13306:;13307:;13308:;13\
    309:;13310:;13311:;13312:;13313:;13314:;13315:;13316:;13317:;13318:;13319:;13320:;13321:;1\
    3322:;13323:;13324:;13325:;13287:0;13286:0;13288:0;13290:0;13289:0;13291:0;13292:0;13293:0\
    \x3b13294:0;13296:0;13295:0;13297:0;13298:0;13300:0;13299:0;13301:0;13302:0;13303:0;13304:\
    0;13306:0;13305:0;13307:0;13309:0;13308:0;13310:0;13311:0;13312:0;13313:0;13314:0;13316:0;\
    13315:0;13317:0;13318:0;13320:0;13319:0;13321:0;13322:0;13323:0;13324:0;13325:0;13326:;133\
    26:0;13327:;13328:;13328:0;13329:;13330:;13331:;13331:0;13332:;13333:;13333:0;13334:;13335\
    :;13336:;13336:0;13337:;13338:;13339:;13339:0;13340:;13341:;13341:0;13342:;13343:;13343:0;\
    13344:;13345:;13346:;13347:;13347:0;13348:;13349:;13349:0;13350:;13351:;13352:;13352:0;133\
    53:;13354:;13355:;13356:;13356:0;13357:"
/-- The recorded number of reversed routes for row 207. -/
def RouteRow207Reversals : ℕ := 12

/-- The route validity condition for a column of row 207. -/
abbrev RouteRow207Check (j : Fin 132) : Prop :=
  let route := (RouteRow207[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow207Reversals j.val == 1)
    (207, 207 + j.val) = true

theorem RouteRow207OK : ∀ j : Fin 132, RouteRow207Check j :=
  Scan346350.checkRow (w := 132) RouteRow207 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow207Reversals j == 1)
    (207, 207 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 208. -/
def RouteRow208 : Array (Route 2) := doubleRoutes% "13358:;13153:1;13153:10;13283:1;13359:;133\
    60:;13361:;13362:;13363:;13364:;13365:;13366:;13367:;13368:;13369:;13370:;13371:;13372:;13\
    373:;13374:;13375:;13376:;13377:;13378:;13379:;13380:;13381:;13382:;13383:;13384:;13385:;1\
    3386:;13387:;13388:;13389:;13390:;13391:;13392:;13393:;13394:;13395:;13396:;13397:;13398:;\
    13399:;13400:;13401:;13363:0;13362:0;13364:0;13366:0;13365:0;13367:0;13368:0;13369:0;13370\
    :0;13372:0;13371:0;13373:0;13374:0;13376:0;13375:0;13377:0;13378:0;13379:0;13380:0;13382:0\
    \x3b13381:0;13383:0;13385:0;13384:0;13386:0;13387:0;13388:0;13389:0;13390:0;13392:0;13391:\
    0;13393:0;13394:0;13396:0;13395:0;13397:0;13398:0;13399:0;13400:0;13401:0;13402:;13402:0;1\
    3403:;13404:;13404:0;13405:;13406:;13407:;13407:0;13408:;13409:;13409:0;13410:;13411:;1341\
    2:;13412:0;13413:;13414:;13415:;13415:0;13416:;13417:;13417:0;13418:;13419:;13419:0;13420:\
    \x3b13421:;13422:;13423:;13423:0;13424:;13425:;13425:0;13426:;13427:;13428:;13428:0;13429:\
    \x3b13430:;13431:;13432:;13432:0;13433:"
/-- The recorded number of reversed routes for row 208. -/
def RouteRow208Reversals : ℕ := 14

/-- The route validity condition for a column of row 208. -/
abbrev RouteRow208Check (j : Fin 131) : Prop :=
  let route := (RouteRow208[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow208Reversals j.val == 1)
    (208, 208 + j.val) = true

theorem RouteRow208OK : ∀ j : Fin 131, RouteRow208Check j :=
  Scan346350.checkRow (w := 131) RouteRow208 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow208Reversals j == 1)
    (208, 208 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 213. -/
def RouteRow213 : Array (Route 2) := doubleRoutes% "13434:;13435:;13436:;13437:;13438:;13436:1;134\
    37:1;13438:1;13439:;13440:;13441:;13442:;13443:;13444:;13445:;13446:;13447:;13448:;13449:;1345\
    0:;13451:;13446:1;13447:1;13448:1;13442:1;13443:1;13444:1;13445:1;13449:1;13450:1;13451:1;1345\
    2:;13453:;13454:;13455:;13452:1;13453:1;13454:1;13455:1;13456:;13457:;13458:;13437:0;13436:0;1\
    3438:0;13437:10;13436:10;13438:10;13439:0;13440:0;13441:0;13443:0;13442:0;13444:0;13445:0;1344\
    7:0;13446:0;13448:0;13449:0;13450:0;13451:0;13447:10;13446:10;13448:10;13443:10;13442:10;13444\
    :10;13445:10;13449:10;13450:10;13451:10;13453:0;13452:0;13454:0;13455:0;13453:10;13452:10;1345\
    4:10;13455:10;13456:0;13457:0;13458:0;13459:;13459:0;13460:;13459:1;13459:10;13460:1;13461:;13\
    462:;13462:0;13463:;13464:;13464:0;13465:;13466:;13467:;13467:0;13468:;13469:;13470:;13470:0;1\
    3471:;13467:1;13467:10;13468:1;13464:1;13464:10;13465:1;13466:1;13469:1;13470:1;13470:10;13471\
    :1;13472:;13472:0;13473:;13474:;13472:1;13472:10;13473:1;13474:1;13475:;13476:;13476:0;13477:"
/-- The recorded number of reversed routes for row 213. -/
def RouteRow213Reversals : ℕ := 0

/-- The route validity condition for a column of row 213. -/
abbrev RouteRow213Check (j : Fin 126) : Prop :=
  let route := (RouteRow213[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow213Reversals j.val == 1)
    (213, 213 + j.val) = true

theorem RouteRow213OK : ∀ j : Fin 126, RouteRow213Check j :=
  Scan346350.checkRow (w := 126) RouteRow213 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow213Reversals j == 1)
    (213, 213 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block346
end

section
namespace EN.Certificate.ReplayFlagActions.Block346


open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The flag-action routes for row index 214. -/
def RouteRow214 : Array (Route 2) := doubleRoutes% "13478:;13479:;13480:;13481:;13479:1;13480:1;13\
    481:1;13482:;13483:;13484:;13485:;13486:;13487:;13488:;13489:;13490:;13491:;13492:;13493:;1349\
    4:;13489:1;13490:1;13491:1;13485:1;13486:1;13487:1;13488:1;13492:1;13493:1;13494:1;13495:;1349\
    6:;13497:;13498:;13495:1;13496:1;13497:1;13498:1;13499:;13500:;13501:;13480:0;13479:0;13481:0;\
    13480:10;13479:10;13481:10;13482:0;13483:0;13484:0;13486:0;13485:0;13487:0;13488:0;13490:0;134\
    89:0;13491:0;13492:0;13493:0;13494:0;13490:10;13489:10;13491:10;13486:10;13485:10;13487:10;134\
    88:10;13492:10;13493:10;13494:10;13496:0;13495:0;13497:0;13498:0;13496:10;13495:10;13497:10;13\
    498:10;13499:0;13500:0;13501:0;13502:;13502:0;13503:;13502:1;13502:10;13503:1;13504:;13505:;13\
    505:0;13506:;13507:;13507:0;13508:;13509:;13510:;13510:0;13511:;13512:;13513:;13513:0;13514:;1\
    3510:1;13510:10;13511:1;13507:1;13507:10;13508:1;13509:1;13512:1;13513:1;13513:10;13514:1;1351\
    5:;13515:0;13516:;13517:;13515:1;13515:10;13516:1;13517:1;13518:;13519:;13519:0;13520:"
/-- The recorded number of reversed routes for row 214. -/
def RouteRow214Reversals : ℕ := 0

/-- The route validity condition for a column of row 214. -/
abbrev RouteRow214Check (j : Fin 125) : Prop :=
  let route := (RouteRow214[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow214Reversals j.val == 1)
    (214, 214 + j.val) = true

theorem RouteRow214OK : ∀ j : Fin 125, RouteRow214Check j :=
  Scan346350.checkRow (w := 125) RouteRow214 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow214Reversals j == 1)
    (214, 214 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 215. -/
def RouteRow215 : Array (Route 2) := doubleRoutes% "13521:;13522:;13523:;13524:;13525:;13526:;\
    13527:;13528:;13529:;13530:;13531:;13532:;13533:;13534:;13535:;13536:;13537:;13538:;13539:\
    \x3b13540:;13541:;13542:;13543:;13544:;13545:;13546:;13547:;13548:;13549:;13550:;13551:;13\
    552:;13553:;13554:;13555:;13556:;13557:;13558:;13559:;13560:;13561:;13562:;13563:;13564:;1\
    3565:;13566:;13567:;13568:;13569:;13570:;13571:;13572:;13573:;13574:;13575:;13576:;13577:;\
    13578:;13579:;13580:;13581:;13582:;13583:;13584:;13585:;13586:;13587:;13588:;13589:;13590:\
    \x3b13591:;13592:;13593:;13594:;13595:;13596:;13597:;13598:;13599:;13600:;13601:;13602:;13\
    603:;13604:;13605:;13606:;13607:;13608:;13609:;13610:;13611:;13612:;13613:;13614:;13615:;1\
    3616:;13617:;13618:;13619:;13620:;13621:;13622:;13623:;13624:;13625:;13626:;13627:;13628:;\
    13629:;13630:;13631:;13632:;13633:;13634:;13635:;13636:;13637:;13638:;13639:;13640:;13641:\
    \x3b13642:;13643:;13644:"
/-- The recorded number of reversed routes for row 215. -/
def RouteRow215Reversals : ℕ := 0

/-- The route validity condition for a column of row 215. -/
abbrev RouteRow215Check (j : Fin 124) : Prop :=
  let route := (RouteRow215[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow215Reversals j.val == 1)
    (215, 215 + j.val) = true

theorem RouteRow215OK : ∀ j : Fin 124, RouteRow215Check j :=
  Scan346350.checkRow (w := 124) RouteRow215 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow215Reversals j == 1)
    (215, 215 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 216. -/
def RouteRow216 : Array (Route 2) := doubleRoutes% "13645:;13646:;13525:1;13647:;13648:;13649:\
    \x3b13650:;13651:;13652:;13653:;13654:;13655:;13656:;13657:;13658:;13659:;13660:;13661:;13\
    662:;13663:;13664:;13665:;13666:;13667:;13668:;13669:;13670:;13671:;13672:;13673:;13674:;1\
    3675:;13676:;13677:;13678:;13679:;13680:;13681:;13682:;13683:;13561:0;13684:;13685:;13564:\
    10;13686:;13687:;13688:;13689:;13690:;13691:;13692:;13693:;13694:;13695:;13696:;13697:;136\
    98:;13699:;13700:;13701:;13702:;13703:;13704:;13705:;13706:;13707:;13708:;13709:;13710:;13\
    711:;13712:;13713:;13714:;13715:;13716:;13717:;13718:;13719:;13720:;13721:;13722:;13723:;1\
    3724:;13725:;13726:;13727:;13728:;13729:;13730:;13731:;13732:;13733:;13734:;13735:;13736:;\
    13737:;13738:;13739:;13740:;13741:;13742:;13743:;13744:;13745:;13746:;13747:;13748:;13749:\
    \x3b13750:;13751:;13752:;13753:;13754:;13755:;13756:;13757:;13758:;13759:;13760:;13761:;13\
    762:;13763:;13764:"
/-- The recorded number of reversed routes for row 216. -/
def RouteRow216Reversals : ℕ := 9895604649988

/-- The route validity condition for a column of row 216. -/
abbrev RouteRow216Check (j : Fin 123) : Prop :=
  let route := (RouteRow216[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow216Reversals j.val == 1)
    (216, 216 + j.val) = true

theorem RouteRow216OK : ∀ j : Fin 123, RouteRow216Check j :=
  Scan346350.checkRow (w := 123) RouteRow216 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow216Reversals j == 1)
    (216, 216 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 217. -/
def RouteRow217 : Array (Route 2) := doubleRoutes% "13765:;13526:1;13648:1;13766:;13767:;13768\
    :;13769:;13770:;13771:;13772:;13773:;13774:;13775:;13776:;13777:;13778:;13779:;13780:;1378\
    1:;13782:;13783:;13784:;13785:;13786:;13787:;13788:;13789:;13790:;13791:;13792:;13793:;137\
    94:;13795:;13796:;13797:;13798:;13799:;13800:;13684:0;13563:0;13801:;13686:10;13566:10;138\
    02:;13803:;13804:;13805:;13806:;13807:;13808:;13809:;13810:;13811:;13812:;13813:;13814:;13\
    815:;13816:;13817:;13818:;13819:;13820:;13821:;13822:;13823:;13824:;13825:;13826:;13827:;1\
    3828:;13829:;13830:;13831:;13832:;13833:;13834:;13835:;13836:;13837:;13838:;13839:;13840:;\
    13841:;13842:;13843:;13844:;13845:;13846:;13847:;13848:;13849:;13850:;13851:;13852:;13853:\
    \x3b13854:;13855:;13856:;13857:;13858:;13859:;13860:;13861:;13862:;13863:;13864:;13865:;13\
    866:;13867:;13868:;13869:;13870:;13871:;13872:;13873:;13874:;13875:;13876:;13877:;13878:;1\
    3879:;13880:"
/-- The recorded number of reversed routes for row 217. -/
def RouteRow217Reversals : ℕ := 7421703487494

/-- The route validity condition for a column of row 217. -/
abbrev RouteRow217Check (j : Fin 122) : Prop :=
  let route := (RouteRow217[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow217Reversals j.val == 1)
    (217, 217 + j.val) = true

theorem RouteRow217OK : ∀ j : Fin 122, RouteRow217Check j :=
  Scan346350.checkRow (w := 122) RouteRow217 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow217Reversals j == 1)
    (217, 217 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block346
end

section
namespace EN.Certificate.ReplayFlagActions.Block346


open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The flag-action routes for row index 221. -/
def RouteRow221 : Array (Route 2) := doubleRoutes% "13881:;13882:;13883:;13884:;13885:;13886:;\
    13887:;13888:;13889:;13890:;13891:;13892:;13893:;13888:1;13889:1;13890:1;13884:1;13885:1;1\
    3886:1;13887:1;13891:1;13892:1;13893:1;13894:;13895:;13896:;13897:;13894:1;13895:1;13896:1\
    \x3b13897:1;13898:;13899:;13900:;13687:0;13567:0;13803:0;13687:10;13567:10;13803:10;13901:\
    \x3b13902:;13903:;13904:;13905:;13906:;13907:;13908:;13909:;13910:;13911:;13912:;13913:;13\
    908:1;13909:1;13910:1;13904:1;13905:1;13906:1;13907:1;13911:1;13912:1;13913:1;13914:;13915\
    :;13916:;13917:;13914:1;13915:1;13916:1;13917:1;13918:;13919:;13920:;13921:;13922:;13923:;\
    13921:1;13922:1;13923:1;13924:;13925:;13926:;13927:;13928:;13929:;13930:;13931:;13932:;139\
    33:;13934:;13935:;13936:;13937:;13938:;13932:1;13933:1;13934:1;13928:1;13929:1;13930:1;139\
    31:1;13935:1;13936:1;13937:1;13938:1;13939:;13940:;13941:;13942:;13939:1;13940:1;13941:1;1\
    3942:1;13943:;13944:;13945:;13946:"
/-- The recorded number of reversed routes for row 221. -/
def RouteRow221Reversals : ℕ := 1082331758592

/-- The route validity condition for a column of row 221. -/
abbrev RouteRow221Check (j : Fin 118) : Prop :=
  let route := (RouteRow221[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow221Reversals j.val == 1)
    (221, 221 + j.val) = true

theorem RouteRow221OK : ∀ j : Fin 118, RouteRow221Check j :=
  Scan346350.checkRow (w := 118) RouteRow221 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow221Reversals j == 1)
    (221, 221 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 222. -/
def RouteRow222 : Array (Route 2) := doubleRoutes% "13947:;13948:;13949:;13950:;13951:;13952:;1395\
    3:;13954:;13955:;13956:;13957:;13958:;13953:1;13954:1;13955:1;13949:1;13950:1;13951:1;13952:1;\
    13956:1;13957:1;13958:1;13959:;13960:;13961:;13962:;13959:1;13960:1;13961:1;13962:1;13963:;139\
    64:;13965:;13688:0;13568:0;13804:0;13688:10;13568:10;13804:10;13902:0;13966:;13967:;13968:;139\
    69:;13970:;13971:;13972:;13973:;13974:;13975:;13976:;13977:;13972:1;13973:1;13974:1;13968:1;13\
    969:1;13970:1;13971:1;13975:1;13976:1;13977:1;13978:;13979:;13980:;13981:;13978:1;13979:1;1398\
    0:1;13981:1;13982:;13983:;13984:;13985:;13986:;13987:;13985:1;13986:1;13987:1;13988:;13989:;13\
    990:;13991:;13992:;13993:;13994:;13995:;13996:;13997:;13998:;13999:;14000:;14001:;14002:;13996\
    :1;13997:1;13998:1;13992:1;13993:1;13994:1;13995:1;13999:1;14000:1;14001:1;14002:1;14003:;1400\
    4:;14005:;14006:;14003:1;14004:1;14005:1;14006:1;14007:;14008:;14009:;14010:"
/-- The recorded number of reversed routes for row 222. -/
def RouteRow222Reversals : ℕ := 1090921693184

/-- The route validity condition for a column of row 222. -/
abbrev RouteRow222Check (j : Fin 117) : Prop :=
  let route := (RouteRow222[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow222Reversals j.val == 1)
    (222, 222 + j.val) = true

theorem RouteRow222OK : ∀ j : Fin 117, RouteRow222Check j :=
  Scan346350.checkRow (w := 117) RouteRow222 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow222Reversals j == 1)
    (222, 222 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 223. -/
def RouteRow223 : Array (Route 2) := doubleRoutes% "14011:;14012:;14013:;14014:;14015:;14016:;\
    14017:;14018:;14019:;14020:;14021:;14016:1;14017:1;14018:1;14012:1;14013:1;14014:1;14015:1\
    \x3b14019:1;14020:1;14021:1;14022:;14023:;14024:;14025:;14022:1;14023:1;14024:1;14025:1;14\
    026:;14027:;14028:;13689:0;13569:0;13805:0;13689:10;13569:10;13805:10;13903:0;13967:0;1402\
    9:;14030:;14031:;14032:;14033:;14034:;14035:;14036:;14037:;14038:;14039:;14034:1;14035:1;1\
    4036:1;14030:1;14031:1;14032:1;14033:1;14037:1;14038:1;14039:1;14040:;14041:;14042:;14043:\
    \x3b14040:1;14041:1;14042:1;14043:1;14044:;14045:;14046:;14047:;14048:;14049:;14047:1;1404\
    8:1;14049:1;14050:;14051:;14052:;14053:;14054:;14055:;14056:;14057:;14058:;14059:;14060:;1\
    4061:;14062:;14063:;14064:;14058:1;14059:1;14060:1;14054:1;14055:1;14056:1;14057:1;14061:1\
    \x3b14062:1;14063:1;14064:1;14065:;14066:;14067:;14068:;14065:1;14066:1;14067:1;14068:1;14\
    069:;14070:;14071:;14072:"
/-- The recorded number of reversed routes for row 223. -/
def RouteRow223Reversals : ℕ := 1095216660480

/-- The route validity condition for a column of row 223. -/
abbrev RouteRow223Check (j : Fin 116) : Prop :=
  let route := (RouteRow223[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow223Reversals j.val == 1)
    (223, 223 + j.val) = true

theorem RouteRow223OK : ∀ j : Fin 116, RouteRow223Check j :=
  Scan346350.checkRow (w := 116) RouteRow223 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow223Reversals j == 1)
    (223, 223 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 224. -/
def RouteRow224 : Array (Route 2) := doubleRoutes% "14073:;14074:;14075:;14076:;14077:;14078:;\
    14079:;14080:;14081:;14082:;14083:;14084:;14085:;14086:;14087:;14088:;14089:;14090:;14091:\
    \x3b14092:;14093:;14094:;14095:;14096:;14097:;14098:;14099:;14100:;14101:;14102:;14103:;13\
    691:0;13571:0;13807:0;13704:10;13584:10;13820:10;13905:0;13969:0;14031:0;14104:;14105:;141\
    06:;14107:;14108:;14109:;14110:;14111:;14112:;14113:;14114:;14115:;14116:;14117:;14118:;14\
    119:;14120:;14121:;14122:;14123:;14124:;14125:;14126:;14127:;14128:;14129:;14130:;14131:;1\
    4132:;14133:;14134:;14135:;14136:;14137:;14138:;14139:;14140:;14141:;14142:;14143:;14144:;\
    14145:;14146:;14147:;14148:;14149:;14150:;14151:;14152:;14153:;14154:;14155:;14156:;14157:\
    \x3b14158:;14159:;14160:;14161:;14162:;14163:;14164:;14165:;14166:;14167:;14168:;14169:;14\
    170:;14171:;14172:;14173:;14174:;14175:;14176:;14177:;14178:"
/-- The recorded number of reversed routes for row 224. -/
def RouteRow224Reversals : ℕ := 1097364144128

/-- The route validity condition for a column of row 224. -/
abbrev RouteRow224Check (j : Fin 115) : Prop :=
  let route := (RouteRow224[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow224Reversals j.val == 1)
    (224, 224 + j.val) = true

theorem RouteRow224OK : ∀ j : Fin 115, RouteRow224Check j :=
  Scan346350.checkRow (w := 115) RouteRow224 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow224Reversals j == 1)
    (224, 224 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block346
end

section
namespace EN.Certificate.ReplayFlagActions.Block346


open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The flag-action routes for row index 225. -/
def RouteRow225 : Array (Route 2) := doubleRoutes% "14179:;14180:;14181:;14182:;14183:;14184:;\
    14185:;14186:;14187:;14188:;14189:;14190:;14087:1;14191:;14192:;14193:;14194:;14195:;14196\
    :;14197:;14198:;14199:;14200:;14201:;14202:;14203:;14204:;14205:;14206:;14207:;13690:0;135\
    70:0;13806:0;13703:10;13583:10;13819:10;13904:0;13968:0;14030:0;14208:;14104:0;14209:;1421\
    0:;14211:;14212:;14213:;14214:;14215:;14216:;14217:;14218:;14219:;14220:;14117:10;14221:;1\
    4222:;14223:;14224:;14225:;14226:;14227:;14228:;14229:;14230:;14231:;14232:;14233:;14234:;\
    14235:;14236:;14237:;14238:;14239:;14240:;14241:;14242:;14243:;14244:;14245:;14246:;14247:\
    \x3b14248:;14249:;14250:;14251:;14252:;14253:;14254:;14255:;14256:;14257:;14258:;14259:;14\
    260:;14261:;14262:;14263:;14264:;14265:;14266:;14267:;14268:;14269:;14270:;14271:;14272:;1\
    4273:;14274:;14275:;14276:;14277:;14278:;14279:;14280:"
/-- The recorded number of reversed routes for row 225. -/
def RouteRow225Reversals : ℕ := 9008847448444928

/-- The route validity condition for a column of row 225. -/
abbrev RouteRow225Check (j : Fin 114) : Prop :=
  let route := (RouteRow225[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow225Reversals j.val == 1)
    (225, 225 + j.val) = true

theorem RouteRow225OK : ∀ j : Fin 114, RouteRow225Check j :=
  Scan346350.checkRow (w := 114) RouteRow225 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow225Reversals j == 1)
    (225, 225 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 226. -/
def RouteRow226 : Array (Route 2) := doubleRoutes% "14281:;14282:;14283:;14284:;14285:;14286:;\
    14287:;14288:;14289:;14290:;14291:;14088:1;14192:1;14292:;14293:;14294:;14295:;14296:;1429\
    7:;14298:;14299:;14300:;14301:;14302:;14303:;14304:;14305:;14306:;14307:;13692:0;13572:0;1\
    3808:0;13705:10;13585:10;13821:10;13906:0;13970:0;14032:0;14209:0;14106:0;14308:;14309:;14\
    310:;14311:;14312:;14313:;14314:;14315:;14316:;14317:;14318:;14221:10;14119:10;14319:;1432\
    0:;14321:;14322:;14323:;14324:;14325:;14326:;14327:;14328:;14329:;14330:;14331:;14332:;143\
    33:;14334:;14335:;14336:;14337:;14338:;14339:;14340:;14341:;14342:;14343:;14344:;14345:;14\
    346:;14347:;14348:;14349:;14350:;14351:;14352:;14353:;14354:;14355:;14356:;14357:;14358:;1\
    4359:;14360:;14361:;14362:;14363:;14364:;14365:;14366:;14367:;14368:;14369:;14370:;14371:;\
    14372:;14373:;14374:;14375:;14376:;14377:;14378:"
/-- The recorded number of reversed routes for row 226. -/
def RouteRow226Reversals : ℕ := 6756498415818752

/-- The route validity condition for a column of row 226. -/
abbrev RouteRow226Check (j : Fin 113) : Prop :=
  let route := (RouteRow226[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow226Reversals j.val == 1)
    (226, 226 + j.val) = true

theorem RouteRow226OK : ∀ j : Fin 113, RouteRow226Check j :=
  Scan346350.checkRow (w := 113) RouteRow226 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow226Reversals j == 1)
    (226, 226 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 227. -/
def RouteRow227 : Array (Route 2) := doubleRoutes% "14379:;14380:;14381:;14382:;14383:;14384:;\
    14385:;14386:;14387:;14388:;14089:1;14193:1;14293:1;14389:;14390:;14391:;14392:;14393:;143\
    94:;14395:;14396:;14397:;14398:;14399:;14400:;14401:;14402:;14403:;13693:0;13573:0;13809:0\
    \x3b13706:10;13586:10;13822:10;13907:0;13971:0;14033:0;14210:0;14107:0;14309:0;14404:;1440\
    5:;14406:;14407:;14408:;14409:;14410:;14411:;14412:;14413:;14222:10;14120:10;14320:10;1441\
    4:;14415:;14416:;14417:;14418:;14419:;14420:;14421:;14422:;14423:;14424:;14425:;14426:;144\
    27:;14428:;14429:;14430:;14431:;14432:;14433:;14434:;14435:;14436:;14437:;14438:;14439:;14\
    440:;14441:;14442:;14443:;14444:;14445:;14446:;14447:;14448:;14449:;14450:;14451:;14452:;1\
    4453:;14454:;14455:;14456:;14457:;14458:;14459:;14460:;14461:;14462:;14463:;14464:;14465:;\
    14466:;14467:;14468:;14469:;14470:;14471:;14472:"
/-- The recorded number of reversed routes for row 227. -/
def RouteRow227Reversals : ℕ := 7882398591097856

/-- The route validity condition for a column of row 227. -/
abbrev RouteRow227Check (j : Fin 112) : Prop :=
  let route := (RouteRow227[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow227Reversals j.val == 1)
    (227, 227 + j.val) = true

theorem RouteRow227OK : ∀ j : Fin 112, RouteRow227Check j :=
  Scan346350.checkRow (w := 112) RouteRow227 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow227Reversals j == 1)
    (227, 227 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 228. -/
def RouteRow228 : Array (Route 2) := doubleRoutes% "14473:;14474:;14475:;14476:;14477:;14478:;\
    14479:;14480:;14481:;14083:1;14188:1;14289:1;14386:1;14482:;14483:;14484:;14485:;14486:;14\
    487:;14488:;14489:;14490:;14491:;14492:;14493:;14494:;14495:;13695:0;13575:0;13811:0;13701\
    :10;13581:10;13817:10;13909:0;13973:0;14035:0;14212:0;14109:0;14311:0;14406:0;14496:;14497\
    :;14498:;14499:;14500:;14501:;14502:;14503:;14504:;14218:10;14115:10;14317:10;14412:10;145\
    05:;14506:;14507:;14508:;14509:;14510:;14511:;14512:;14513:;14514:;14515:;14516:;14517:;14\
    518:;14519:;14520:;14521:;14522:;14523:;14524:;14525:;14526:;14527:;14528:;14529:;14530:;1\
    4531:;14532:;14533:;14534:;14535:;14536:;14537:;14538:;14539:;14540:;14541:;14542:;14543:;\
    14544:;14545:;14546:;14547:;14548:;14549:;14550:;14551:;14552:;14553:;14554:;14555:;14556:\
    \x3b14557:;14558:;14559:;14560:;14561:;14562:"
/-- The recorded number of reversed routes for row 228. -/
def RouteRow228Reversals : ℕ := 8445348678737408

/-- The route validity condition for a column of row 228. -/
abbrev RouteRow228Check (j : Fin 111) : Prop :=
  let route := (RouteRow228[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow228Reversals j.val == 1)
    (228, 228 + j.val) = true

theorem RouteRow228OK : ∀ j : Fin 111, RouteRow228Check j :=
  Scan346350.checkRow (w := 111) RouteRow228 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow228Reversals j == 1)
    (228, 228 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block346
end

section
namespace EN.Certificate.ReplayFlagActions.Block346


open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The flag-action routes for row index 229. -/
def RouteRow229 : Array (Route 2) := doubleRoutes% "14563:;14564:;14565:;14566:;14567:;14480:1;145\
    68:;14569:;14084:1;14189:1;14290:1;14387:1;14570:;14571:;14572:;14573:;14574:;14575:;14576:;14\
    577:;14578:;14579:;14580:;14581:;14582:;14583:;13694:0;13574:0;13810:0;13700:10;13580:10;13816\
    :10;13908:0;13972:0;14034:0;14211:0;14108:0;14310:0;14405:0;14584:;14496:0;14585:;14586:;14587\
    :;14588:;14589:;14502:10;14590:;14217:10;14114:10;14316:10;14411:10;14591:;14592:;14593:;14594\
    :;14595:;14596:;14597:;14598:;14599:;14600:;14601:;14602:;14603:;14604:;14605:;14606:;14607:;1\
    4608:;14609:;14610:;14611:;14612:;14613:;14614:;14615:;14616:;14617:;14618:;14619:;14620:;1462\
    1:;14622:;14623:;14624:;14625:;14626:;14627:;14628:;14629:;14630:;14631:;14632:;14633:;14634:;\
    14635:;14636:;14637:;14638:;14639:;14640:;14641:;14642:;14643:;14644:;14645:;14646:;14647:;146\
    48:"
/-- The recorded number of reversed routes for row 229. -/
def RouteRow229Reversals : ℕ := 4294142595174176

/-- The route validity condition for a column of row 229. -/
abbrev RouteRow229Check (j : Fin 110) : Prop :=
  let route := (RouteRow229[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow229Reversals j.val == 1)
    (229, 229 + j.val) = true

theorem RouteRow229OK : ∀ j : Fin 110, RouteRow229Check j :=
  Scan346350.checkRow (w := 110) RouteRow229 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow229Reversals j == 1)
    (229, 229 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 230. -/
def RouteRow230 : Array (Route 2) := doubleRoutes% "14649:;14650:;14651:;14652:;14481:1;14569:1;14\
    653:;14085:1;14190:1;14291:1;14388:1;14654:;14655:;14656:;14657:;14658:;14659:;14660:;14661:;1\
    4662:;14663:;14664:;14665:;14666:;14667:;13696:0;13576:0;13812:0;13702:10;13582:10;13818:10;13\
    910:0;13974:0;14036:0;14213:0;14110:0;14312:0;14407:0;14585:0;14498:0;14668:;14669:;14670:;146\
    71:;14590:10;14504:10;14672:;14219:10;14116:10;14318:10;14413:10;14673:;14674:;14675:;14676:;1\
    4677:;14678:;14679:;14680:;14681:;14682:;14683:;14684:;14685:;14686:;14687:;14688:;14689:;1469\
    0:;14691:;14692:;14693:;14694:;14695:;14696:;14697:;14698:;14699:;14700:;14701:;14702:;14703:;\
    14704:;14705:;14706:;14707:;14708:;14709:;14710:;14711:;14712:;14713:;14714:;14715:;14716:;147\
    17:;14718:;14719:;14720:;14721:;14722:;14723:;14724:;14725:;14726:;14727:;14728:;14729:;14730:"
/-- The recorded number of reversed routes for row 230. -/
def RouteRow230Reversals : ℕ := 2164938361538480

/-- The route validity condition for a column of row 230. -/
abbrev RouteRow230Check (j : Fin 109) : Prop :=
  let route := (RouteRow230[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow230Reversals j.val == 1)
    (230, 230 + j.val) = true

theorem RouteRow230OK : ∀ j : Fin 109, RouteRow230Check j :=
  Scan346350.checkRow (w := 109) RouteRow230 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow230Reversals j == 1)
    (230, 230 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 231. -/
def RouteRow231 : Array (Route 2) := doubleRoutes% "14731:;14732:;14733:;14482:1;14570:1;14654\
    :1;14090:1;14194:1;14294:1;14390:1;14734:;14735:;14736:;14737:;14738:;14739:;14740:;14741:\
    \x3b14742:;14743:;14744:;14745:;14746:;14747:;13697:0;13577:0;13813:0;13707:10;13587:10;13\
    823:10;13911:0;13975:0;14037:0;14214:0;14111:0;14313:0;14408:0;14586:0;14499:0;14669:0;147\
    48:;14749:;14750:;14591:10;14505:10;14673:10;14223:10;14121:10;14321:10;14415:10;14751:;14\
    752:;14753:;14754:;14755:;14756:;14757:;14758:;14759:;14760:;14761:;14762:;14763:;14764:;1\
    4765:;14766:;14767:;14768:;14769:;14770:;14771:;14772:;14773:;14774:;14775:;14776:;14777:;\
    14778:;14779:;14780:;14781:;14782:;14783:;14784:;14785:;14786:;14787:;14788:;14789:;14790:\
    \x3b14791:;14792:;14793:;14794:;14795:;14796:;14797:;14798:;14799:;14800:;14801:;14802:;14\
    803:;14804:;14805:;14806:;14807:;14808:"
/-- The recorded number of reversed routes for row 231. -/
def RouteRow231Reversals : ℕ := 1118203308671992

/-- The route validity condition for a column of row 231. -/
abbrev RouteRow231Check (j : Fin 108) : Prop :=
  let route := (RouteRow231[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow231Reversals j.val == 1)
    (231, 231 + j.val) = true

theorem RouteRow231OK : ∀ j : Fin 108, RouteRow231Check j :=
  Scan346350.checkRow (w := 108) RouteRow231 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow231Reversals j == 1)
    (231, 231 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 232. -/
def RouteRow232 : Array (Route 2) := doubleRoutes% "14809:;14810:;14483:1;14571:1;14655:1;1409\
    1:1;14195:1;14295:1;14391:1;14735:1;14811:;14812:;14813:;14814:;14815:;14816:;14817:;14818\
    :;14819:;14820:;14821:;14822:;14823:;13698:0;13578:0;13814:0;13708:10;13588:10;13824:10;13\
    912:0;13976:0;14038:0;14215:0;14112:0;14314:0;14409:0;14587:0;14500:0;14670:0;14749:0;1482\
    4:;14825:;14592:10;14506:10;14674:10;14224:10;14122:10;14322:10;14416:10;14752:10;14826:;1\
    4827:;14828:;14829:;14830:;14831:;14832:;14833:;14834:;14835:;14836:;14837:;14838:;14839:;\
    14840:;14841:;14842:;14843:;14844:;14845:;14846:;14847:;14848:;14849:;14850:;14851:;14852:\
    \x3b14853:;14854:;14855:;14856:;14857:;14858:;14859:;14860:;14861:;14862:;14863:;14864:;14\
    865:;14866:;14867:;14868:;14869:;14870:;14871:;14872:;14873:;14874:;14875:;14876:;14877:;1\
    4878:;14879:;14880:;14881:;14882:"
/-- The recorded number of reversed routes for row 232. -/
def RouteRow232Reversals : ℕ := 1122601363571708

/-- The route validity condition for a column of row 232. -/
abbrev RouteRow232Check (j : Fin 107) : Prop :=
  let route := (RouteRow232[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow232Reversals j.val == 1)
    (232, 232 + j.val) = true

theorem RouteRow232OK : ∀ j : Fin 107, RouteRow232Check j :=
  Scan346350.checkRow (w := 107) RouteRow232 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow232Reversals j == 1)
    (232, 232 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block346
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block346


open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The flag-action routes for row index 233. -/
def RouteRow233 : Array (Route 2) := doubleRoutes% "14883:;14484:1;14572:1;14656:1;14092:1;141\
    96:1;14296:1;14392:1;14736:1;14812:1;14884:;14885:;14886:;14887:;14888:;14889:;14890:;1489\
    1:;14892:;14893:;14894:;14895:;13699:0;13579:0;13815:0;13709:10;13589:10;13825:10;13913:0;\
    13977:0;14039:0;14216:0;14113:0;14315:0;14410:0;14588:0;14501:0;14671:0;14750:0;14825:0;14\
    896:;14593:10;14507:10;14675:10;14225:10;14123:10;14323:10;14417:10;14753:10;14827:10;1489\
    7:;14898:;14899:;14900:;14901:;14902:;14903:;14904:;14905:;14906:;14907:;14908:;14909:;149\
    10:;14911:;14912:;14913:;14914:;14915:;14916:;14917:;14918:;14919:;14920:;14921:;14922:;14\
    923:;14924:;14925:;14926:;14927:;14928:;14929:;14930:;14931:;14932:;14933:;14934:;14935:;1\
    4936:;14937:;14938:;14939:;14940:;14941:;14942:;14943:;14944:;14945:;14946:;14947:;14948:;\
    14949:;14950:;14951:;14952:"
/-- The recorded number of reversed routes for row 233. -/
def RouteRow233Reversals : ℕ := 1124800391021566

/-- The route validity condition for a column of row 233. -/
abbrev RouteRow233Check (j : Fin 106) : Prop :=
  let route := (RouteRow233[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow233Reversals j.val == 1)
    (233, 233 + j.val) = true

theorem RouteRow233OK : ∀ j : Fin 106, RouteRow233Check j :=
  Scan346350.checkRow (w := 106) RouteRow233 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow233Reversals j == 1)
    (233, 233 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 244. -/
def RouteRow244 : Array (Route 2) := doubleRoutes% "14953:;14954:;14955:;14956:;14957:;14958:;\
    14959:;14960:;14961:;14962:;14963:;13711:0;13591:0;13827:0;13715:10;13595:10;13831:10;1391\
    5:0;13979:0;14041:0;14227:0;14125:0;14325:0;14419:0;14595:0;14509:0;14677:0;14755:0;14829:\
    0;14899:0;14599:10;14513:10;14681:10;14231:10;14129:10;14329:10;14423:10;14759:10;14833:10\
    \x3b14903:10;14964:;14965:;14966:;14967:;14968:;14969:;14970:;14971:;14972:;14973:;14974:;\
    14975:;14976:;14977:;14978:;14979:;14980:;14981:;14982:;14983:;14984:;14985:;14986:;14987:\
    \x3b14988:;14989:;14990:;14991:;14992:;14993:;14994:;14995:;14996:;14997:;14998:;14999:;15\
    000:;15001:;15002:;15003:;15004:;15005:;15006:;15007:;15008:;15009:;15010:;15011:;15012:;1\
    5013:;15014:;15015:;15016:;15017:;15018:"
/-- The recorded number of reversed routes for row 244. -/
def RouteRow244Reversals : ℕ := 1099511625728

/-- The route validity condition for a column of row 244. -/
abbrev RouteRow244Check (j : Fin 95) : Prop :=
  let route := (RouteRow244[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow244Reversals j.val == 1)
    (244, 244 + j.val) = true

theorem RouteRow244OK : ∀ j : Fin 95, RouteRow244Check j :=
  Scan346350.checkRow (w := 95) RouteRow244 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow244Reversals j == 1)
    (244, 244 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 245. -/
def RouteRow245 : Array (Route 2) := doubleRoutes% "15019:;15020:;15021:;14958:1;15022:;15023:\
    \x3b15024:;15025:;15026:;15027:;13710:0;13590:0;13826:0;13714:10;13594:10;13830:10;13914:0\
    \x3b13978:0;14040:0;14226:0;14124:0;14324:0;14418:0;14594:0;14508:0;14676:0;14754:0;14828:\
    0;14898:0;14598:10;14512:10;14680:10;14230:10;14128:10;14328:10;14422:10;14758:10;14832:10\
    \x3b14902:10;15028:;14964:0;15029:;15030:;15031:;14968:10;15032:;15033:;15034:;15035:;1503\
    6:;15037:;15038:;15039:;15040:;15041:;15042:;15043:;15044:;15045:;15046:;15047:;15048:;150\
    49:;15050:;15051:;15052:;15053:;15054:;15055:;15056:;15057:;15058:;15059:;15060:;15061:;15\
    062:;15063:;15064:;15065:;15066:;15067:;15068:;15069:;15070:;15071:;15072:;15073:;15074:;1\
    5075:;15076:;15077:;15078:;15079:;15080:"
/-- The recorded number of reversed routes for row 245. -/
def RouteRow245Reversals : ℕ := 19241453485064

/-- The route validity condition for a column of row 245. -/
abbrev RouteRow245Check (j : Fin 94) : Prop :=
  let route := (RouteRow245[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow245Reversals j.val == 1)
    (245, 245 + j.val) = true

theorem RouteRow245OK : ∀ j : Fin 94, RouteRow245Check j :=
  Scan346350.checkRow (w := 94) RouteRow245 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow245Reversals j == 1)
    (245, 245 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 246. -/
def RouteRow246 : Array (Route 2) := doubleRoutes% "15081:;15082:;14959:1;15023:1;15083:;15084:;15\
    085:;15086:;15087:;13712:0;13592:0;13828:0;13716:10;13596:10;13832:10;13916:0;13980:0;14042:0;\
    14228:0;14126:0;14326:0;14420:0;14596:0;14510:0;14678:0;14756:0;14830:0;14900:0;14600:10;14514\
    :10;14682:10;14232:10;14130:10;14330:10;14424:10;14760:10;14834:10;14904:10;15029:0;14966:0;15\
    088:;15089:;15032:10;14970:10;15090:;15091:;15092:;15093:;15094:;15095:;15096:;15097:;15098:;1\
    5099:;15100:;15101:;15102:;15103:;15104:;15105:;15106:;15107:;15108:;15109:;15110:;15111:;1511\
    2:;15113:;15114:;15115:;15116:;15117:;15118:;15119:;15120:;15121:;15122:;15123:;15124:;15125:;\
    15126:;15127:;15128:;15129:;15130:;15131:;15132:;15133:;15134:;15135:;15136:;15137:;15138:"
/-- The recorded number of reversed routes for row 246. -/
def RouteRow246Reversals : ℕ := 14293651160588

/-- The route validity condition for a column of row 246. -/
abbrev RouteRow246Check (j : Fin 93) : Prop :=
  let route := (RouteRow246[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow246Reversals j.val == 1)
    (246, 246 + j.val) = true

theorem RouteRow246OK : ∀ j : Fin 93, RouteRow246Check j :=
  Scan346350.checkRow (w := 93) RouteRow246 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow246Reversals j == 1)
    (246, 246 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block346
end

section
namespace EN.Certificate.ReplayFlagActions.Block346


open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The flag-action routes for row index 247. -/
def RouteRow247 : Array (Route 2) := doubleRoutes% "15139:;14960:1;15024:1;15084:1;15140:;15141:;1\
    5142:;15143:;13713:0;13593:0;13829:0;13717:10;13597:10;13833:10;13917:0;13981:0;14043:0;14229:\
    0;14127:0;14327:0;14421:0;14597:0;14511:0;14679:0;14757:0;14831:0;14901:0;14601:10;14515:10;14\
    683:10;14233:10;14131:10;14331:10;14425:10;14761:10;14835:10;14905:10;15030:0;14967:0;15089:0;\
    15144:;15033:10;14971:10;15091:10;15145:;15146:;15147:;15148:;15149:;15150:;15151:;15152:;1515\
    3:;15154:;15155:;15156:;15157:;15158:;15159:;15160:;15161:;15162:;15163:;15164:;15165:;15166:;\
    15167:;15168:;15169:;15170:;15171:;15172:;15173:;15174:;15175:;15176:;15177:;15178:;15179:;151\
    80:;15181:;15182:;15183:;15184:;15185:;15186:;15187:;15188:;15189:;15190:;15191:;15192:"
/-- The recorded number of reversed routes for row 247. -/
def RouteRow247Reversals : ℕ := 16492674416398

/-- The route validity condition for a column of row 247. -/
abbrev RouteRow247Check (j : Fin 92) : Prop :=
  let route := (RouteRow247[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow247Reversals j.val == 1)
    (247, 247 + j.val) = true

theorem RouteRow247OK : ∀ j : Fin 92, RouteRow247Check j :=
  Scan346350.checkRow (w := 92) RouteRow247 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow247Reversals j == 1)
    (247, 247 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 252. -/
def RouteRow252 : Array (Route 2) := doubleRoutes% "15193:;15194:;15195:;13718:0;13598:0;13834:0;1\
    3718:10;13598:10;13834:10;13918:0;13982:0;14044:0;14234:0;14132:0;14332:0;14426:0;14602:0;1451\
    6:0;14684:0;14762:0;14836:0;14906:0;14602:10;14516:10;14684:10;14234:10;14132:10;14332:10;1442\
    6:10;14762:10;14836:10;14906:10;15034:0;14972:0;15092:0;15146:0;15034:10;14972:10;15092:10;151\
    46:10;15196:;15197:;15198:;15199:;15200:;15201:;15199:1;15200:1;15201:1;15202:;15203:;15204:;1\
    5205:;15206:;15207:;15208:;15209:;15210:;15211:;15212:;15213:;15214:;15215:;15216:;15210:1;152\
    11:1;15212:1;15206:1;15207:1;15208:1;15209:1;15213:1;15214:1;15215:1;15216:1;15217:;15218:;152\
    19:;15220:;15217:1;15218:1;15219:1;15220:1;15221:;15222:;15223:;15224:"
/-- The recorded number of reversed routes for row 252. -/
def RouteRow252Reversals : ℕ := 1099511627768

/-- The route validity condition for a column of row 252. -/
abbrev RouteRow252Check (j : Fin 87) : Prop :=
  let route := (RouteRow252[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow252Reversals j.val == 1)
    (252, 252 + j.val) = true

theorem RouteRow252OK : ∀ j : Fin 87, RouteRow252Check j :=
  Scan346350.checkRow (w := 87) RouteRow252 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow252Reversals j == 1)
    (252, 252 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 253. -/
def RouteRow253 : Array (Route 2) := doubleRoutes% "15225:;15226:;13719:0;13599:0;13835:0;1371\
    9:10;13599:10;13835:10;13919:0;13983:0;14045:0;14235:0;14133:0;14333:0;14427:0;14603:0;145\
    17:0;14685:0;14763:0;14837:0;14907:0;14603:10;14517:10;14685:10;14235:10;14133:10;14333:10\
    \x3b14427:10;14763:10;14837:10;14907:10;15035:0;14973:0;15093:0;15147:0;15035:10;14973:10;\
    15093:10;15147:10;15197:0;15227:;15228:;15229:;15230:;15231:;15229:1;15230:1;15231:1;15232\
    :;15233:;15234:;15235:;15236:;15237:;15238:;15239:;15240:;15241:;15242:;15243:;15244:;1524\
    5:;15246:;15240:1;15241:1;15242:1;15236:1;15237:1;15238:1;15239:1;15243:1;15244:1;15245:1;\
    15246:1;15247:;15248:;15249:;15250:;15247:1;15248:1;15249:1;15250:1;15251:;15252:;15253:;1\
    5254:"
/-- The recorded number of reversed routes for row 253. -/
def RouteRow253Reversals : ℕ := 1099511627772

/-- The route validity condition for a column of row 253. -/
abbrev RouteRow253Check (j : Fin 86) : Prop :=
  let route := (RouteRow253[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow253Reversals j.val == 1)
    (253, 253 + j.val) = true

theorem RouteRow253OK : ∀ j : Fin 86, RouteRow253Check j :=
  Scan346350.checkRow (w := 86) RouteRow253 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow253Reversals j == 1)
    (253, 253 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 254. -/
def RouteRow254 : Array (Route 2) := doubleRoutes% "15255:;13720:0;13600:0;13836:0;13720:10;13\
    600:10;13836:10;13920:0;13984:0;14046:0;14236:0;14134:0;14334:0;14428:0;14604:0;14518:0;14\
    686:0;14764:0;14838:0;14908:0;14604:10;14518:10;14686:10;14236:10;14134:10;14334:10;14428:\
    10;14764:10;14838:10;14908:10;15036:0;14974:0;15094:0;15148:0;15036:10;14974:10;15094:10;1\
    5148:10;15198:0;15228:0;15256:;15257:;15258:;15259:;15257:1;15258:1;15259:1;15260:;15261:;\
    15262:;15263:;15264:;15265:;15266:;15267:;15268:;15269:;15270:;15271:;15272:;15273:;15274:\
    \x3b15268:1;15269:1;15270:1;15264:1;15265:1;15266:1;15267:1;15271:1;15272:1;15273:1;15274:\
    1;15275:;15276:;15277:;15278:;15275:1;15276:1;15277:1;15278:1;15279:;15280:;15281:;15282:"
/-- The recorded number of reversed routes for row 254. -/
def RouteRow254Reversals : ℕ := 1099511627774

/-- The route validity condition for a column of row 254. -/
abbrev RouteRow254Check (j : Fin 85) : Prop :=
  let route := (RouteRow254[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow254Reversals j.val == 1)
    (254, 254 + j.val) = true

theorem RouteRow254OK : ∀ j : Fin 85, RouteRow254Check j :=
  Scan346350.checkRow (w := 85) RouteRow254 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow254Reversals j == 1)
    (254, 254 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block346
end

section
namespace EN.Certificate.ReplayFlagActions.Block346


open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The flag-action routes for row index 295. -/
def RouteRow295 : Array (Route 2) := doubleRoutes% "15283:;15284:;15285:;15286:;15287:;15288:;1528\
    9:;15290:;15291:;15292:;15293:;15294:;15295:;15296:;15297:;15298:;15299:;15300:;15301:;15302:;\
    15303:;15304:;15305:;15306:;15307:;15308:;15309:;15310:;15311:;15312:;15313:;15314:;15315:;153\
    16:;15317:;15318:;15319:;15320:;15321:;15322:;15323:;15324:;15325:;15326:"
/-- The recorded number of reversed routes for row 295. -/
def RouteRow295Reversals : ℕ := 0

/-- The route validity condition for a column of row 295. -/
abbrev RouteRow295Check (j : Fin 44) : Prop :=
  let route := (RouteRow295[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow295Reversals j.val == 1)
    (295, 295 + j.val) = true

theorem RouteRow295OK : ∀ j : Fin 44, RouteRow295Check j :=
  Scan346350.checkRow (w := 44) RouteRow295 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow295Reversals j == 1)
    (295, 295 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 297. -/
def RouteRow297 : Array (Route 2) := doubleRoutes% "15327:;15288:1;15288:10;15328:;15329:;1533\
    0:;15330:0;15331:;15332:;15332:0;15333:;15334:;15335:;15335:0;15336:;15337:;15338:;15338:0\
    \x3b15339:;15340:;15340:0;15341:;15342:;15342:0;15343:;15344:;15345:;15346:;15346:0;15347:\
    \x3b15348:;15348:0;15349:;15350:;15351:;15351:0;15352:;15353:;15354:;15355:;15355:0;15356:"
/-- The recorded number of reversed routes for row 297. -/
def RouteRow297Reversals : ℕ := 6

/-- The route validity condition for a column of row 297. -/
abbrev RouteRow297Check (j : Fin 42) : Prop :=
  let route := (RouteRow297[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow297Reversals j.val == 1)
    (297, 297 + j.val) = true

theorem RouteRow297OK : ∀ j : Fin 42, RouteRow297Check j :=
  Scan346350.checkRow (w := 42) RouteRow297 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow297Reversals j == 1)
    (297, 297 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 301. -/
def RouteRow301 : Array (Route 2) := doubleRoutes% "15357:;15358:;15358:0;15359:;15360:;15360:0;15\
    361:;15362:;15363:;15363:0;15364:;15365:;15366:;15366:0;15367:;15363:1;15363:10;15364:1;15360:\
    1;15360:10;15361:1;15362:1;15365:1;15366:1;15366:10;15367:1;15368:;15368:0;15369:;15370:;15368\
    :1;15368:10;15369:1;15370:1;15371:;15372:;15372:0;15373:"
/-- The recorded number of reversed routes for row 301. -/
def RouteRow301Reversals : ℕ := 0

/-- The route validity condition for a column of row 301. -/
abbrev RouteRow301Check (j : Fin 38) : Prop :=
  let route := (RouteRow301[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow301Reversals j.val == 1)
    (301, 301 + j.val) = true

theorem RouteRow301OK : ∀ j : Fin 38, RouteRow301Check j :=
  Scan346350.checkRow (w := 38) RouteRow301 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow301Reversals j == 1)
    (301, 301 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 302. -/
def RouteRow302 : Array (Route 2) := doubleRoutes% "15374:;15375:;15376:;15377:;15378:;15379:;1538\
    0:;15381:;15382:;15383:;15384:;15385:;15386:;15387:;15381:1;15382:1;15383:1;15377:1;15378:1;15\
    379:1;15380:1;15384:1;15385:1;15386:1;15387:1;15388:;15389:;15390:;15391:;15388:1;15389:1;1539\
    0:1;15391:1;15392:;15393:;15394:;15395:"
/-- The recorded number of reversed routes for row 302. -/
def RouteRow302Reversals : ℕ := 0

/-- The route validity condition for a column of row 302. -/
abbrev RouteRow302Check (j : Fin 37) : Prop :=
  let route := (RouteRow302[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow302Reversals j.val == 1)
    (302, 302 + j.val) = true

theorem RouteRow302OK : ∀ j : Fin 37, RouteRow302Check j :=
  Scan346350.checkRow (w := 37) RouteRow302 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow302Reversals j == 1)
    (302, 302 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block346
end

section
namespace EN.Certificate.ReplayFlagActions.Block346


open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The flag-action routes for row index 304. -/
def RouteRow304 : Array (Route 2) := doubleRoutes% "15396:;15397:;15397:0;15398:;15399:;15400:;154\
    00:0;15401:;15402:;15403:;15403:0;15404:;15400:1;15400:10;15401:1;15397:1;15397:10;15398:1;153\
    99:1;15402:1;15403:1;15403:10;15404:1;15405:;15405:0;15406:;15407:;15405:1;15405:10;15406:1;15\
    407:1;15408:;15409:;15409:0;15410:"
/-- The recorded number of reversed routes for row 304. -/
def RouteRow304Reversals : ℕ := 0

/-- The route validity condition for a column of row 304. -/
abbrev RouteRow304Check (j : Fin 35) : Prop :=
  let route := (RouteRow304[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow304Reversals j.val == 1)
    (304, 304 + j.val) = true

theorem RouteRow304OK : ∀ j : Fin 35, RouteRow304Check j :=
  Scan346350.checkRow (w := 35) RouteRow304 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow304Reversals j == 1)
    (304, 304 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 305. -/
def RouteRow305 : Array (Route 2) := doubleRoutes% "15411:;15412:;15413:;15414:;15415:;15416:;1541\
    7:;15418:;15419:;15420:;15421:;15422:;15423:;15424:;15425:;15426:;15427:;15428:;15429:;15430:;\
    15431:;15432:;15433:;15434:;15435:;15436:;15437:;15438:;15439:;15440:;15441:;15442:;15443:;154\
    44:"
/-- The recorded number of reversed routes for row 305. -/
def RouteRow305Reversals : ℕ := 0

/-- The route validity condition for a column of row 305. -/
abbrev RouteRow305Check (j : Fin 34) : Prop :=
  let route := (RouteRow305[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow305Reversals j.val == 1)
    (305, 305 + j.val) = true

theorem RouteRow305OK : ∀ j : Fin 34, RouteRow305Check j :=
  Scan346350.checkRow (w := 34) RouteRow305 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow305Reversals j == 1)
    (305, 305 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 307. -/
def RouteRow307 : Array (Route 2) := doubleRoutes% "15445:;15446:;15447:;15447:0;15448:;15449:;154\
    50:;15450:0;15451:;15452:;15452:0;15453:;15427:1;15427:10;15454:;15455:;15456:;15457:;15457:0;\
    15458:;15459:;15459:0;15460:;15461:;15462:;15462:0;15463:;15464:;15465:;15466:;15466:0;15467:"
/-- The recorded number of reversed routes for row 307. -/
def RouteRow307Reversals : ℕ := 12288

/-- The route validity condition for a column of row 307. -/
abbrev RouteRow307Check (j : Fin 32) : Prop :=
  let route := (RouteRow307[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow307Reversals j.val == 1)
    (307, 307 + j.val) = true

theorem RouteRow307OK : ∀ j : Fin 32, RouteRow307Check j :=
  Scan346350.checkRow (w := 32) RouteRow307 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow307Reversals j == 1)
    (307, 307 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 308. -/
def RouteRow308 : Array (Route 2) := doubleRoutes% "15468:;15469:;15469:0;15470:;15471:;15472:\
    \x3b15472:0;15473:;15474:;15474:0;15475:;15428:1;15428:10;15455:1;15476:;15477:;15478:;154\
    78:0;15479:;15480:;15480:0;15481:;15482:;15483:;15483:0;15484:;15485:;15486:;15487:;15487:\
    0;15488:"
/-- The recorded number of reversed routes for row 308. -/
def RouteRow308Reversals : ℕ := 14336

/-- The route validity condition for a column of row 308. -/
abbrev RouteRow308Check (j : Fin 31) : Prop :=
  let route := (RouteRow308[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow308Reversals j.val == 1)
    (308, 308 + j.val) = true

theorem RouteRow308OK : ∀ j : Fin 31, RouteRow308Check j :=
  Scan346350.checkRow (w := 31) RouteRow308 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow308Reversals j == 1)
    (308, 308 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block346
end

section
namespace EN.Certificate.ReplayFlagActions.Block346


open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The flag-action routes for row index 309. -/
def RouteRow309 : Array (Route 2) := doubleRoutes% "15489:;15490:;15491:;15492:;15493:;15494:;1549\
    5:;15496:;15497:;15498:;15422:1;15423:10;15452:1;15474:1;15499:;15500:;15501:;15502:;15503:;15\
    504:;15505:;15506:;15507:;15508:;15509:;15510:;15511:;15512:;15513:;15514:"
/-- The recorded number of reversed routes for row 309. -/
def RouteRow309Reversals : ℕ := 15360

/-- The route validity condition for a column of row 309. -/
abbrev RouteRow309Check (j : Fin 30) : Prop :=
  let route := (RouteRow309[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow309Reversals j.val == 1)
    (309, 309 + j.val) = true

theorem RouteRow309OK : ∀ j : Fin 30, RouteRow309Check j :=
  Scan346350.checkRow (w := 30) RouteRow309 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow309Reversals j == 1)
    (309, 309 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 311. -/
def RouteRow311 : Array (Route 2) := doubleRoutes% "15515:;15516:;15517:;15517:0;15518:;15498:1;15\
    498:10;15519:;15424:1;15424:10;15453:1;15475:1;15520:;15521:;15521:0;15522:;15523:;15523:0;155\
    24:;15525:;15526:;15526:0;15527:;15528:;15529:;15530:;15530:0;15531:"
/-- The recorded number of reversed routes for row 311. -/
def RouteRow311Reversals : ℕ := 3936

/-- The route validity condition for a column of row 311. -/
abbrev RouteRow311Check (j : Fin 28) : Prop :=
  let route := (RouteRow311[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow311Reversals j.val == 1)
    (311, 311 + j.val) = true

theorem RouteRow311OK : ∀ j : Fin 28, RouteRow311Check j :=
  Scan346350.checkRow (w := 28) RouteRow311 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow311Reversals j == 1)
    (311, 311 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 312. -/
def RouteRow312 : Array (Route 2) := doubleRoutes% "15532:;15533:;15533:0;15534:;15499:1;15499:10;\
    15520:1;15429:1;15429:10;15456:1;15477:1;15535:;15536:;15536:0;15537:;15538:;15538:0;15539:;15\
    540:;15541:;15541:0;15542:;15543:;15544:;15545:;15545:0;15546:"
/-- The recorded number of reversed routes for row 312. -/
def RouteRow312Reversals : ℕ := 2032

/-- The route validity condition for a column of row 312. -/
abbrev RouteRow312Check (j : Fin 27) : Prop :=
  let route := (RouteRow312[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow312Reversals j.val == 1)
    (312, 312 + j.val) = true

theorem RouteRow312OK : ∀ j : Fin 27, RouteRow312Check j :=
  Scan346350.checkRow (w := 27) RouteRow312 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow312Reversals j == 1)
    (312, 312 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 313. -/
def RouteRow313 : Array (Route 2) := doubleRoutes% "15547:;15548:;15549:;15500:1;15501:10;15521:1;\
    15430:1;15431:10;15457:1;15478:1;15536:1;15550:;15551:;15552:;15553:;15554:;15555:;15556:;1555\
    7:;15558:;15559:;15560:;15561:;15562:;15563:;15564:"
/-- The recorded number of reversed routes for row 313. -/
def RouteRow313Reversals : ℕ := 2040

/-- The route validity condition for a column of row 313. -/
abbrev RouteRow313Check (j : Fin 26) : Prop :=
  let route := (RouteRow313[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow313Reversals j.val == 1)
    (313, 313 + j.val) = true

theorem RouteRow313OK : ∀ j : Fin 26, RouteRow313Check j :=
  Scan346350.checkRow (w := 26) RouteRow313 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow313Reversals j == 1)
    (313, 313 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block346
end

section
namespace EN.Certificate.ReplayFlagActions.Block346


open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The flag-action routes for row index 315. -/
def RouteRow315 : Array (Route 2) := doubleRoutes% "15565:;15502:1;15502:10;15522:1;15432:1;15\
    432:10;15458:1;15479:1;15537:1;15552:1;15552:10;15566:;15567:;15567:0;15568:;15569:;15570:\
    \x3b15570:0;15571:;15572:;15573:;15574:;15574:0;15575:"
/-- The recorded number of reversed routes for row 315. -/
def RouteRow315Reversals : ℕ := 2046

/-- The route validity condition for a column of row 315. -/
abbrev RouteRow315Check (j : Fin 24) : Prop :=
  let route := (RouteRow315[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow315Reversals j.val == 1)
    (315, 315 + j.val) = true

theorem RouteRow315OK : ∀ j : Fin 24, RouteRow315Check j :=
  Scan346350.checkRow (w := 24) RouteRow315 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow315Reversals j == 1)
    (315, 315 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 327. -/
def RouteRow327 : Array (Route 2) := doubleRoutes% "15576:;15577:;15578:;15579:;15580:;15581:;1558\
    2:;15583:;15584:;15585:;15586:;15587:"
/-- The recorded number of reversed routes for row 327. -/
def RouteRow327Reversals : ℕ := 0

/-- The route validity condition for a column of row 327. -/
abbrev RouteRow327Check (j : Fin 12) : Prop :=
  let route := (RouteRow327[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow327Reversals j.val == 1)
    (327, 327 + j.val) = true

theorem RouteRow327OK : ∀ j : Fin 12, RouteRow327Check j :=
  Scan346350.checkRow (w := 12) RouteRow327 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow327Reversals j == 1)
    (327, 327 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 329. -/
def RouteRow329 : Array (Route 2) := doubleRoutes% "15588:;15589:;15582:1;15582:10;15590:;15591:;1\
    5592:;15593:;15593:0;15594:"
/-- The recorded number of reversed routes for row 329. -/
def RouteRow329Reversals : ℕ := 12

/-- The route validity condition for a column of row 329. -/
abbrev RouteRow329Check (j : Fin 10) : Prop :=
  let route := (RouteRow329[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow329Reversals j.val == 1)
    (329, 329 + j.val) = true

theorem RouteRow329OK : ∀ j : Fin 10, RouteRow329Check j :=
  Scan346350.checkRow (w := 10) RouteRow329 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow329Reversals j == 1)
    (329, 329 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




/-- The flag-action routes for row index 330. -/
def RouteRow330 : Array (Route 2) := doubleRoutes% "15595:;15583:1;15583:10;15591:1;15596:;15597:;\
    15598:;15598:0;15599:"
/-- The recorded number of reversed routes for row 330. -/
def RouteRow330Reversals : ℕ := 14

/-- The route validity condition for a column of row 330. -/
abbrev RouteRow330Check (j : Fin 9) : Prop :=
  let route := (RouteRow330[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow330Reversals j.val == 1)
    (330, 330 + j.val) = true

theorem RouteRow330OK : ∀ j : Fin 9, RouteRow330Check j :=
  Scan346350.checkRow (w := 9) RouteRow330 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow330Reversals j == 1)
    (330, 330 + j)) (by decide +kernel) (by
      simp only [numericPackedEitherRouteOK, numericPackedRouteOK, coordinateLookup_eq]
      decide +kernel)




end EN.Certificate.ReplayFlagActions.Block346
end
end
end

/- EN.Certificate.ReplayFlagActions.Block346.Routes335 -/
section
section
namespace EN.Certificate.ReplayFlagActions.Block346


open EN.Certificate.ReplayGluingRows.Block346 VerifiedFlagAction

/-- The flag-action routes for row index 335. -/
def RouteRow335 : Array (Route 2) := doubleRoutes% "15600:;15601:;15601:0;15602:"
/-- The recorded number of reversed routes for row 335. -/
def RouteRow335Reversals : ℕ := 0

/-- The route validity condition for a column of row 335. -/
abbrev RouteRow335Check (j : Fin 4) : Prop :=
  let route := (RouteRow335[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow335Reversals j.val == 1)
    (335, 335 + j.val) = true

theorem RouteRow335OK : ∀ j : Fin 4, RouteRow335Check j :=
  Scan346350.checkRow (w := 4) RouteRow335 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow335Reversals j == 1)
    (335, 335 + j)) (by decide +kernel) (by decide +kernel)




/-- The flag-action routes for row index 336. -/
def RouteRow336 : Array (Route 2) := doubleRoutes% "15603:;15604:;15605:"
/-- The recorded number of reversed routes for row 336. -/
def RouteRow336Reversals : ℕ := 0

/-- The route validity condition for a column of row 336. -/
abbrev RouteRow336Check (j : Fin 3) : Prop :=
  let route := (RouteRow336[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow336Reversals j.val == 1)
    (336, 336 + j.val) = true

theorem RouteRow336OK : ∀ j : Fin 3, RouteRow336Check j :=
  Scan346350.checkRow (w := 3) RouteRow336 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow336Reversals j == 1)
    (336, 336 + j)) (by decide +kernel) (by decide +kernel)




/-- The flag-action routes for row index 338. -/
def RouteRow338 : Array (Route 2) := doubleRoutes% "15606:"
/-- The recorded number of reversed routes for row 338. -/
def RouteRow338Reversals : ℕ := 0

/-- The route validity condition for a column of row 338. -/
abbrev RouteRow338Check (j : Fin 1) : Prop :=
  let route := (RouteRow338[j.val]?).getD default
  numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
    (packedImage 1 RouteRow338Reversals j.val == 1)
    (338, 338 + j.val) = true

theorem RouteRow338OK : ∀ j : Fin 1, RouteRow338Check j :=
  Scan346350.checkRow (w := 1) RouteRow338 (fun j route =>
    numericPackedEitherRouteOK 339 9 32 packedImages numericPages fallbackCoordinates route
      (packedImage 1 RouteRow338Reversals j == 1)
    (338, 338 + j)) (by decide +kernel) (by decide +kernel)




end EN.Certificate.ReplayFlagActions.Block346
end
end

/- EN.Certificate.ReplayFlagActions.Block346.Templates.Part0012 -/
section
namespace EN.Certificate.ReplayFlagActions.Block346.Templates.Part0012


open EN.Certificate.ReplayGluingRows.Block346

/-- The checked flag adjacency template for flag position 384. -/
def template384 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 215).val]
  right := block.flags[(blockIndex 316).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [945614, 1994190], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 385. -/
def template385 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 215).val]
  right := block.flags[(blockIndex 327).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [945646, 1994222], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 386. -/
def template386 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 224).val]
  right := block.flags[(blockIndex 224).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [813566, 1862142], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 387. -/
def template387 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 224).val]
  right := block.flags[(blockIndex 234).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [814558, 1863134], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 388. -/
def template388 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 224).val]
  right := block.flags[(blockIndex 244).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [814590, 1863166], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 389. -/
def template389 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 224).val]
  right := block.flags[(blockIndex 264).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [928254, 1976830], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 390. -/
def template390 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 224).val]
  right := block.flags[(blockIndex 274).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [929246, 1977822], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 391. -/
def template391 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 224).val]
  right := block.flags[(blockIndex 284).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [929278, 1977854], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 392. -/
def template392 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 224).val]
  right := block.flags[(blockIndex 295).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [944606, 1993182], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 393. -/
def template393 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 224).val]
  right := block.flags[(blockIndex 305).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [944638, 1993214], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 394. -/
def template394 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 224).val]
  right := block.flags[(blockIndex 316).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [945630, 1994206], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 395. -/
def template395 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 224).val]
  right := block.flags[(blockIndex 327).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [945662, 1994238], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 396. -/
def template396 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 244).val]
  right := block.flags[(blockIndex 244).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [815102, 1863678], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 397. -/
def template397 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 244).val]
  right := block.flags[(blockIndex 284).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [929790, 1978366], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 398. -/
def template398 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 244).val]
  right := block.flags[(blockIndex 295).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [945118, 1993694], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 399. -/
def template399 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 244).val]
  right := block.flags[(blockIndex 305).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [945150, 1993726], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 400. -/
def template400 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 244).val]
  right := block.flags[(blockIndex 316).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [946142, 1994718], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 401. -/
def template401 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 244).val]
  right := block.flags[(blockIndex 327).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [946174, 1994750], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 402. -/
def template402 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 295).val]
  right := block.flags[(blockIndex 295).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1010126, 2058702], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 403. -/
def template403 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 295).val]
  right := block.flags[(blockIndex 305).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1010158, 2058734], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 404. -/
def template404 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 295).val]
  right := block.flags[(blockIndex 316).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1011150, 2059726], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 405. -/
def template405 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 295).val]
  right := block.flags[(blockIndex 327).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1011182, 2059758], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 406. -/
def template406 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 305).val]
  right := block.flags[(blockIndex 305).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1010174, 2058750], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 407. -/
def template407 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 305).val]
  right := block.flags[(blockIndex 316).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1011166, 2059742], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 408. -/
def template408 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 305).val]
  right := block.flags[(blockIndex 327).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1011198, 2059774], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 409. -/
def template409 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 327).val]
  right := block.flags[(blockIndex 327).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1011710, 2060286], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block346.Templates.Part0012
end
