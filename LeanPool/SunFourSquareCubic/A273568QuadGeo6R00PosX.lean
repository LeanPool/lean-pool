/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R00Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R00Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R00.PosX
/-- Packed bitset 0 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask0 : Nat := sunMask% [
  "8f9f8f9f9b9fafcf9fffccef9f9d9fff98afffffff8ffe8fafffcfaf8a9fff888f9fffdf8fc8af8f8a8f9f",
  "d9ff9fb9ffcfcccfdfffdf8f88afaf888f8fd88f9f9f9f8fc89f8ff8ef9f9b9fdfa88fffffff8f8c8f9f9f",
  "9fafbc9fcf88cfafafef8f988f9f888g13/cfcccfcfefcf8f88ag15/aabfffc89fffffffff999fff889g15",
  "/8f9fffccdfffc99fff8fffff889fff889fff88ffffb9dfffccdfffecdfff8c9ffff89f8f9a8f8fe88f8fc",
  "89fbfbeffbf999g13/cf8c8fffffffffccdf8f888f8f8fcf9ff99f8f888f8f8aff9fb9dfdfdddfdffccf8f",
  "888f8f9a8faffabf8ff89faffabf9ff9ff9ff99fdff89fffffffaffc9fcfffdfffffff8ff89fffffdf9ffa",
  "9f8ff89f8ff8ffffffffcffcdfffffff8ff89f8ff89fffbfafffaaafffeabfffbfffffbfbfffaabg11/aff",
  "fafafffaebfffffbfffafffffeaafffaaafffabfffffbffffeeeffffeefffaebfffefaf8f988f8f888f8fc",
  "89f8f88ef9f999fdfacag13/8faf8fefccdf8fc8ffaf8fcfcfcdcf9fb99fffffffbfb9dfcfcfefcfeddfcf",
  "8c8f8f8caf9f9a9fcf8abfcfca9f8f8fff9f9bdg19/bfbf9faf8f9f8f8a9fcfcfdf8f8adfff8a9fcfceff9",
  "fbfffefeeffcfeeffaf9b9f8f8a9g121/8fb8cf8f888f8fc89f8f88efbf99dfff888fffffffaf8c8f9fdf9",
  "fffa89f8f888f9f8fcf8f888f8fca8f8f88ff9fb9dfcfcccfcfecef8f888fffffff8f988f8f88ffbfd9fff",
  "f98ef9f999fdf889fffffff8f8c8f8fff9faf8a9faf888fefcfcfcfcccf8f88ff8f88ff9fb9dfcfdecffff",
  "fff8f88af8ff88fffdcdf8f8fbf8fc89f8f88ff9f999fdf889fffffff8f8cdf8f9f9faf8a9f8fc89ffffff",
  "f8f989faf8c9fcf88ff9fb9dfcfccffcfecdf8f8c9fcfcedg123/d89fffcfdfffccdfff88ffff999ffff8d",
  "g15/8fffff889fff889fff8fdfffbabfff889fffd8fffff9dfffccdfffecdfff889fff889g13/9fd9ff9f9",
  "9ff9ff99fdf999fffffff9fdd9fbf9f9fbf999fffffff9f9fdf9fb99fbf999f9ff9ffbfbbffffdddffffff",
  "fdf999fdffdff8f9c9fcf9c9fafeebfbfaeff9f9d9fdf8c9fffffff8f8c9f8f8f9faf8d9f8f8e9f8f8fdf9",
  "f8f9fcfccdf8f8dff9fbddfffccdfffffff8f9c9f8f8c9feffbafdff99fdfffdfcff9ffdff99fdffb8g11/",
  "9fefff8feff99fcff9afefffefcff9cfeffbafcffdffdff9ffcffdcfeffdcfffffffcff98f9fbf8f9faf8f",
  "dfff9f9fafefbfbfbg13/9faf8f9fff8fbfaf9fdfafaf9fafcf9fafff9faf8f9fafffdfbfdfdfefffffefe",
  "fffffffffaf8fefffefcfcecfcfcfdfefccefffdddg13/dfecffcfcfcfefecdfdfddffcfcfcfcfccffdfcc",
  "dfdfccffdffddfcfcccfcfeecfcfccffcfccdf8ffc9f8f8c9fcfcc9fafaeffffbfbfdf8c9fffffff8f8edf",
  "af8f9faf8c9f8f8c9f8f8fff8f8f9fafac9f8f8cff9fbddfcffcffcfecdfaf8cff8f8cbf8fb9ff8f88ffaf",
  "c8ff8f88ffbfbbffdf89ffffffff8f8cff8f8fffaf98ff8f8effafafffaf88ff9f99ff8f88ffbff9ffcfcc",
  "ffcffcff9f9dffefaafffffa8f9ff88f9ff99fffffffbffbffdff88fffffff8ffc8f8fff8fbff99f8ff88f",
  "afffef8ff88fcff88f8ff8ffbff9dfdffddfcffccfcfff8ffff88ffffbbfffbbbg15/bbg16/bfbfffbfbff",
  "fbbffffbbbfffbfffffbbbfffbbffffbbg22/bbbfffbbbfbfbeaf8f888f9fca9f9fa8ff9f999fdf888ffff",
  "fff8f8c8f8f9fffef8a9fffffff8f8fcfffffff8f888f8fa8ffffffffcfcedfffffffcfcccfafffaf8fb8c",
  "f8f98cf8fc8df8f88ff9f99dfdf88cfffffff8f8fcf8fafcfaf8adf8f88cf8f8fcf8f88cf8f98cfff8aff9",
  "ff9dfffeeefcfecefaf88cf9f9fdf8f988fefaaafaffabf9f9dffffbbbfff888g13/8f8f8faf8a9f8f889f",
  "8f8fff8f8a8f8f889f9f99ffffffffcfcccfcfeccf8f8faf8f889f9f9dffffffff9fcd9fffffff9f9d9g13",
  "/9f8d8f9f8f8fbf8f9f9f9d8fdfcfcf9fcd8fffcfcfffcdff9fbfdfdfcdcfffffff9f9d9f9f8dcf8ff8cf8",
  "ff88f8ffaff9fffef9ff9ffdff88g13/cfffefaffa9fcffccf8fffcf8ffcaf8ff89f9ff9ff9ffddfcffccf",
  "cffcdf8ff88f8ff8ffffffff8f8fff8fcf9faf8fef9f9f9fdf8f8fffffff8f8f8fafcfcfefcfff8fcf8fcf",
  "cfcfefffef9f8f8f9f9fff9fbfdfcfcfcfcfefdfaf8fafffffff9fd88fafeaeffffabf8ff8efffd9bfdffa",
  "8fffffff8fcc8fffffffeffcdfffcc8f8fcfcf8fc88f9fcfaf8fc8fffff9dfcfcdcfffffff8fc88f8fea8f"]

/-- Packed bitset 1 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask1 : Nat := sunMask% [
  "8f9f8f9f9b9f8fcf9fffccef9f999fff98afffffff8ffe8f8fff8faf8a9fff888f9fffdf8f88af8f8a8f9f",
  "99ff9fb9ffcfcccfdfffdf8f88af8f888f8f988f9f9f9f8fc89f8ff8ef9f9b9fdf888fffffff8f8c8f9f9f",
  "9fafb89f8f888fafafef8f988f9f888g13/cfcccfcfefcf8f88ag15/aabfffc89fffffffff999fff889g15",
  "/8f9fffccdfff899fff8fffff889fff889fff88ffffb9dfffccdfffecdfff889ffff89f8f9a8f8f888f8fc",
  "89fbfbaff9f999g13/8f8c8fffffffffccdf8f888f8f8fcf9ff99f8f888f8f8aff9fb9dfdfdddfdffccf8f",
  "888f8f9a8faffabf8ff89faffabf9ff9ff9ff99fdff89fffffff8ffc9fcfffdfffffff8ff89fffffdf9ffa",
  "9f8ff89f8ff8ffffffffcffcdfffffff8ff89f8ff89fffbfafffaaafffeabfffbfffffbbbfffaabg11/aff",
  "fafafffaabfffffbfffafffffaaafffaaafffabfffffbffffeeeffffeefffaabfffafaf8f988f8f888f8fc",
  "89f8f88ef9f999fdf88ag13/8faf8fefccdf8f88ff8f8fcfcfcdcf9fb99fffffff9fb9dfcfcfefcfeddf8f",
  "888f8f88af9f9a9f8f8abf8fca9f8f8fff9f9b9g19/9fbf9faf8f9f8f8a9fcfcfdf8f8a9fff8a9fcfceff9",
  "fbbffefeeffcfeeff8f9b9f8f8a9g121/8f988f8f888f8fc89f8f88ef9f999fff888fffffff8f8c8f9f9f9",
  "fffa89f8f888f9f8fcf8f888f8f8a8f8f88ff9fb9dfcfcccfcfecef8f888fffffff8f988f8f88ff9fd9fff",
  "f98ef9f999fdf889fffffff8f8c8f8fff9faf8a9f8f888fcfcfcfcfcccf8f88ff8f88ff9fb9dfcfdecffff",
  "fff8f88af8ff88fffdcdf8f8fbf8fc89f8f88ff9f999fdf889fffffff8f8c9f8f9f9faf8a9f8f889ffffff",
  "f8f989f8f889f8f88ff9fb9dfcfccffcfecdf8f889fcfcedg123/989fffcfdfffccdfff88ffff999ffff89",
  "g15/8fffff889fff889fff8fdfffbabfff889fff98ffffb9dfffccdfffecdfff889fff889g13/9fd9ff9f9",
  "9ff9ff99fdf999fffffff9f9d9f9f9f9fbf999fffffff9f9fdf9fb99f9f999f9ff9ffbfbbffdfdddffffff",
  "f9f999fdffdff8f9c9f8f9c9fafeebfbfaeff9f9d9fdf8c9fffffff8f8c9f8f8f9faf8d9f8f8e9f8f8fdf9",
  "f8f9fcfccdf8f8dff9fbddfffccdfffffff8f9c9f8f8c9feffbafdff99fdfff9fcff9ffdff99fdffb8g11/",
  "9fcfff8feff99fcff9afefffefcff98feffbafcffdffdff9ffcffdcfcffdcfffffffcff98f9fbf8f9faf8f",
  "9fff9f9fafefbfbfbg13/9faf8f9fff8fbfaf9f9fafaf9fafcf9fafff9faf8f9fafff9fbfdfdfefffffefe",
  "fffffffffaf8fefffefcfcecfcfcfdfcfccefffdddg13/dfccffcfcfcfefecdfdfddffcfcfcfcfccffdfcc",
  "dfdfccffdffddfcfcccfcfeecfcfccffcfccdf8ffc9f8f8c9f8fcc9fafaeffffbfbfdf8c9fffffff8f8e9f",
  "8f8f9faf8c9f8f8c9f8f8fff8f8f9f8fac9f8f8cff9fbddfcffcffcfecdf8f8cff8f8cbf8f99ff8f88ff8f",
  "c8ff8f88ffbfbbffdf89ffffffff8f8cff8f8fffaf98ff8f8affafafff8f88ff9f99ff8f88ff9ff9ffcfcc",
  "ffcffcff9f99ffafaafffffa8f9ff88f9ff99fffffffbffbffdff88fffffff8ffc8f8fff8fbff99f8ff88f",
  "afffef8ff88f8ff88f8ff8ff9ff9dfdffddfcffccf8fff8ffff88ffffbbfffbbbfffffffffbbffffbbg16/",
  "bfbfffbfbfffbbbfffbbbfffbfffffbbbfffbbffffbbg22/bbbfffbbbfbfbaaf8f888f9fca9f9f88ff9f99",
  "9fdf888fffffff8f8c8f8f9fffaf8a9fffffff8f8fcfffffff8f888f8fa8ffffffffcfcedfffffffcfcccf",
  "afffaf8f98cf8f98cf8fc8df8f88ff9f99dfdf88cfffffff8f8fcf8fafcfaf8adf8f88cf8f8fcf8f88cf8f",
  "98cfff8aff9fb9dfffeeefcfecef8f88cf9f9fdf8f988fafaaafaffabf9f99ffbfbbbfff888g13/8f8f8fa",
  "f8a9f8f889f8f8fff8f8a8f8f889f9f99ffffffffcfcccfcfeccf8f8faf8f889f9f9dffffffff9fcd9ffff",
  "fff9f9d9g13/9f8d8f9f8f8fbf8f9f9f9d8fdfcfcf9f8d8fdfcfcfffcdff9fbfdfdfcdcfffffff9f9d9f9f",
  "8d8f8ff88f8ff88f8ffaff9fffef9ff9ffdff88g13/cfffefaffa9fcffccf8fffcf8ff8af8ff89f9ff9ff9",
  "ff9dfcffccfcffcdf8ff88f8ff8ffffffff8f8fff8fcf9f8f8fef9f9f9fdf8f8fffffff8f8f8f8f8f8fefc",
  "fff8f8f8fcfcfcfefffef9f8f8f9f9fff9fbfdfcfcfcfcfefdf8f8fafffffff9fd88fafeaaffffabf8ff8e",
  "fffd9bfdffa8fffffff8fcc8fffffffeffcdfffc88f8fcfcf8fc88f9fcfaf8fc8fffff9dfcfcdcfffffff8",
  "fc88f8fea8f"]

/-- Packed bitset 2 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask2 : Nat := sunMask% [
  "44212cc820a36f2c2951f3316422a0g12/593b714ff222fffffff0382f4f316162322241a029e020f0517f",
  "3dffffff652020432060ffffff140f2f000fff1f0f2f15ff3f302faf008fefffffff555f7f8f0f2fffffff",
  "0f1f2f664f6f2e3f2ff32fffff0f2f511f3f21ff6f262f2f220fffffffff223f2fa332a26f7f7e33f3b32f",
  "3f2222bf2affffff333b732f3262ffffff22323332f26332322223322f6332227333bb2f33632732222236",
  "72g12/8250a0fff868b3f331a212a482df22ffffff93f97f8f9022ffffff86903f8ad8eda23a22af102fe2",
  "1020ff333fb2f161a7342087106fffffffff89a80f00a01f59391ff3313ff6200f8ff0g12/0f8022g12/0f",
  "08612f32230f0029ff00205f11396f0161af21a08f98f8ffffff9f11759f11b59f1b3fdffbbdbf93359fdf",
  "3fffffff9f19759f1137g12/dff575bf33379f11bdff1137df113fbf1175bf3135ff1575ffffff51412110",
  "00a11f2f2911ff35b0022110cf61fffffff119711f0027ffffff10002112226f323f235f446d7444657351",
  "393f1161f42161f21061fffffff11531f004a0ff2c28f1f731f88eb8g13/11d71ff2422fffffff00431f60",
  "561fabeefff262ff00420ff1539f02561ff2f20f395f1ffffff222373262af32f2afb37f3f3ffffff22af7",
  "3ffffff3f3b7f2fa273ffffffaaaafb22667322327b23227b626f737733fbf223f3f6267322a67fffffff1",
  "bf931b9f9bd1ff9b939fb3139fb391dff31ffffff19fb711ff933ffffff1df9311bf9713bfbb319fbb979f",
  "9315dff7d3ff9f13df931g12/444f65811fed0f086bd9fff92402f100df61ffffff111df10f0463ffffff0",
  "0806f020061a332e3810169ef89e9d999fb6447652f20610a0161ffffff2045620f04e2fffd7911f7f122f",
  "662aaffeag12/1f0562ffffff000465ffffffaabeea014469f99dfd51957d2015f13535710b0462ffffff1",
  "001621010a05ff82839f3ffb8ceaa988fa8g12/7f44f6ffffffbfa8a9f200f536322211002970002051f13",
  "9f54565353f311200efffffff40f120f0f0a04ff82cd1fb316ff22840ff20ffffff51fbf15ff022ffffff4",
  "2f0f166f26362fa2663f22b60f02053f13968f16165f86062f46fffffff26236222a6e22f3f6a33f3f3222",
  "26222af72ffffff33bb7fafaaeafffffff2aa6f222263fefeee6766ff7733737333fbffffffff226262a2f",
  "2fffffff213a0ffffff0f48a811f331a88aa8808f30ffffff151f718f98fafffffff0002522f363ffffff5",
  "5557dffffff711f39f0f161ffffff060060ffffff88012f1d51bf0f482f19f33f280e2f088f2fffffff999",
  "9ff0f002fffffff88102f0a006ffa322f5900af6c203ffb333fa88dff2cf02f0a1f6g13/1100af1f09a811",
  "f3b130062f119f31ffffff91fb755f44f6ffffff1000219200613272f2110129700024f11139b005f1ffff",
  "ff139171ffffff22276ff004f02f2e6a99fff9200660f08fe0fffffff11d714f0466ffffff000461c206f5",
  "677666090469600f60ffffff60056126a662020460ffffff444564c444e4g12/64e66644df64ffffff75ff",
  "7d4f4466ffffff5555f566666f66766645c46f65646455d57deccded677464464664g126/44656c454fe44",
  "f4d6cddfffd644f6455ff75ffffff555d754f4576ffffff444565666765eefffe45456feccdfcddddff644",
  "5656c6d744645f4ffffff8809a0b818a08f0a2f9dfb33a80a688f8fffffffff9f19739ff9f3ffffffae2a2",
  "3ffffffbb3bf3ff6efffa2b62fb3bbbaa09f3ac2c208a086fffffff4c55744380f1ffffff51f33ff002f24",
  "08g15/4f8036fffffff8003f4f007162323a410039604830511939618171e42030g12/4f55744f5ce44f5c",
  "6efffffdffffffefdffcffffff7f7f775f5466ffffffcfdced4f5665effeee6f767f6f54655f577d6ff565",
  "6f74646f7666ffffff0fa12c0f20a44f6cef1ff73f2f222f0fefa4ffffff1f3d750f2326ffffff0f2025ff",
  "ffff2f32660f206d6f2024ff313dffadef2f302f0f216fffffff0801200ff0a00f28af93f3f1200320aaaf",
  "aaffffff1f5971ff1862ffffff001021020065333333210a296444f4511139202971ffffff8a8ce8ffffff",
  "0a412fffffff4f49281ff333abc2200acf20ffffff9bdbf94f4466ffffff0a40210a40ef2a72220bf12ffa",
  "62225b5139fa41692e64213b5171g126/262b26aeafbe0f882c9dfbbdbc8aac048f24ffffff151b7d0f092",
  "7g12/162865267a2647082df4082455193f262b672f2c2d262e66ffffff"]

/-- Packed bitset 3 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask3 : Nat := sunMask% [
  "4021204020a14f282951f331602220g12/5139714ff022fffffff0202f4f20616232224120296020f0513f",
  "39ffffff642020422060ffffff000f2f000fff0f0f2f11ff3f200f2f008f2fffffff555f7f0f0f2fffffff",
  "0f0f2f464f6f223f2ff32fffff0f2f511f3f20ff6f262f2f020fffffffff223f2f2232a26f7f6e33f3332f",
  "3f2222bf22ffffff333b732f3222ffffff22323322f26322322223322f62322273333b2f33632632222232",
  "72g12/8210a0fff82893f331a21220829f20ffffff93f97f8f1022ffffff82103f8a98e9a232228f102fe2",
  "1020ff333fa2f161a6302082106fffffffff89a80f00a01f19391ff3312ff2200f8ff0g12/0f0022g12/0f",
  "00612f32230f0029ff00205f11392f01612f20208f88f8ffffff9f11359f11b59f193f9ffbbdbf13359f9f",
  "3fffffff9f19759f1137g12/dff575bf33379f113dff1135df113fbf1175bf3135ff1175ffffff10012110",
  "00a11f0f2911ff31300221108f21fffffff119711f0023ffffff10002112006f323f235f446d7444655111",
  "393f0161f42021f20061fffffff11531f004a0ff0c28f1f731f88ea8g13/11d71ff0422fffffff00431f20",
  "461fabeafff262ff00420ff1539f00561ff2f20f31571ffffff2223732222f32f2a7b33f373ffffff22af7",
  "3ffffff3f3b7f2f2273ffffffaaaafb22227322327323227b622f7373337bf22373f6227322227fffffff1",
  "9f93199f9b91ff93919fb3139fb3119ff31ffffff19f9711ff933ffffff19f9311bf9713bfb3319f93979f",
  "9315dff7d3ff9713df931g12/444f65000fe10f086999fbf92002f1008f61ffffff1119710f0063ffffff0",
  "0006f020061223263010069ef88e9d999f96445652f2061020061ffffff0005600f04e0fffd7911f77120f",
  "660aaffeag12/0f0462ffffff000461ffffffaabeea010469f99df95115792005f1353571020460ffffff1",
  "001201000a01ff82811f3ffb88aa8988fa8g12/5f44f6ffffff9f88a9f200f132322211002970002051f13",
  "9f44565353f3112006fffffff40f120f0f0a04ff82851f3316ff22040ff20ffffff51f9f14ff022ffffff4",
  "0f0f162f26362f22263f22b60f02051f13960f16164f02042f06fffffff2223622222e22f2f6a33f3f3222",
  "26222af72ffffff333b7fafaaeafffffff2226f222263eefeee6766ff7333737333fbffffffff22622222f",
  "2fffffff00120ffffff0f082811f331a88aa8008f30ffffff111f718f88fafffffff0002122f263ffffff5",
  "5557dffffff511f39f0f161ffffff020060ffffff08012f1911bf0f082f19f33f28022f088f2fffffff999",
  "9ff0f002fffffff08002f0a006ffa322f09002f68003ffb333fa889ff2cf02f0a0f6g13/1000af1f082811",
  "f33130022f119f31ffffff11f9715f44f6ffffff1000211200613232f2110029700020f111393001f1ffff",
  "ff131171ffffff22276ff004f02f2e6a99fff9200660f08f60fffffff11d710f0462ffffff0004610204f1",
  "667666010469600f60ffffff200561262662020460ffffff4445644444e4g12/64466444cf64ffffff55fd",
  "754f4466ffffff55557566666f66766645446d64446455557deccded646464464464g126/444564444fe44",
  "f4d6cddfffd644f6455df75ffffff555d754f4576ffffff444565464565eefffe45456feccdfcddddff644",
  "5656465744645f4ffffff8809208808a08f082f99fb31a80a208f8fffffffff9f19719ff9f3ffffffaa2a2",
  "3ffffffbb3bf3ff6efffa2a22fb3b3ba809f1ac28208a086fffffff4445744000f1ffffff51f33ff002f04",
  "08g15/4f0032fffffff0003f4f0071623232410039600030511139600171642030g12/4f55644f54e44f5c",
  "6cfffffdffffffcfdffcffffff7f7f774f5466ffffffcfdced4f5465effeee6f767f6f54655f557d6ff565",
  "6f74646f7666ffffff0f21240f20a44f6c6f1ff3352f222f0faf24ffffff1f39750f2026ffffff0f2025ff",
  "ffff2f32260f202d6f2024ff313dffa9ed2f202f0f206fffffff0001200ff0a00f082f11f3f1200220aaaf",
  "aaffffff1f1971ff0022ffffff0000210200613333330100296444f4511139200171ffffff8a88e8ffffff",
  "0a412fffffff0f48281ff3312a42200acf20ffffff9bd9f94f4466ffffff0a40210a406f2a72220bf02ffa",
  "62225b5139fa41612e60211b5171g126/262b26aeafae0f082c9dfbbdac8aac048f24ffffff1519750f082",
  "7g12/060865263a2605082df4082455193f262b672f2825262a66ffffff"]

/-- Packed bitset 4 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask4 : Nat := sunMask% [
  "5527ffcf75ff6ffdfdd9fffdg18/59fffd4ff7fefffffff13dff6f37fd6277fff9bdfdffffff517fffffff",
  "ffedadfc676ffefffffff71ffff7g11/7g11/3bg10/75g17/7ffff75fffff3ffffbbg16/3ffffffbffff77",
  "fffffffff2f3fffef77feffffff3bg24/bg15/6a33ff3effff3a37ffbbbbff6b33fefbbbffbfbfffafbffe",
  "ee7ffeg15/5fcffffffb3f3fdffffffc7fffeffffffd3fdffcff7feffffffeff5g17/9ffeaf1fcffffffb3",
  "ffffbffdfce7g12/a9ffcf65fcbfffff9ff3g10/affcg12/9fb3g14/cf2bfdafffff9fb9fdff21fcff31ff",
  "ffbfffafeffceffffeg126/5f55ffffffff3fffff11g10/11g11/99dffff33ffffffff5131ffff33ff3f3f",
  "ffdfddff7555ff7373ff3f1fffffbdfff77g10/55g14/cg25/11ffdff3ffefffffff13ffdf60ffdfffffff",
  "fbffff00ffcfffffff33fffffaffcf7g250/45ffffc55fff4ffdfffdg10/11g10/111dff0f8fffffffff41",
  "a1ff13f3ffaf37ffffffffefd9ffd999ff755fffafefff6f6g10/9f5ffffc5fffffdfdf3f7fdfffffffbg1",
  "8/97g21/abfffffddfdf9fdfdf395fff19ffffdfdffffefffffffffbbfbffddfdfdfffdfdf9fbg41/9fdff",
  "ffffbfbfff99f9fff9b9fdd9fbfdfdfffffdfffdg12/45f3fff4f5ff4ffdfcddfbfdffffff45fffcffffff",
  "55fffd7ff3feffffff46f9fdf6f3ff66fffffffbff64f9fc7ff3fffdffffeffdfce6g16/76efff3ffffff3",
  "g10/33afffffffff33ffffbfag15/32fffffeg10/77ffff733g17/eg129/efefff5d55fffffdff5g11/4g1",
  "1/dddfff6f47ffffffffcc75ff6e47ffffffffddddfffe6dffff77ffffdfffecfdff6e7g24/dff11fffdff",
  "ffff119ffdffffffd9fffdg12/50fdfdf21bfd327fff9999fd7009fcf159fdb91fffffffff77g17/445fca",
  "ffffe9dfffdg20/1dfdff07feg12/cf07fdf777ffbfffffe44ffcfffffff51fffaeaffef6efffffffff45c",
  "5fff4f5fcg18/45dffcffffff75ffff6fe7ffffffff5f75fdffffff6677ffddddff6767fe55d5fdffdffff",
  "fffff666ffeg126/cf6fffcd6ffccffffdddfffdffffffddg10/dddffdcf4ffefffffffc6ffdfe6ffdffff",
  "ffdddffffdfffddfdffffd5fffeceffcee6fffffffff8bf9fffffdfd8fffffbffbg20/9ffdg26/bbg11/ef",
  "bfefffffffbffffeefffceg11/5f7dff57dffdg18/7fdg15/5fdg11/7dff5f5ffd777fffffddfd7f5dfdff",
  "ffff77dffffffffdg12/cf55ffffddfeg20/dffcffffff7f7fff5f57fefffffffffdffcfdffdeg11/6ff5f",
  "fdf57fdffffffeffdfc6ffffeg12/6ff7feffffff1ff7ffffffff6ffffeffffff1fffff2ff3feffffff4ff",
  "1ffffffff2ff7ff9ffbfd6ff1fcg12/bffdff6g131/4f4dffffffff4ffdff1ffbffffffff0g12/bdfff4f4",
  "g15/0a4bffafffff9bfffffa6bff5bf9ffff5fffaeeg135/6f2bffefeffe2ffffe9ffbfdffffff4f8ffcff",
  "ffff5f1ffd0f0g21/afffffdf9bfdff09fc5f19ff3f3fffefadff6f6fffffffff"]

/-- Packed bitset 5 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask5 : Nat := sunMask% [
  "g43/dfffdg13/9bdffff3ffdfffffff9fdfdfffffff17g10/dbdfdff7g135/ef7ffeg49/bbbff7g11/bbfb",
  "g22/bfffef7ffeg17/dg30/dffdffdg14/5g17/dfffff3g17/dfdg18/cfeffcbg19/affeg12/9g19/2ffdb",
  "g14/5ffff75g13/ceffffeg138/bg17/77g18/7fffffffff5f3fffff3fff3fffffdffdff77f5ff7377g11/",
  "dg31/cg25/5fffdg37/7g21/dg258/cfffffcffdg14/b3g10/13fdff8g11/4ff1ff13ffffag14/9fffffdg",
  "14/6g19/cg41/dg23/bfffffddfdfffdffff95g32/dffffdfffdfdg45/9fdffffffbfbg10/bfbffd9fffdf",
  "ffffffdfffdg19/7g22/77g10/5dffff7g11/4ff9fff7ffff67fffffffbffffffff7ff7g11/dffe7g18/ef",
  "ffbg17/7bafffffffff33ffffbfeg15/33g22/7f3g17/eg135/7f5g21/6g13/dfff7f5fffffffffef77ff6",
  "f4g11/dg27/ef7g39/bbbfffffffffdg17/59fffdffffff337fffffffff7ffbfff1fffdg12/77g17/7fffd",
  "ag34/dg18/cffffdfff7ffbffffff7g23/7g21/dg18/77g10/7dffff7g11/5f75fdffffffff77fffddffff",
  "fffff77f7g15/77g260/d9g29/dffdg41/bg19/ceg18/7dg39/5fdg11/7dff5f5ffdg12/7ffdg19/dg20/d",
  "g26/eg12/5f5g12/dg20/7ff5ffff57g11/dfcg264/cffdg14/2g13/dfff4g17/0f4fffafffff9g11/5ffd",
  "g154/effefffffeg14/affeffffff7f3fff5f5g27/dfdffdfffdffdf9dg10/adff7f6fffffffff"]

/-- Packed bitset 6 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask6 : Nat := sunMask% [
  "fffffffff5ff7fffffdg23/5g18/bbdfffffffffbfffffffdffffffff5bg13/dg21/7g11/7g11/7g72/bg2",
  "4/7fffffffffbg41/abbfffefffffff7fffbbbffffb3fffbbbg10/bffffeg19/5ffffffffbff3g20/dffdg",
  "14/eff5g23/1g17/dg23/5ffbfffffdg53/bg14/5fffff3g158/bffffffbg40/dfffffffbfffbg14/5fffb",
  "f3g11/dg386/4ffdfffdg10/55g10/11fdg14/69f1ff13ffffeg14/9fffdfdg14/6g19/dffffffdfffff7g",
  "65/dfffff5g41/dg47/9ffffffffbfbfffb9fdfffbbbffd9fbfffffffffdg23/6f5ffffffffddfbfffffff",
  "f55g10/55g16/4efdfff6ffff66fffffffbff77fdff7ff3g11/dffeeg17/eefff3g18/7efffffffff33g22",
  "/32fffffeg16/7fbg17/eg137/d5fffffdffdg11/4g12/ddg15/cff5ff6ecg10/dddfffffdg15/cfdffeeg",
  "28/99g10/dddfffffffffd9g16/dag10/beffffb99fffff9ffff9g35/6e5ffefffffdg47/cfeffffff7fff",
  "ffffff7g17/eeffff6eg16/7fdg20/55dg10/dg16/5ff5fffffffff7f7fffdg10/7g18/7g259/dffffffff",
  "bffbg20/dffdg41/bg39/7dg54/dff5fffff77g10/7fddg40/ddg22/dg30/dffdfdg18/dg17/dg266/4fff",
  "ff1ffbffffffff4g13/dg21/0fcfffafffffbg11/5ffdg154/eg12/bg22/bg35/9fffffbbffffb9g10/adf",
  "fffefffffffff"]

/-- Packed bitset 7 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask7 : Nat := sunMask% [
  "g14/bdg27/dfffdg13/9ffffffbff9ffbffff9fdf9fffffff9fffdfffffffdfdf9g143/eg30/7ffff3g12/",
  "bffffb7ffff7bfbfffbfbbg13/bffffffaff7faeffffeg13/3dfa8g18/a3ff22ffffff9bf97fdfdfffffff",
  "ffeff7ffcfdffdaffb2g15/b7g11/568efff7g13/dfdfffdfddfdg30/dfdf77g17/7g18/5fd57dg11/dg16",
  "3/7fff7fffffff19973bfdff7ffffff3ffbf3f7bfff73ffbfffddfdffffff73dd39fffffff5f97dg378/cb",
  "9ffdcf9ffbg12/b3fff3ffffff119ff19fdfffffffff4fffff13fffdabffefb98febffffffd99ffbffffff",
  "6ffffb6feg17/dfeg24/eg14/df77g22/efffddfdffffffffd57g10/77g19/7bbfe8fffde8g13/bbfeag17",
  "/7fffffffffbf9ffffff7fbbg14/7bf77bffffff7dff79g19/7ffbffffdeg25/5dfbff5fffbfffffff5ffb",
  "ffe7g13/befffffff77f7bfffffff6ffdefe7g17/bafeaafbffag12/ebaf7affffff33bf7fbffffbg12/23",
  "fff3ffffeg13/7fbg13/eb67effeg132/7fdfbfafffag13/bfaf2fffffffbf9fff7fdf3fffffffaff3ff6f",
  "8fffffb3ffff8beg19/6ff76fffff7g14/38fafffcdeeg24/dffbg14/59fff9ffffff73f3g15/1f739g12/",
  "77g17/7fffdg34/7d5g11/7ff7ffcffffd6ff76ffffdedg18/67ff6e67ff7g38/7g10/7dfffd5fdfffffff",
  "ffdff7fd7ffffffff7fffddfffffffff55d5fdfffffff7fffff7g262/9g29/dff9g26/bffbg26/bfffffeg",
  "17/d39ffbg36/5fdff7fffffffbf3ff4f8ff1g18/539d39fffffffff379g18/dfdffffffffeg30/5fdf7g1",
  "3/7ffff7g20/d77dg276/cfcdg14/efff2fffffffffdbff5fff7fffffff1ffbff0fcfff2ffbafbff9effff",
  "fff5fddffffffffbffd7g141/efbedfddecg14/bf26ffffff77bb7f1fdfb7g18/bffbafffcdedffffffdfd",
  "dbfffffff3fff6d77ef7fffffff"]

/-- Packed bitset 8 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask8 : Nat := sunMask% [
  "g15/dg27/dfffdg13/9ffffffbffdfffffffdfdfdfffffff9g13/dg145/eg30/7ffff7g12/bfffff7ffff7",
  "bfbfffbffbg23/7feeffffeg36/bfffbfffffff9ff97g16/7ffffffffbffb3g28/57g84/7g18/7ff57g176",
  "/7g11/dfdg14/7ffbffffbfff73ffbffffdffffffff7fff3g10/d7g379/ebbfffcg17/b3g10/11bg15/4ff",
  "fff13ffffafffeffdefefffffffd9bg15/6feg44/eg40/efffddfdffffffffd57g31/7bfffffffdfcg45/b",
  "fdffffffffbbg14/7bg14/7g20/7g34/5dfbg14/dffbfff7g13/befffffff7ff7bg10/defe7g17/bg23/ba",
  "f7fffffff73bf7g19/73fff7g18/7fbg17/eg135/7g25/af2fffffffff9g15/efffff6f8g11/8feg23/6ff",
  "fff7g24/eg24/dffbg14/59fffdffffff73g17/1f73dg12/77g17/7g38/7dg12/7ff7ffcffffdfff77ffff",
  "ffdg19/7ff7ff7ff7g38/7g10/7dg16/dff7fdfffffffff7fffddfffffffff55d5fdfffffff7fffff7g262",
  "/dg29/dffdg62/eg18/7g58/4fcff5g18/57dd7dg10/7g84/7g20/d7fdg276/cffdg14/efff2fffffffffd",
  "bg20/0fdfffaffbbfbfffefffffff5fddg154/eg23/bf2fffffff7fbf7g29/afffefeg11/bg11/6f77efff",
  "ffffff"]

/-- Packed bitset 9 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask9 : Nat := sunMask% [
  "g15/dg27/dg24/bffdffbg16/bg159/eg48/bg11/bfbfffbg29/effffeg16/bg19/bfffbfffffff9fffffd",
  "fdg15/dfdfffbfffbg28/dg297/ddfffffdfffffffffbg12/bffbfffdg13/bg391/efbfffdg17/bbg10/9d",
  "bffddg11/cfffff9bfffdafffeffdefefffffffd9bg15/efeg19/eg24/eg40/efffddg10/ddg36/eefffde",
  "cg13/bfffeg29/dg25/bg43/deg25/ddffffffffbfffffffdfffffeg15/eg11/bg10/defeg22/eeffffeg1",
  "2/ebaffeg30/ebg24/bg15/efeg141/efffeg15/afafffffffff9fffffdfbfffffffefffffef8g11/8feg2",
  "3/eg21/afafffffeg25/dg17/ddfffdfffffffbg17/9ffbdg187/dfffddfdfffffffffdffffdg13/ddffff",
  "fffffddddfdg276/9g29/dffdg26/bg35/eg77/cfcffdg18/dfddfdg74/dg41/dffdg276/cffdg14/efffa",
  "fffffffffdfffdg17/9fdfffafffbfbffdffffffffdfddg11/dg142/efbfffffeg27/bfffffffbg23/ag17",
  "/bg11/eg13/"]

/-- Packed bitset 10 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask10 : Nat := sunMask% [
  "g15/dg27/dg24/bg10/dfdfbfffffff9g11/dg196/bffffb7ffff7ffffffbfbbg13/bffffffbff7ffeg21/",
  "aag18/afffaeffffff9ff97g13/eff7ffffffffaffb2g28/56feg19/dg83/d57g176/7fff7fffffff5fd77",
  "g12/3ffbf3ffffff73ffbffffdfdffffff7fff3ffffffff5f97g379/cbbffddffffbg12/b3fff7ffffff11",
  "bff1g12/4fffff13fffdabffefb9afebffffffddg10/efffff6feg17/dfeg65/efffddg10/ddg36/e8fffd",
  "e8g13/bfffeg27/bf9fffffffffbg15/bf77ffffffffdff7g20/7ffffffffeg25/5g17/5ffbfff7g13/bef",
  "ffffff77f7bfffffff6ffdeff7g21/eag18/bafffffffff33bg21/23fff3g18/7fbg15/67eg135/7fdfffa",
  "fffeg13/bfaf2fffffffff9g15/aff3ff6f8fffffb3ffff8beg19/6ff77fffff7g14/3ffffffffeg25/dff",
  "bg14/5dfff9ffffff73g17/1ff3dg12/77g17/7g38/7dg15/7fffffffdfff76g26/7ff6ff7ff7g38/7g10/",
  "7dfffdg12/dff7fd7ffffffff7fffddfffffffff55d5fdfffffff7fffff7g262/dg29/dffdg80/d7dg54/7",
  "ff4fcff5g18/57dd7dfffffffff77g21/dg62/7g20/d77dg276/cffdg14/efff2fffffffffdg21/0fdfff2",
  "ffbbfbff9efffffff5fddg154/efbfffffeg25/77bg31/afffefeg11/bfffffff7fff6g13/"]

/-- Packed bitset 11 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask11 : Nat := sunMask% [
  "g15/dg27/dfffdg13/9ffffffbffdffbffff9fdfdfffffffbg159/eg48/bg11/bfbfffbg29/effffeg13/b",
  "ffbg20/bffbfffffffdbffffdg17/dffffdffffbg326/99g23/bffffbffbfffdg11/dfbg391/efbfffcf9g",
  "15/bbg10/9b9fffdg11/cfffffdfffffafffefffcfefffffffdb9g15/efeg44/eg44/ddfdffffffffddg41",
  "/dfcg47/dg69/dg26/ddffffdg11/dg21/eg11/bg13/eg19/affeeffffeg12/efaffeg30/eg25/bg15/efe",
  "ffeg136/bg21/afafffffffff9fffffffbfffffffefffffef8g11/8g46/bafafffcffeg24/dg17/ddfffdf",
  "ffffffbg17/9ffbdg71/dg18/cffffdfffffffffdfdg79/dffffdg11/dffffdg13/ddfffffffffddddfdg2",
  "76/9g29/dffdg26/bg35/eg77/cfcffdg18/dfddfdg116/dffdg276/cfddg14/efffafffffffffdfffdg11",
  "/9fffff9fdfffafffbfbg11/dfddg154/efbg23/afffffffffbfffffffbg23/afffefeg11/bg15/effffff",
  "fff"]

/-- Packed bitset 12 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask12 : Nat := sunMask% [
  "fffffffbfdg33/d7f77g16/3fff3f77fffffffdfdfffffffff17f3ffffffffdffffff777g14/2ffffffff3",
  "fffffbg39/7ffffe5f6ffe7g16/75f7ffffffffebfeffeg18/77f76fffffbbfff7g18/7bfff7g12/baffff",
  "7efff7fffffeabbbffffffff7f3bffffffffbfbbffee77feg15/1f7fffdfebff33fffffff8fffa6ffffffd",
  "ff97g13/cff77fffffffbffb37eff56g22/deeeff7g14/4f85ff7fff3f1fff3dffffff8f8ffcg32/0f6d3f",
  "ff6g13/5f153fffffffafbdfeeffffeg138/3fff3ff3ff35ffffff75ff75g24/5f77f7ff7f7f333f37ff75",
  "fdffffff73733ffffffffdf9ffff777g136/bffafffffbg11/bg35/bbffffaefbffaffbg11/bg152/cbfff",
  "d4ffdffddfffdffffff91fffdffffff11fdfdg12/4df7ef13ffedabfbefa9f3edfffffffdfdg14/6ff7g16",
  "/cdfffffdfdg17/eg40/eefdcdfdfffffffdddg16/effeg12/5ff1f5dffdacg12/98bfacg24/bffbadffff",
  "ff3f33f739f96fffffff7bf33ffffffffdbg22/2f1ffffffafd1g10/51ffbfffffff5ffbg14/4afbfff6ff",
  "ef62fbaf6bf3efffffff73f3bfffffffeffdeff7f7g15/efff72fff7e37fff7fffffffaaf7fffffff33bf7",
  "g14/aef6f22af7ffeffeeg12/773g15/66effeg132/7f51ffaffdafbfff3fffffff2f8f2fffffffff99g14",
  "/af732f2f0f7fff33ff7f11g20/effdefeg17/53ffff5fffef51ffb5ffffffd19ff5ffffffd9fffdg12/58",
  "ffb5ffffff727ff6fb1ffdfffffff1ff3dg12/77g17/7f5fd6ffffedffffdg22/7dg12/6cf7efcffffd6ff",
  "76e6fff6dg18/eeffee66f77eg36/55dffdffffff7dfffdg12/5f77f5777ffff777f77ddfffffffff7ff7g",
  "15/77g256/efdfddg29/dffdg14/efffeg37/efffeeeeg16/d391f7ffffff73f33g38/a633f4f0ff573333",
  "g25/eeabg22/ddg22/dffcffffffff7f7g17/efff7f77ffffeeff777fffffffff577g10/dfeg264/4ffd2f",
  "1ffb3fffffff0fff26ffffffffdbg20/0f4fefaffbae3ff96fffffff5f593g153/afff7ffd6cddfbfdg18/",
  "773b7g28/bae7f0b6dffffffdfd9bfffffffffadeg13/"]

/-- Packed bitset 13 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask13 : Nat := sunMask% [
  "g68/7g23/7g17/7g16/3g54/7fffff7fffff7g53/77fffffffffbg41/bfffffeg11/bfbg11/bg15/e7ffeg",
  "15/3fffffffebff3g23/bg14/eff7g43/eg20/eg23/eg35/7fffbg19/77g165/bg43/7ffffffffbg18/bf3",
  "g393/bffff6g18/7g10/33g16/6ff7ff33ffffabffffbffbg26/7g148/eg45/bffffffffbfffffbbfbffff",
  "fffffbfbg33/2f3fffffffffbg10/77g10/7ffbg14/6ffffff6ffff62fffffbfbffffffff7ff3g15/7g17/",
  "effff3g18/eefffffffff33g17/befff32fffffeg16/777g17/eg137/77g20/6g29/ef77ff6f6fffff77g6",
  "3/bg23/bg17/bg11/efffffbg11/bg35/7fffffffffeg45/7g11/7g27/efffef6g40/77g28/7f77fffffff",
  "ff777g14/7g18/77g376/3g53/b63ffef6ffff37g28/eeg122/eg264/6fffff3ffbffffffff6g14/bg20/2",
  "f6fffafffffbg11/7g157/eg35/7bg47/bg10/eg15/"]

/-- Packed bitset 14 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask14 : Nat := sunMask% [
  "g300/bfffff7ffff7fffffffffbg20/bfffffeg28/eg12/efffe7fffffffffb7g13/eff7g11/b3g29/efeg",
  "19/eg13/7fffffffffeg37/7fffff6g16/73g164/3ff37fffffff7fff7g24/7ffff7ffff7f73ff3g13/7ff",
  "f3g10/bg380/ebffffeg18/7g10/33g16/6fffff33ffefebffefbbg28/6g87/eg49/7fffffffffeeg16/eg",
  "25/bffbg11/bg14/7bf77g32/3g11/3g22/7g17/6bfbffffffff73fbaffbfbffffffff73f7bfffffffefff",
  "eff7g22/afffff37g12/efffffffff33g22/23g22/7g17/67eg135/7fffffbfffffbfff3fffffffffef6g2",
  "5/aff3ff6feffffff3fffffbg20/eg23/73ffffffffef73g40/7g11/73g17/3ff3g13/77g17/7g38/7g16/",
  "7g11/76g29/eff7ff7g506/3f33g38/bf3ffefeff7f3f33g28/bg84/77g21/77g277/efffef3ffb3ffffff",
  "fefff6g10/bg20/2fefffeffbffbffbffffffff7fff3g153/efffffffeg25/77fb7g28/baffffbg12/bg11",
  "/eg13/"]

/-- Packed bitset 15 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask15 : Nat := sunMask% [
  "g127/7g120/77g51/bg17/bfbg10/7g17/77g17/3fffffffefff7g23/bg14/eff7g43/efff7g16/eg23/eg",
  "59/77g165/bg43/7g17/7fffffffffbf7g17/7g137/bffafffffbg53/effbg176/eg29/33g16/6ff7ff33f",
  "fffebffffbbf3g26/7g140/7g50/bffbffffffff7f73ffbbfbffffffff7bf7g33/3f3fffffffff3g22/7ff",
  "bg14/6ffbffffffff73fbff7bf3ffffffff7ff7ffffffffeffffffff7g20/afffff37g12/efffffffff33g",
  "17/bffff23effffffffeg12/777g15/77eg137/77g53/7ff7fffffff77ff7f77g57/bg23/bg33/efbg11/b",
  "g35/7fffffffffeg45/7g11/7feg29/efff7feg505/3f3g39/bf3ffeffffff37g29/eg387/efffff3ffbff",
  "ffffffeg14/bg20/2fefffeffbfe3ffbffffffff7f7g155/eg35/7bg29/bfeff7g23/eg15/"]

/-- Packed bitset 16 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask16 : Nat := sunMask% [
  "g43/dg24/bg10/dfdfffffffff17g10/dffffff7g137/7fffffffffbbg22/7bg16/bbffff7g11/bbbbg20/",
  "bfffffef7ffeg24/bff7ffffffffeffffeffffffdffdg14/eff7ffffffffbffbg29/dfeeg17/cfafffffff",
  "ffdg13/ag35/ag23/35ffffffffefffffeg150/3g10/77g28/7g11/3ffffffffdffffffff737g10/dfdfff",
  "f7g375/cbffffcffdffddg10/b3g10/11fdg14/4df7ff13ffffaffbffb9fbfffffffffdfdg14/6g19/dg26",
  "/eg44/ddfdffffffffddg37/dfffdfcg42/bffbfdffffffbfbbg15/bg11/dg23/7g10/ddg22/5g17/4ffbf",
  "ff7ffff67fbfffffbffffffff7ff7ffffffffeffdfff7g22/bfffff37g11/bafffffffff33bg21/33g22/7",
  "f3g17/eg135/7f5g21/6fag11/9g15/eff7ff6f8g11/9dg20/effdg32/51fffdfffffffbbfffffffffdfff",
  "fdg12/59fffdffffff737g16/1fffdg12/77g17/7fffdffffffdffffdg23/dg12/eff7ffcffffdfff7g26/",
  "effffef7g40/77g10/7dg16/5ff7fdffffffff77fffddfffffffff7g18/77g260/ddg29/dffdg61/eeg17/",
  "d7dg57/4fcffdf77g53/dg26/eg56/57g11/dfeg264/cffdff1ffbffffffff2g13/dg21/0fcfffaffbffbg",
  "11/5fddg154/effffffffeg24/7f3g30/bffffdffdffffffdfddg26/"]

/-- Packed bitset 17 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask17 : Nat := sunMask% [
  "g15/dfdg25/dfffdffff3ffffffff9fdffff3f75f7373ff9fdbdfff5fff17f3ffffffff57575ff3f7g134/",
  "77ff7g30/33bbf7g12/3bf3ff37fff73f33bfbbfbbffffffffbffbffffffff777f7bf3ff7g13/7g34/dbfb",
  "7fdfff3g10/5ffdbfffdfffb3ffff9bff7f37ffffffff3ff7ff7f57dffff7g19/9fddg16/bg15/9fdf77g1",
  "2/9f1f75bfbbbg10/57fff557dff1f7ffffffdbfbbg16/7fffdfdg19/3fffffffdfff7fff5f7g13/dfff7f",
  "ffff3fdfffbdg14/5ffffffffdffff7g19/9fbg15/33g11/11f7fff5fffffffff5fffff133f7f33ff3fdfd",
  "ffff5ffff737f3f3f1f7fffff7g28/dfdg25/1fdf5g13/9fdfdfffffffbg11/dfdfffffffff1ff7fffff75",
  "fbg160/bfff3g17/bfffffffdfffffdfff7fffffff9fffbfffff7fffffffbfffffffff7g25/df9dg14/b3f",
  "f7fffffff131dff9fdfffffffff5ff1ff577f7fbffbffdfddfffff9ffdb9dff777f7fff757f7f7f7g13/7f",
  "7ff7g18/bg17/bfdg21/bfbfffffddfdfffdff77957d373ffff7f777g18/7f7ff7fffdfdg32/5ff7ffffff",
  "fffdfdff5g15/7ff7ff5dfffdfddf7ffdff75g19/7fff7dffdg26/5dfbf5dg11/dff9fd77fff7f7fbbffff",
  "bbffdfdff7ff7bffdfffffffdf577g40/77bf7fffffff77bf7g20/7ff77g13/7f37f7737g10/7f77ffbg40",
  "/7ff77ffffff55df75ffdg10/df5fd77ff77ffffffddddfdffffff77g17/77f77g12/7f7g23/bf3fffffff",
  "ff9fff7f5g15/7f1f7fffffffff9fbf7fff7fffffffff9fffffff7f7f3f7g21/9ffdg24/dffbff5f5fffff",
  "ffff59fffdfffffd7777g11/9fff1f73df9g10/73bb7g14/7fff7g19/3g14/75fffff7ffffffbbf7ffd7ff",
  "f5fff77ffbfffff7ff7ffffffff7ff7ff7f777f3ff7g14/7fff7g18/77fff7ffffff7dffffdfdfffffffff",
  "ddf5fdffffff7f77fffdddffffffff55d5fdffdfffff7ff5g138/7f7fffdfdffdg26/dffdff5ff7ffffff5",
  "ffffd7f7f77ffffffffdg11/dfff7f7f7fff7f757ffff7g18/9fdg15/bfbfffffffffdf99g26/bfbbg11/b",
  "g17/dfdbfbbg15/7g40/5fdf7g13/5f5f7dffffffdfddfd77fdffdfddfd77df7fff7d7dg54/7ffff75f5ff",
  "7fffffffffdfd5f5ff5g12/7ff5ffff57fdffffffff75f57ffff7g258/dfddg14/3fff3fffffff9fdg21/1",
  "f5fffbfffbf9fffbffff77f5ff5ffff5f7fff757f3f7f7g139/dfddfdg14/bfbfffffff3f3b7f1f5f37g18",
  "/777bbfdfddfdf5f9ff555dbf373f7fff7d7d3f3f77ffffff"]

/-- Packed bitset 18 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask18 : Nat := sunMask% [
  "g43/dfffdg13/9ffffffbffdffbg173/7g33/7ffff7g12/bfffff7ffff7bfbbg34/7g16/7g34/dbfb7fdg1",
  "4/7ffdffffdfffb3g35/7g19/dfdg33/dfff77g14/7ff7g20/57fdg175/7g11/11f7fff7g16/73fff3bffb",
  "g13/7f7f7g42/dg25/1fff5g13/9fffdfffffffbg232/dg65/df9g15/b3g10/1b1fff9g11/7fffff57ffff",
  "bg17/dfdg15/7f7g15/7f7g81/7fd7fdg30/7f7ffffffffdg32/7g14/dg24/7g36/7g34/7dfbg21/7g22/7",
  "ff7g14/77g42/bf7fffffff7fbf7g20/7fff7g18/7f7g153/7f7g23/bf3fffffffff9fff7g17/7f1g41/7f",
  "7g21/dg27/dffbff5g11/79fffdfffffff7f7g15/5f77dg12/7g18/7g23/7g14/75g12/bbf7ffd7fffdfff",
  "77g74/7g10/7dffffdg12/df7fdffffffff77g14/55d7fdg150/7f7fffffdffdg26/dffdff7ff7g11/d7f7",
  "ff7g20/dg15/7g23/9fdg27/df9bg26/bfbbg51/7g40/7g17/5f7ffdg18/dfdffdg72/7f7g15/7f7ff7g20",
  "/57fdg276/dfdg19/7fffffffffdg21/1f5fffbfffbg13/5g181/bfbfffffff7f7fff3f7f3g23/bg13/777",
  "g27/"]

/-- Packed bitset 19 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask19 : Nat := sunMask% [
  "4f0ffff200cf02f4ffcefdcf4644cf0affcf1f51df12f0cf2623ef0f10ef222aef8a0fcf8aa8ff3391dfff",
  "ffff1223effffffffaf8efc644cfc240cfff0ffff2f0cf24ff9f88f9af4444cf22afaf1f11ffffffff3222",
  "af0f008f3337bf666fef0020fff1119g20/8aacf6444fff4f4cfff22fffa02fffcf4dff9ffdffce4dffa2f",
  "ffff15fff8f0dffb22ffff4fdffa63fffaffdfff64dff913dff820dff821dffffffff888dffc4ffff8f0df",
  "fffffff2208fc0f4ffb3f3ffc4efcff22f8f9f35bfc0f08fe6e6ef9f319fafa2afc6ffcg13/d8a08fb223f",
  "ffffffffaa8cfc464ffc060afff00ffff0f9f1ff69f5ff5df5f44df5f0f9f1f119f5ff4df7f22bfff44df3",
  "f22ff3f2fff1ff29f1f119f1f409f1f219fffffffff88ff7f54ffdf40dg121/df55fffb119fbbf7bf99f19",
  "fdd55df993f9fbf119fffffffbbbbff9f1f9fff7fff9f1fdf9f3f9f99179f99119fbb33bffffffff999dfd",
  "d57dfd9d99g121/5ff8fff2f8cf23feff11fddfccfcef14ffcf5ff9dfffffff22feef2ffacf22faef46ffc",
  "f04f8cf31f9df20f8ef11f9cg13/5dfddfc0fccg121/4ff0fff2ff8f04f4ff0cf18fccfcff00ff8f5ff19f",
  "00f48f22f6fffff08f23f2af02ffef80ff8f11f1df22f2af14f1cg13/44f4efc8f88f4f81ffffcf8f31f59",
  "f23f3af6fefef6fafaf3fd59f6ff4cf22b2af0f8f8fffffff028fff89a88f33b3bf00888f10a1fffffffff",
  "88ccf4dc4ffd0c08fffffffff31ffd9fdff19f1fffdfdff113fff1f31ff11f1ff3373ff1f31ff337bfffff",
  "fff1533ff1131ff1131ff1131fffffffff9b9ff7575ffd171ff4ff0fff2f08f40f49f00f18fcef5cf00fff",
  "f9ff9bf11f19f22f6af8ff88f66f6ff22ffcf20f2af13f19f00f0ff3ff19g10/ccfecfccfd0f08f4f00fff",
  "6008f08f49fffffff4444cf222faf9f19ff00f08fffffff0f408f2222af028fcf2623aff1119f0084ff302",
  "3ag13/4c44ffc0408f4f00fffa00df02f4df12ffdfc644df82ffdf1f11df0fffdf2222ff0f80dff33fff02",
  "0fdff220df1351df0241df1221dffffffffaf8df4644dfcf40dfcfcffff655df54f5dfc4f5cf4465cf445f",
  "cfff5fdffdfdcf6667ef5f45cfe667ef464fef6465cf5555df4465ff54e5cffffffffccdffccddcfeccfcf",
  "dffffffb9f9f9cff9f99ff9fdcdfcf988faf9f9f9f98ff8fbbbfff9faf8fbaffbf9a8fcf9caf8f999f9f98",
  "8f8fd9af8g14/ccfcff8df8f6f66fff66fcf44f6df44f5cf4c46cfffffff5f55df54f4cf66f6ef4f4cff6f",
  "6effcf4fcf4464ef5555df4646cf56f7cffffffffeeeef64c4cfc464cfcf40fff64f8f84f49ff0f18fcff4",
  "cf805f8fdf55df88f89fffffff8f418fbf73bf824fcf81608f99d99fa262afb36faffffffff9dfdfe44fcf",
  "f0c08f4f00fff2009f22f6bfffffff4644cf100f8f1f319f00f48f22a2af0f008ff2f2af220fcf10388f11",
  "139f22008g14/888ffccddcfe666efcf0ffff30f8f91ff9f8fff8fe66fef800f8fdf5fdf80ffcfe22faf8f",
  "0fafffffffa20fcfffffff911f9f882f8fb0af8ffffffff8afcfc44fcfe54fcf7f33fff315dff1f5df99f9",
  "df5555df999fff1f1fdffff1df3333ff5ff1df3333ff933fdf1531df3333ff1511df3b3g10/bbbff5555df",
  "d555df4f00fff280ff40f4bf50f18fcccccf400f8f5f119f40f08f6222afcf88af6222af422fff4020ff7f",
  "11ff5000g15/aaaeg13/4f00fff2008fffffff02f19f4645cf8a8f8fffffff02f18faaaaaf4f00af2222af",
  "834fcf822f8f1f11bf02489f9aa98ffffffffac8ef46c5cff3f3bfcfacfffa22af0cf49f9ff1af4c6cdf88",
  "2f8f1f319f08f08faeaaaf0f228f2a62af8aafff0a248f19739f08698f1ff19g10/9df4e64ffd9799f5f11",
  "ffffffff11ff9fffffff5555fff9ff9f9fb99f31f1ff3337bf1f119f3333bf533fdf1179ffbbbbbf11559f",
  "11319ffffffffbbfff5555dfd9d99f5f01fff2018f00f79f15f1bf44f5ef020f8f1f1fff8ff18f2223af1f",
  "f19fffffff021fcf0f238f17119f10018f1f258g13/4f45cfc843ff4f81ffffffff00ffdf00f58f44c5cf0",
  "fff8fffffff88f88ff6eeef0f8f8faabaaf8f8fcf10a08f37b3bf40c29f98af8ffffffffccccf44c4cff0c",
  "08fff20ffff888ffff49ffff18fff44efff1f9fff119ffff18fffffffff008ffff2afffffffff208fff1f9",
  "fff32afffa98fffffffff88cfff44ffff62af"]

/-- Packed bitset 20 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask20 : Nat := sunMask% [
  "4f0ffff200cf02f4ffcefdcf4644cf02ffcf1f11df02f0cf2223ef0f10cf2222ef020fcf8aa8ff1311dfff",
  "ffff1221cffffffffaf8cf4644cfc240cfff0ffff2f08f00ff9f88f98f4444cf222faf1f11ffffffff2222",
  "af0f008f3333bf666fef0020fff1119g20/888cf4444fff4f4cfff22fffa00dffcf4dff8ffdffc44dffa2f",
  "ffff11fff8f0dffb22ffff4fdffa23fffaffdfff64dff911dff800dff821dffffffff888dffc4ffff8f0df",
  "fffffff2208f80f4ffb3f3ffc46fcff02f8f9f319f80f08fe666ef9f319faf22afc6ffcg13/80208fb223f",
  "ffffffff8a8cfc464ffc0608fff00ffff0f9f1ff49f5ff5df5f44df1f0f9f1f119f5ff4df3f22bfff44df3",
  "f22bf3f2fff1ff09f1f119f1f009f1f219fffffffff88ff5f54ffdf409g121/df55fffb119fbbf7bf99f19",
  "fdd55df991f9f9f119fffffffbbbbff9f1f9fff7fff9f1fdf9f3f9f99119f99119fbb33bffffffff999dfd",
  "d55dfd9d99g121/4ff8fff2f8cf22feff11f9dfccfccf00ffcf1ff9dfffffff22faef0ff8cf22faef46ffc",
  "f00f8cf11f9df00f8cf11f9cg13/55fddfc0f8cg121/4ff0fff2ff8f00f4ff00f18fccfcff00ff8f1ff19f",
  "00f08f22f2fffff08f23f2af02ffcf00ff8f11f19f22f2af10f18g13/44f4cfc8f88f4f81ffff8f8f11f59",
  "f23f3af6fefef2fafaf1f919f4ff4cf22b2af0f8f8fffffff028fff89a88f33b3bf00808f10a1fffffffff",
  "888cf45c4ffc0c08fffffffff31ff99fdff11f1ffddfdff113fff1f31ff11f1ff3333ff1f31ff3333fffff",
  "fff1131ff1131ff1131ff1131fffffffff9b9ff5575ffd171ff4ff0fff2f08f00f49f00f18f44f5cf00fff",
  "f9ff99f11f19f22f2af8ff88f66f6ff02ffcf00f08f11f19f00f0ff1ff19g10/ccfccfccfc0f08f4f00fff",
  "2008f00f49fffffff4444cf222faf1f11ff00f08fffffff0f008f2222af020fcf2223aff1119f0000ff102",
  "18g13/4444ffc0408f4f00fff200df02f4df02ffdf4644df02ffdf1f11df0fffdf2222ff0f00dff33fff02",
  "0fdff220df1311df0201df1221dffffffffaf8df4644dfcf40dfcfcdfff655df44f5df44f5cf4445cf445f",
  "cfff5fdffdfdcf6667ef4f45cf6667ef464fcf4465cf5555df4445ff5465cffffffffccdffccddcfcccfcf",
  "dffffffb9f9f98ff9f99ff9fdcdfcf988f8f9f9f9f98ff8fbbbfff9f8f8fbaffbf9a8fcf98af8f999f9f98",
  "8f8f99af8g14/ccfcff8df8f4f44fff64fcf44f4df44f5cf4444cfffffff5f55df44f4cf66f6ef4f44ff6f",
  "66ff4f4fcf4464cf5555df4444cf54f5cffffffffeeeef4444cfc444cfcf40fff24f8f80f49ff0f18fcff4",
  "cf805f8fdf55df88f89fffffff8f418fbf73bf824fcf81608f99d99fa262afb36faffffffff9dfdfc44fcf",
  "f0408f4f00fff2009f22f6bfffffff4444cf000f8f1f119f00f08f2222af0f008ff2f2af020fcf00308f11",
  "119f00008g14/888ffccddcfe666efcf0ffff20f8f91ff9f8fff8fe66fef800f8fdf5fdf80ff8fa22faf8f",
  "0f8fffffff820fcfffffff911f9f800f8f902f8ffffffff88fcfc44fcfc54fcf7f33fff311dff1f5df99f9",
  "df5555df999fff1f1fdffff1df3333ff1ff1df3333ff131fdf1131df3333ff1111df333g10/bbbff5555df",
  "d555df4f00fff200ff40f49f40f18fcccccf400f8f5f119f40f08f6222afcf888f6222af420fff4020ff5f",
  "11ff4000g15/aaaeg13/4f00fff2008fffffff02f19f4645cf8a8f8fffffff02f18faaaaaf0f008f2222af",
  "030fcf022f8f1f119f02009f9aa98ffffffffa88cf4645cff3f3bfcfa8fffa22af08f49f0ff18f4c64df08",
  "2f8f1f319f08f08faaaaaf0f208f2a22af8aafff08208f19319f08218f1ff19fffffffffb9df4c64ffd971",
  "9f5f11ffffffff11ff9fffffff5555dff1ff9f9f999f11f1ff3333bf1f119f3333bf131fdf1131ffbbbbbf",
  "11119f11319ffffffffbbfff5555dfd9d99f4f01fff2018f00f59f11f19f44f5cf000f8f1f1fff0ff18f22",
  "23af1ff19fffffff021fcf0f218f11119f00018f1f218g13/4f45cfc041ff4f81ffffffff00ff9f00f18f4",
  "4c5cf0fff8fffffff88f88ff6e6ef0f8f8faabaaf0f8fcf00a08f33b3bf00809f98af8ffffffffccccf44c",
  "4cff0c08fff00ffff888ffff49ffff18fff44cfff1f9fff119ffff18fffffffff008ffff2afffffffff208",
  "fff1f9fff32afffa98fffffffff88cfff44ffff62af"]

/-- Packed bitset 21 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask21 : Nat := sunMask% [
  "ff7fffff77ff7g32/7g16/7fffff7g21/7f77g16/77g15/2ffff2g18/6g28/3f7fff6e6fff6g30/aefff76",
  "6g11/7ffffa6ffffeg17/eeg28/b6ffffeg11/b7fffffeffffe6g10/bfffffe7g18/2fffffefffff3g23/3",
  "g14/eff6g23/ag17/afffff6ffeg13/6fff3fffff7ff7g10/eg27/3f6eff3f7fff3ff6g14/3f67g11/eff7",
  "f77ffffeg130/bf3g62/bffffffff7ffbffbffbbf3g149/bfffafaffabg46/effeffffffffaffaffbbfbff",
  "ag29/eg125/7g11/2ffeff7ff7g20/33f7g14/67f6ff33ffffafffffbbf3ffaffbfff7f7g14/7ff6g137/7",
  "fffbg17/7g10/3bfbg14/bffbffffffff3ff3ff7b7bffbffbff33f3fffffffffbffff7777ffffffff7ff3f",
  "ff2f2ff62fefff3g10/e6g10/73f3g14/67f6ffffffff6ff2ff7bf3ffffffff7ff3g11/eg14/7f7ffff66f",
  "ffaag28/33g17/36fff22efff3g17/366g15/7e6fffeg132/e77g20/eeg28/ef67ff6e6ffffff7ff7f77ff",
  "ffeg16/eeffffeg23/efffffbg23/bg23/eeg10/bffffffeffffbg18/eg16/66ffffefeg26/7ff7g26/7ff",
  "6ff7f7fffffffff76f7fffffffffeeeff7fe7ffff6ffffff7fff7g11/7f7ffffffffe7g31/7ffe7fffffff",
  "7ffffffffeg24/7g372/73fff3f3fffffffff3f3g21/bg16/eb62fff26g17/eag15/aeag143/ag20/eg11/",
  "3ff7g14/2ff2ffafffffaff6ffffffffaffbff3ff3g11/bff7ff7g20/33g28/37f3g14/3377ff777fff7ff",
  "bg14/b3f3g29/bffffffff22ffff77fbffffffffe6g13/bg20/227fff2ffbff3ffbffbfffff3f7g23/6g12",
  "5/73ffffeg36/3g29/bffff7ffffffbffffebg10/eg11/6fff"]

/-- Packed bitset 22 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask22 : Nat := sunMask% [
  "ffffffff77ff7g32/7g44/7f7g17/77g20/2g47/3f7fff6f6fff6g35/7f6g17/6g23/eg29/6g23/efffff6",
  "g17/7g18/2fffffefffff3g23/3g17/6g23/bg23/6ffeg17/bffffffff7g38/bffeg26/bff7g155/bg80/b",
  "ffbg158/ag47/eg11/eg11/eg29/eg137/effeg44/effeffffffffeg11/effbg23/eg137/7g32/3ffbg14/",
  "bffbffffffff7ff7g11/bff3ff3g14/7f77g17/3ff6g47/6ff6ffffffff6g17/7ff3g34/7fffbg29/bg19/",
  "7g27/bg19/7g317/eg17/eg23/eg17/6ffffffeg29/7g29/7g17/7g16/e7ffff6g492/bg11/bg41/bg22/e",
  "ag161/ag32/3ff7g14/aff2ffefffffeff7g11/bff3ff3g14/7ff7g20/bg29/3ff3g20/7f7g21/bff3g38/",
  "2fffff7ffbg44/6f7g21/3f7g23/6g131/eg78/bffffebg22/efff"]

/-- Packed bitset 23 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask23 : Nat := sunMask% [
  "g127/6ffffbg18/6g35/e6fff6g30/eeffffeeg16/a7g52/bfffffeg24/7g10/bfffffe7g18/2fffffefff",
  "ff7g23/bg14/eff6g41/efffff6ffeg13/6g23/eg29/6eg28/77g22/eg130/bfbg71/7ffffffffbbf3g155",
  "/bffag59/effaffbbfbg32/eg137/affeg26/33g16/67f6ff33ffffefffffbbf3g26/7g140/7g50/bffbg1",
  "4/7bfbffffffff3bf3fffffffffbg23/2f3fffffffff3g10/e6g10/7g17/6g11/7fffff7bf3ffffffff7ff",
  "3g33/effffag29/33g17/36fff22eg21/377g15/7e6fffeg288/bg35/bg11/bg18/eg16/7effffffeg59/6",
  "g15/7f7fffffffffeeeffffe7g507/3f3g39/b73fffeg181/ag20/eg11/bg17/eff2ffafffffeffeg14/bf",
  "f3g14/7ff7g140/afffff7ffbffffffffeg14/bg20/2f7fffeffbff3ffbffffffff3f7g23/6g131/eg36/b",
  "g29/bffff7g12/bg10/eg15/"]

/-- Packed bitset 24 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask24 : Nat := sunMask% [
  "g127/7ffffeg18/6g34/6e7fff6g35/76eg16/a7g52/bfffffeg12/7g11/7g16/e7g18/2fffffefffff7g2",
  "3/3g59/bfffff6ffeg68/eg29/7g155/bg81/bfbg153/bfbffeg59/eg41/eg140/eg27/bg19/efffbg13/b",
  "g29/eg137/7g21/7g47/b7bffffffff73f3g14/7f77g15/2ffffeffffff3g11/6g28/6ff7ffffffff7ffff",
  "ffbf3ffffffff7ff3g33/7g35/bg17/37ffff7ffff7g35/7f7g292/bg23/eg11/bg11/bg18/eg17/7fffff",
  "feg59/7ffff7g12/7g16/e7ffff6g502/7f7g21/bg17/bf3fff2g181/ag35/7g14/effaffefffffeg17/7f",
  "f3g11/bff7ff7g50/7ffbg14/7f7fff777g22/3f3g38/efffff77fbfffffffff7g13/bg20/637fff7fffff",
  "fffbffffffff7f7g23/6g131/eg84/bg22/efff"]

/-- Packed bitset 25 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask25 : Nat := sunMask% [
  "fffffffff7g82/7g17/77g15/2g23/6g30/7ffffe7g34/efffff67g16/a7g52/bfffffeg24/7g16/e7g18/",
  "2fffffefffff7g23/bg14/eff6g23/bg17/efffff6ffeg17/bg59/bg17/bff7g218/bg17/bbfbg398/2ffe",
  "g26/33g16/67f6ff33ffffefffffbffbfffffbg20/7ff7g137/7g50/bffbffffffff3ff7fffbfbfffffbff",
  "3bf3g14/7777g15/2f2fffffefff3g10/e6g28/67feffffffff6ffefffbfbffffffff7ff3g11/eg26/bg29",
  "/33g17/37fff33g22/bg17/7f7g268/bg23/bg23/eeg10/bg11/bg18/eg16/7effffffeg59/6g17/7fffff",
  "ffffeeeffffe7g495/3f3fffffffffbfbg39/b62fff6g19/bg161/ag20/eg11/bg17/6ff2ffafffffaff6g",
  "11/bff3ff3g14/7ff7g140/2fffff7ffbffffffffeeg34/2a7fffafffffbg11/3f7g23/6g131/eg36/bg41",
  "/bfffffbg10/eg11/6fff"]

/-- Packed bitset 26 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask26 : Nat := sunMask% [
  "fffffffffbg35/bg17/bg29/bg33/bf6ff66fffffbfbbffeeefff7g28/7377bf7f7g35/ebef7f66g15/a6g",
  "16/eg17/eg17/b6g17/7ffffaefffff6g22/eg13/2eg10/3g20/eff2ag10/7fffff2ag22/bag16/beffff6",
  "ffeff7eg16/6fffff7g35/6fffff2g17/3bffffbbffff3g11/bfffff7g137/bfffbg71/bfbbffbfbg153/a",
  "fbefe3fffffbfffffefffff7g28/e7ffeg14/7ffffeafbffffffeg19/e7ffeg136/efffffbg21/bfeag16/",
  "eg17/bfffbfbag22/effffffeg129/77fffbg17/7g10/7bf3ffffffff7ff3ff73g18/73fffbfbff7b73g11",
  "/bff7f77g15/affef66f7fffbffbffefffff7g22/effbef6ff7g15/7f7ffffffff7ff3g12/efffffeffff7",
  "g10/7ffffbg11/7g17/bg17/37ffff7g42/7g256/bfffffeffffffffbffeg17/bg20/bg14/bffbffeeffff",
  "bg18/efeffeffefffffffff7ffffef6fffffffffe66g17/6eg33/7ffffffeeffff7efffffffffefefffe7e",
  "ffe67g12/eg16/7fff7g11/bfbbg11/effffffff3g20/effbffeg17/eff7f7eg131/eff3ffffffffbff6ef",
  "fff7g22/eg24/77fffeeefeffbeg19/eg134/af2fffffffff3f3bg19/e2f2ag20/3g17/aeag159/b6aefef",
  "f6g26/7bf3ffffffff7ff3ffebf2fffbg11/b77fffbfbff7ff3g11/bff7f67g21/3g11/777g14/77g10/7f",
  "f7ffffffff777g16/bffbffbg40/62fffff7fbbffffffff7g13/bbg19/737g10/7fbbg11/eg15/7ffffe6g",
  "15/77ffff77fffff7g17/bg10/7ffffffbg17/7g48/efeg15/eg19/ag11/effffbag17/bffffbaffffbeg1",
  "0/bg10/efef"]

/-- Packed bitset 27 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask27 : Nat := sunMask% [
  "g129/7ffeffffffffbbffffffff7g32/bf7f7g36/bff7fe7g15/e6g53/6g17/7fffffefffff6g36/2g11/3",
  "g23/3bg40/bag16/bfffff6g23/7fffff7g41/eg17/7bg10/7g17/7g137/bg77/bg161/bffeg47/eg23/ef",
  "fbg167/efffffbg24/bg16/eg17/bfffffbag22/eg137/7g21/7g10/7ffbg34/7bfffffbff7ff3g14/7f77",
  "g15/effffe6f7ffffffbg37/6ff7g17/7ffffffff7ff3g87/77ffff7g42/7g262/effffffffbg41/bg21/e",
  "g23/eg17/7ffffef6g29/7g41/eeffff7eg15/e7g507/7f7g45/7g18/eag161/bg32/7ff3g14/effag23/b",
  "ff7ff3g11/bff7ff7g50/77g22/777g63/e7fffff7fbbffffffff7g13/bbg19/777g12/bg12/eg153/eg37",
  "/bg17/ag17/bffffbaffffbeg10/bg14/"]

/-- Packed bitset 28 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask28 : Nat := sunMask% [
  "fffffffffbg53/bg68/6g47/7f7fff7f7g39/7f7g17/eg53/6g23/efffff6g36/ag11/3g23/3g41/bg17/b",
  "fffff6ffeg26/7g41/eg29/7g17/7g137/bg77/bfffffbg158/eg101/eg410/3g14/7g26/bff7ff3g14/7f",
  "77g20/6g47/7ff7g26/7ff3g88/7g47/7g335/eg23/eg54/7g41/efffff7g10/efffffe7ffff6g492/bg76",
  "/eag161/bg35/3g17/3g23/bff7ff3g11/bff7ff7g74/7f7g63/6ffffffffbg94/6g131/eg78/bfffffbg1",
  "1/bg10/efff"]

/-- Packed bitset 29 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask29 : Nat := sunMask% [
  "7f9fffff91ff3ffffffffdg20/3ff7ff3g11/7ffbffffffffbfffffff99ffffffff3fbg12/dffffd5ffffd",
  "9ffff8fffffffff2fffffeg11/7fag15/bfbfffffffff7fbfff6fefff2fbfffff9g23/afff6fcg11/a2fff",
  "fa2g22/ag12/6ffffag11/e3g10/e7ffffbbffffa2ffffb1g16/dffffff9g11/0ffeff4fffff3g20/eff4f",
  "feg11/eff6g23/0g17/cfffff4ffeff5fffff8ffffffffbff6fffff5g23/4g17/2ffffffffbfffffbff9ff",
  "fff0ffbff3g11/cfffff4fffff1g124/dfffff99ffbg35/bfbg17/bfffbfbg11/ddffbfbbg10/bdffffdff",
  "fffddg362/6g11/2ff4fffff1ffffffff7g17/2g11/6ff2ff2fffffefffffbffbffeffbffbff1g14/6ff4f",
  "ffff9ffffdfffffdg77/dg23/dfffffdg123/6ff0fffff0ff6ff6ffeff9ffffffff7g17/7g11/6ff6fffff",
  "fff6ffffffffbff6ff0ff7ff3g11/cffeffcfffff9ff7fbfffff9fffbg17/7fbfffffffff3g19/bfff3f9f",
  "ff3fbfffffdfff7fffffbfbg17/dfffffffffefbefffffeffeffeg26/bfffffafbg15/ag11/bg11/bfbg15",
  "/effeffffefffefefffffd5fffff7ffeg11/7fdg15/6fefffffffffeff7ff6fefffffe7ffffddffffedfff",
  "ff5g10/edffefddg76/cfffbfafffbf9fffff8fffffbg17/cfffffdfffefe6ffffefffeff6ffeffdg23/5g",
  "14/efeeffefcfffefe7ffffddffefc6fffff7g10/eeffffc4ffeff5ffefcdffffcg23/dfffffffffag29/a",
  "fe7ffbffdffeff7ffbg17/efdfffffc5g10/80ff7ff7g16/8fffffffffaffcffffag12/6ffffafffffffff",
  "bfdbff6fb3g16/acffffddffefe7ffffefffffefffffffffeg13/cfffffffffefffffefeg15/efeg11/dg2",
  "3/efffefcfffffcffffffbfffff7fffff7fffffbg23/7g29/7g11/3g23/7fffff7ff7fa4ffff91fffff5ff",
  "fff9ffffffff7f9g15/6fag11/e6ff6fefffffa7ffff99ff7f80g32/ef90ffffd8ffffffff6ff1g20/2fff",
  "ffbfbfffffffff7fb3ffafdfffafffffbfbfff6ff8ffbffbg11/cff6fd5fffff3ffeffcfffffaff2ff6fff",
  "ff5g20/3ff5ffag11/eff2ffafffff2ff7ffbffbff7ff9ff3ff1g11/dff6ff4fffff9ff7f9fffffffffbg2",
  "9/3ff7ff7g11/7fb3ff7fffffbfffffbfbbff7fd5ffbfb9g22/d9ff7f89ffffffff2fffff7ff9ffffffff7",
  "f8g15/6feg15/2f9fffafafffbfffff7f89ff3ffdg22/ebg125/8ffffag12/9g10/9g12/dg28/afffff9ff",
  "fffbaffffb9g10/aeffffccffffebff"]

/-- Packed bitset 30 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask30 : Nat := sunMask% [
  "ff9fffff9bffbg50/bffffffffbg17/bfbg24/bg14/efffffeg43/bfffffffffeg37/dg17/eag22/eg29/e",
  "bg22/eag29/bg11/affeg32/eg17/eg23/bg17/efffffeffeffffffffeffffffffbg32/eg26/bg14/ag29/",
  "bg134/bg77/bffbg749/affffffffeffffffffbg41/effffffffeg14/afffffbg17/efffffbg10/bfffbg2",
  "9/bg25/bfffbg17/bfbg30/efffffeffeg53/bg23/bg20/eg200/bg13/afffffbg35/eg59/dg17/ceg16/e",
  "effffceffffffffefffffffcg33/ag29/ag11/efffffbg19/dfffffcg12/ag35/eg17/eg23/bg17/eg56/e",
  "g80/bg83/bg34/beffff9bg22/dg53/aag35/effffdg59/dg36/effffdfffffffffeffefffffaffag50/af",
  "fbfffffag44/bffff9fffffffffbg49/bfffffffffbg43/dg15/affffffffbg44/bfffffag17/bg26/bg12",
  "5/affffeg12/bg65/afffffbg16/ceffffebff"]

/-- Packed bitset 31 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask31 : Nat := sunMask% [
  "7fbfffff95ff7g77/7fbg18/7g10/bg59/bg41/bg17/bfffffb2g53/3g11/7ffffbbffffb2ffffbbg35/0f",
  "ffffcfffff3g23/dg14/eff6g23/0g17/cfffff6ffeffffffff9ffffffffbg59/bg14/5ffbff3g218/bg14",
  "/dffbffbg11/dg374/7g11/6ffcg44/6ff6ff3fffffefffffbffbffeffbfffff5g14/7ff7g248/7ff3ffff",
  "f0ff6ffeg14/7g29/6ffeffffffff6ffffffffbfffff5ff7ff3g11/cg14/7g11/bg29/3g19/bfff3fbg21/",
  "bfbg155/d5g20/7g29/eff7ff6feffffff7ffffddffffedg17/dg86/bfffffff9fffff8g41/effffffeg59",
  "/7ffffdfffffdffffff7g10/eeffffe7g11/dffffcg23/dg42/7ffffffffeff7g28/eg246/bg17/bg65/bg",
  "155/dffffdcg58/dg18/eg17/cg17/dfffffaff7ffeg44/eff2ffafffff2ff7g11/9g17/dff7g13/bfffff",
  "ffffbg47/7fb7ff7g11/bfbbffffddg35/dffffffff6fffff7ffbffffffff7g35/2fdfffafffffbg11/3ff",
  "dg22/eg126/bffffag12/bg23/dg34/9fffffbaffffb9g10/aeg10/efff"]

/-- Packed bitset 32 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask32 : Nat := sunMask% [
  "7ffffffff3ff3g32/7g17/bffffffffbg17/3g20/7g20/2g19/eg27/7fffff7fffff6g31/efff7feg17/eg",
  "23/eg29/eg23/eg42/2g11/3g23/7g17/6g23/3g17/efffff6ffeff7fffffbffffffffbffffffff7g41/2f",
  "fffffffbg14/7ffbff3g11/efffff7fffff7g212/bffbg749/bfffff7ff6g47/6ff6ffffffff6g14/3ff7f",
  "f3g38/bg29/bg29/bg17/bg158/7g53/7ff7ffffffff7g10/eg119/eg23/eg17/eg36/7g29/7g11/6fffff",
  "7g10/eeffffe7fffff7g10/eg33/bg29/ag11/eff7ffbg25/e7g245/bg83/bg41/bg11/bg64/eag161/aff",
  "2g29/bff7g14/eff2ffbfffffaff7g11/bff3ff3g14/7ff7g20/bg29/bff7g14/7fffff7g23/bg32/bffff",
  "ffff2fffff7ffbg44/bfffffag17/3g25/eg126/bffffeg12/bg65/afffffbg10/eeg10/efff"]

/-- Packed bitset 33 in the quad geo6r00pos x certificate. -/
noncomputable def certificateQuadGeo6R00PosXMask33 : Nat := sunMask% [
  "ff9fffffdg83/bg29/bg29/bg15/bfbg11/bfffffffffbfbg29/bg23/eeg40/ag11/ebg22/aaffffbg87/e",
  "ffeg23/eg17/efffffeffeffffffffaffffffffbg59/bg14/ag23/eg130/dfffffffffbg55/bg21/bfbbg1",
  "0/bg738/affffffffefffffeffbg41/effffffffeg11/effafffffbg11/efffffeg20/bg19/bfffffffffb",
  "g29/bfbg15/bfbg29/befffffeg32/bfffffafbg15/ag23/bfbg18/effffefffeg17/eg29/eg11/efffffe",
  "g125/bg13/8g41/efffefffffeg47/efcg17/cg17/eeffffeg17/cg33/bg29/ag11/efffffbg25/eg12/eg",
  "53/eg23/bg17/eg62/eg74/bg17/bg65/bg40/dg23/dg87/effeffffdfffffffffeg47/efdfffeg14/eg17",
  "/eg14/effefffffeffeg35/ag11/effaffafffffag14/bg34/bfffffffffbg49/bbffffffffbg59/efffff",
  "fffbg26/eg17/afffffag14/bffbg152/affffeg12/bg10/9g53/baffffbbg10/aeffffeeffffefff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R00PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R00PosXMask1
private noncomputable def m2 : Nat := (sunMask% ["g3600/"])
private noncomputable def m3 : Nat := (sunMask% ["g3600/"])
private noncomputable def m4 : Nat := (sunMask% ["g3600/"])
private noncomputable def m5 : Nat := (sunMask% ["g3600/"])
private noncomputable def m6 : Nat := certificateQuadGeo6R00PosXMask2
private noncomputable def m6c0 : Nat := certificateQuadGeo6R00PosXMask3
private noncomputable def m7 : Nat := certificateQuadGeo6R00PosXMask4
private noncomputable def m8 : Nat := (sunMask% ["g3600/"])
private noncomputable def m9 : Nat := certificateQuadGeo6R00PosXMask5
private noncomputable def m10 : Nat := certificateQuadGeo6R00PosXMask6
private noncomputable def m11 : Nat := (sunMask% ["g3600/"])
private noncomputable def m12 : Nat := certificateQuadGeo6R00PosXMask7
private noncomputable def m13 : Nat := certificateQuadGeo6R00PosXMask8
private noncomputable def m14 : Nat := certificateQuadGeo6R00PosXMask9
private noncomputable def m15 : Nat := certificateQuadGeo6R00PosXMask10
private noncomputable def m16 : Nat := certificateQuadGeo6R00PosXMask11
private noncomputable def m17 : Nat := certificateQuadGeo6R00PosXMask12
private noncomputable def m18 : Nat := certificateQuadGeo6R00PosXMask13
private noncomputable def m19 : Nat := certificateQuadGeo6R00PosXMask14
private noncomputable def m20 : Nat := certificateQuadGeo6R00PosXMask15
private noncomputable def m21 : Nat := certificateQuadGeo6R00PosXMask16
private noncomputable def m22 : Nat := certificateQuadGeo6R00PosXMask17
private noncomputable def m23 : Nat := (sunMask% ["g3600/"])
private noncomputable def m24 : Nat := certificateQuadGeo6R00PosXMask18
private noncomputable def m25 : Nat := (sunMask% ["g3600/"])
private noncomputable def m26 : Nat := (sunMask% ["g3600/"])
private noncomputable def m27 : Nat := certificateQuadGeo6R00PosXMask19
private noncomputable def m27c0 : Nat := certificateQuadGeo6R00PosXMask20
private noncomputable def m28 : Nat := (sunMask% ["g3600/"])
private noncomputable def m29 : Nat := certificateQuadGeo6R00PosXMask21
private noncomputable def m30 : Nat := certificateQuadGeo6R00PosXMask22
private noncomputable def m31 : Nat := certificateQuadGeo6R00PosXMask23
private noncomputable def m32 : Nat := certificateQuadGeo6R00PosXMask24
private noncomputable def m33 : Nat := certificateQuadGeo6R00PosXMask25
private noncomputable def m34 : Nat := certificateQuadGeo6R00PosXMask26
private noncomputable def m35 : Nat := (sunMask% ["g3600/"])
private noncomputable def m36 : Nat := certificateQuadGeo6R00PosXMask27
private noncomputable def m37 : Nat := (sunMask% ["g3600/"])
private noncomputable def m38 : Nat := certificateQuadGeo6R00PosXMask28
private noncomputable def m39 : Nat := certificateQuadGeo6R00PosXMask29
private noncomputable def m40 : Nat := certificateQuadGeo6R00PosXMask30
private noncomputable def m41 : Nat := certificateQuadGeo6R00PosXMask31
private noncomputable def m42 : Nat := certificateQuadGeo6R00PosXMask32
private noncomputable def m43 : Nat := certificateQuadGeo6R00PosXMask33
private noncomputable def m44 : Nat := (sunMask% ["g3600/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [9, 28, 45, 50, 73, 93, 104, 121, 134, 149, 161, 180, 197, 214, 235, 248, 263, 287, 292, 306,
    333, 338, 361, 379, 385, 414, 421, 437, 450, 464, 488, 504, 522, 531, 544, 570, 577, 597, 609,
    638, 652, 668, 681, 698, 710, 725, 744, 760, 777, 789, 804, 816, 847, 851, 865, 883, 906, 912,
    936, 952, 974, 990, 1007, 1023, 1034, 1054, 1057, 1075, 1100, 1107, 1133, 1147, 1165, 1182,
    1192, 1206, 1228, 1237, 1259, 1277, 1284, 1310, 1315, 1330, 1347, 1369, 1387, 1396, 1409,
    1436, 1447, 1457, 1487, 1489, 1504, 1526, 1549, 1554, 1582, 1587, 1607, 1622, 1643, 1661,
    1676, 1690, 1703, 1720, 1735, 1759, 1765, 1784, 1796, 1812, 1827, 1844, 1870, 1873, 1896,
    1906, 1933, 1941, 1963, 1974, 1985, 2011, 2023, 2040, 2062, 2065, 2093, 2098, 2115, 2140,
    2147, 2175, 2180, 2204, 2208, 2224, 2243, 2261, 2282, 2297, 2304, 2329, 2339, 2358, 2375,
    2397, 2413, 2426, 2435, 2448, 2473, 2480, 2508, 2522, 2542, 2546, 2570, 2581, 2601, 2623,
    2634, 2653, 2658, 2675, 2698, 2719, 2722, 2750, 2760, 2769, 2784, 2805, 2816, 2836, 2853,
    2877, 2890, 2897, 2925, 2928, 2952, 2969, 2982, 3001, 3021, 3032, 3040, 3057, 3072, 3103,
    3109, 3130, 3143, 3163, 3182, 3191, 3208, 3216, 3245, 3256, 3275, 3284, 3308, 3320, 3334,
    3346, 3372, 3381, 3402, 3421, 3436, 3441, 3459, 3472, 3502, 3518, 3522, 3539, 3564, 3582,
    3597, 3604, 3616, 3642, 3649, 3668, 3682, 3702, 3725, 3732, 3747, 3763, 3784, 3793, 3823,
    3828, 3847, 3859, 3886, 3896, 3919, 3934, 3945, 3963, 3976, 3984, 4010, 4018, 4036, 4063,
    4077, 4081, 4096, 4126, 4143, 4145, 4168, 4190, 4200, 4208, 4235, 4245, 4259, 4282, 4289,
    4314, 4321, 4342, 4364, 4372, 4396, 4403, 4420, 4439, 4460, 4474, 4484, 4507, 4517, 4537,
    4550, 4561, 4590, 4603, 4615, 4625, 4640, 4660, 4682, 4692, 4704, 4722, 4746, 4764, 4783,
    4790, 4810, 4819, 4846, 4852, 4872, 4883, 4896, 4919, 4928, 4948, 4965, 4991, 4992, 5008,
    5036, 5049, 5064, 5074, 5097, 5114, 5135, 5138, 5162, 5172, 5189, 5211, 5218, 5241, 5252,
    5266, 5291, 5302, 5327, 5336, 5351, 5371, 5387, 5397, 5419, 5430, 5449, 5468, 5476, 5495,
    5512, 5521, 5539, 5560, 5570, 5597, 5615, 5616, 5642, 5658, 5666, 5685, 5710, 5720, 5741,
    5753, 5765, 5780, 5802, 5818, 5834, 5855, 5871, 5882, 5895, 5915, 5926, 5940, 5962, 5983,
    5987, 6005, 6030, 6041, 6058, 6068, 6081, 6101, 6118, 6142, 6148, 6167, 6185, 6194, 6209,
    6237, 6250, 6269, 6284, 6289, 6313, 6326, 6349, 6352, 6369, 6387, 6408, 6423, 6446, 6457,
    6471, 6480, 6497, 6519, 6543, 6547, 6572, 6587, 6596, 6614, 6639, 6652, 6669, 6676, 6690,
    6712, 6730, 6739, 6757, 6773, 6794, 6803, 6823, 6842, 6855, 6878, 6889, 6897, 6916, 6939,
    6950, 6960, 6985, 7006, 7010, 7030, 7042, 7070, 7083, 7089, 7107, 7133, 7145, 7154, 7175,
    7199]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [7215, 7224, 7233, 7263, 7277, 7281, 7301, 7314, 7332, 7348, 7375, 7379, 7405, 7411, 7438, 7454,
    7459, 7481, 7489, 7511, 7528, 7548, 7566, 7574, 7590, 7610, 7626, 7646, 7658, 7664, 7682,
    7696, 7719, 7742, 7745, 7761, 7776, 7807, 7816, 7830, 7845, 7862, 7881, 7888, 7917, 7926,
    7937, 7965, 7969, 7985, 8005, 8028, 8041, 8048, 8078, 8082, 8109, 8126, 8128, 8149, 8169,
    8190, 8201, 8220, 8225, 8255, 8263, 8280, 8294, 8316, 8327, 8346, 8356, 8368, 8386, 8402,
    8426, 8436, 8456, 8476, 8483, 8501, 8515, 8528, 8554, 8569, 8578, 8602, 8620, 8628, 8649,
    8657, 8676, 8690, 8710, 8729, 8748, 8757, 8772, 8797, 8801, 8817, 8840, 8853, 8870, 8881,
    8904, 8921, 8931, 8948, 8961, 8988, 9005, 9019, 9031, 9044]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [9062]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 20 30 m2 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [9062]
private theorem eq3 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (4, 1, 1) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [9062]
private theorem eq4 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (4, 3, 1) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat := [9062]
private theorem eq5 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (4, 1, 3) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c6c0 : List Nat :=
  [9079, 9103, 54, 9113, 9124, 9146, 104, 9160, 9173, 9190, 9201, 9223, 9243, 9260, 9264, 9280,
    9309, 9320, 9336, 9354, 9374, 9382, 9406, 9409, 9431, 9453, 9457, 9476, 9491, 9517, 9521,
    9548, 9560, 9574, 9594, 9610, 9620, 9643, 9656, 9673, 9694, 9698, 9717, 9730, 464, 9744, 9767,
    9781, 9793, 9816, 9824, 9848, 9860, 9881, 9891, 9906, 9929, 9938, 9957, 9975, 652, 9993,
    10010, 10024, 10041, 10061, 10068, 10082, 10109, 10127, 10132, 1643, 10152, 1539, 10168, 1423,
    10177, 10193, 10212, 10225, 10248, 10270, 10282, 10302, 10310, 10323, 10350, 10361, 10372,
    10387, 10406, 10431, 10435, 10460, 10473, 10490, 10500, 10519, 10539, 10547, 1267, 10561,
    10576, 10592, 10618, 10629, 10641, 10669, 10676, 10700, 10710, 10723, 10741, 10758, 10779,
    10785, 10810, 10822, 10846, 10860, 10867, 10884, 10898, 748, 10915, 10933, 10950, 10967,
    10979, 11006, 11015, 11028, 11049, 11071, 11077, 11093, 11112, 11135, 11141, 11167, 11183,
    11196, 2623, 11213, 11218, 11241, 11257, 11275, 11292, 11308, 11325, 11337, 11354, 11360,
    11380, 11397, 11415, 11429, 11449, 11460, 11478, 11493, 11505, 11526, 11550, 11553, 3334,
    11574, 11592, 11615, 1941, 11629, 1985, 11636, 11660, 3436, 11677, 11692, 11701, 11724, 11728,
    11756, 11775, 11776, 11805, 11823, 11836, 11846, 11869, 11875, 11897, 11910, 11926, 11949,
    11961, 11972, 11996, 12014, 12028, 12036, 12059, 12078, 12084, 12099, 12117, 12142, 12156,
    12175, 12188, 12201, 12212, 12231, 12252, 12256, 12273, 12292, 12311, 12324, 12337, 12359,
    3504, 12368, 12385, 12408, 12426, 12434, 12451, 12478, 12483, 12498, 12526, 12541, 12549,
    12573, 12580, 12603, 12608, 12639, 12652, 12664, 12674, 12698, 12710, 12724, 12750, 12759,
    12779, 12785, 12804, 12819, 12835, 12859, 12871, 12881, 12910, 12912, 12935, 12949, 12973,
    12982, 12996, 13020, 13034, 13042, 13057, 13075, 13102, 13106, 13123, 13144, 13154, 13175,
    13188, 13207, 13219, 13244, 13262, 13274, 13286, 13300, 13321, 13334, 13352, 13372, 13376,
    13393, 2769, 13410, 13424, 13450, 13456, 13483, 13500, 13510, 13530, 13551, 13556, 13579,
    13594, 13604, 13626, 13644, 13656, 13673, 13692, 3032, 13706, 13722, 13731, 13759, 13771,
    13787, 13799, 13816, 13838, 13841, 13864, 13882, 13896, 13915, 13925, 13947, 13952, 13976,
    13994, 14000, 4239, 14026, 14039, 14053, 14065, 14089, 3178, 14100, 14120, 14143, 14151,
    14175, 14180, 14200, 14222, 14226, 14251, 14259, 14275, 14300, 14308, 14329, 14346, 14357,
    14370, 14394, 14405, 14430, 3604, 4413, 14444, 4460, 14448, 14477, 14484, 14500, 14517, 14533,
    14545, 14561, 14577, 14597, 14609, 14630, 14655, 14668, 14674, 14690, 14713, 14731, 14736,
    14760, 14777, 14799, 14810, 14816, 14832, 14854, 14867, 14881, 14899, 14914, 14943, 14947,
    14964, 14981, 14992, 15016, 15027, 15050, 15062, 15076, 15092, 15110, 15121, 15141, 15163,
    15169, 15198, 15209, 15222, 15233, 15250, 15264, 15291, 15306, 15316, 15341, 15348, 15360,
    15386, 15399, 15418, 15428, 15443, 15459, 15484, 15502, 15507, 15525, 15536, 15565, 15583,
    15599, 15602, 15619, 15639, 15656, 15677, 15681, 15710, 15726, 15731, 15744, 15762, 15790,
    15804, 15822, 15838, 15846, 15860, 15882, 15890, 15919]
private theorem eq6c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (2, -1, -1) (0, 1, 1) c6c0
  = m6c0 := by decide +kernel
private noncomputable def c6c450 : List Nat :=
  [15930, 15947, 15959, 15972, 15990, 16003, 5138, 16026, 16043, 16061, 16077, 16085, 16103,
    16121, 16132, 16149, 16166, 16181, 16197, 16214, 16234, 16253, 16264, 16279, 16289, 16314,
    16320, 16337, 16360, 16369, 5468, 16394, 16412, 16426, 16432, 16461, 16479, 16483, 16508,
    16522, 16534, 16558, 16569, 16585, 16607, 16620, 16639, 16640, 16667, 16683, 16697, 16704,
    16729, 16739, 16762, 16780, 16794, 16815, 16824, 16835, 16852, 16875, 16889, 16909, 16920,
    16936, 16951, 16972, 16989, 16996, 17013, 17027, 17045, 17064, 17084, 17092, 17115, 17125,
    17148, 17155, 17178, 17190, 17215, 17216, 17242, 17262, 17279, 17293, 17303, 17315, 17330,
    17359, 17363, 17387, 17402, 17408, 17438, 17455, 17463, 17472, 17493, 17519, 17528, 6543,
    17537, 6596, 6614, 17564, 17569, 17597, 17614, 17617, 17633, 17659, 17674, 6842, 17685, 17703,
    17715, 6853, 17735, 17751, 17769, 17788, 17801, 17817, 17829, 17851, 17871, 17875, 17901,
    7175, 17916, 17931, 17944, 17952, 17973, 17992, 18001, 18024, 18041, 18048, 18064, 18091,
    18105, 18122, 18136, 18144, 18172, 18189, 18193, 18220, 18238, 18242, 7481, 7489, 18264,
    18287, 18297, 18316, 18333, 18341, 18356, 18375, 18397, 18415, 7845, 18429, 18438, 18458,
    18472, 18487, 18509, 18525, 18528, 18544, 18572, 18587, 18596, 18620, 18626, 18640, 18665,
    18672, 18701, 18712, 18725, 18744, 18763, 18776, 18787, 18808, 18824, 18834, 18857, 18870,
    7888, 18881, 18910, 18914, 18940, 18945, 18971, 18985, 18998, 19021, 19036, 19053, 19059,
    8176, 8201, 19073, 19099, 19119, 19127, 19143, 19153, 19182, 19185, 19204, 19231, 19239,
    19259, 19264, 19280, 19298, 19321, 8386, 19342, 19355, 19366, 19378, 19395, 19420, 19438,
    19448, 19470, 19474, 19496, 19512, 19529, 19545, 19556, 19575, 19586, 19607, 19625, 19645,
    19657, 19664, 19691, 8729, 19708, 19712, 19734, 19745, 19765, 19778, 19799, 19817, 19829,
    19843, 19871, 19876, 19897, 19917, 19925, 19949, 19958, 19980, 19986, 20009, 20020, 20039,
    20050, 20065, 20086, 20098, 8803, 20123, 20135, 20154, 20162, 20185, 20203, 20222, 20224,
    20255, 20271, 20284, 20295, 20317, 20330, 20337, 20352, 20373, 20399, 20407, 20428, 20434,
    20456, 20464, 20488, 20500, 20523, 20537, 20552, 20564, 20587, 20595, 20619, 20625, 20649,
    20657, 20686, 20694, 20716, 20721, 20751, 20760, 20781, 20789, 20811, 20820, 20832, 20854,
    20879, 20880, 20896, 20926, 20929, 20946, 20967, 20989, 20995, 21018, 21026, 21054, 21057,
    21072, 21089, 21114, 21124, 21148, 21157, 21178, 21185, 21200, 21230, 21241, 21262, 21271,
    21280, 21306, 21318, 21337, 21354, 21360, 21380, 21402, 21423, 21435, 21447, 21464, 21480,
    21491, 21506, 21526, 21539, 21553, 21570, 21597, 21604, 21628, 21641, 21657, 21678, 21683,
    21707, 21725, 21739, 21755, 21761, 21784, 21792, 21812, 21830, 21849, 21856, 21877, 21892,
    21910, 21927, 21942, 21953, 21970, 21985, 22000, 22027, 22041, 22051, 22065, 22094, 22098,
    22116, 22137, 22149, 22160, 22180, 22204, 22208, 22225, 22245]
private theorem eq6c450 : m6c0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (2, -1, -1) (0, 1, 1)
  c6c450 = m6 := by decide +kernel
private theorem eq6 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (2, -1, -1) (0, 1, 1) (c6c0
  ++ c6c450) = m6 := (fastChain eq6c0 eq6c450)
private noncomputable def c7 : List Nat :=
  [22256, 22272, 22291, 22317, 22325, 22342, 93, 22367, 22375, 22391, 22414, 22430, 22438, 22451,
    22478, 22488, 22499, 22518, 22532, 22544, 22563, 22582, 22592, 22618, 22638, 22643, 22665,
    22679, 22698, 22715, 22733, 22743, 22762, 22778, 22798, 22801, 22824, 22838, 22859, 22864,
    22895, 22896, 22913, 22943, 22952, 22969, 22983, 22994, 23016, 23039, 23042, 23062, 23083,
    23102, 544, 23108, 23121, 23148, 23153, 23181, 23199, 23215, 23228, 23246, 23251, 1487, 23276,
    23290, 23308, 23320, 23340, 1582, 23344, 23372, 23384, 23407, 1315, 23413, 23427, 23445,
    23463, 23475, 23489, 23505, 23520, 23537, 23555, 23571, 1587, 23589, 1206, 23606, 23619,
    23643, 1554, 23661, 23666, 23694, 23706, 23717, 23728, 23745, 23761, 2546, 23791, 23794, 1139,
    23818, 23833, 23852, 23862, 23887, 2147, 23890, 23904, 23923, 23937, 23966, 23970, 23997,
    1896, 2522, 1961, 24002, 24028, 24036, 24049, 24066, 24090, 24111, 24115, 24129, 24158, 24175,
    24182, 24202, 24221, 24235, 24252, 24261, 2140, 3216, 24284, 24302, 24314, 24330, 24348,
    24354, 24383, 24387, 24411, 24431, 24435, 24448, 24466, 24489, 24510, 24514, 24540, 24547,
    24566, 24586, 24597, 24611, 24629, 24654, 24664, 4036, 24675, 24698, 3040, 24717, 24720,
    24736, 24757, 24770, 24789, 24811, 24824, 24840, 24860, 24869, 24888, 24904, 24918, 24937,
    24950, 24967, 24989, 24996, 25019, 25034, 25043, 25056, 25083, 25092, 25110, 25126, 25143,
    2339, 25164, 25170, 25185, 25202, 25225, 25240, 25253, 25271, 25282, 25311, 25319, 25337,
    25351, 25368, 25391, 25406, 25414, 25430, 25443, 25470, 25473, 25501, 25514, 25522, 25543,
    25567, 25573, 25588, 25603, 25627, 25632, 25650, 25674, 25691, 4615, 25698, 25712, 25742,
    25758, 25762, 25777, 25800, 25814, 25831, 25853, 25858, 25885, 25903, 25906, 25922, 25951,
    25963, 25981, 3191, 25986, 26004, 26029, 26047, 26063, 26065, 5539, 26092, 26098, 26124,
    26134, 26153, 5685, 26170, 26183, 26200, 26214, 26225, 26242, 26264, 26283, 26294, 26313,
    26322, 26350, 26359, 26372, 26390, 26415, 26416, 7199, 26443, 7226, 26457, 26466, 26486,
    26507, 26513, 26535, 26554, 26568, 26577, 26606, 26619, 26629, 26645, 26668, 7658, 26675,
    26699, 26712, 26723, 26748, 26756, 26776, 26789, 26809, 26827, 8578, 26842, 8698, 26853,
    26876, 26892, 26902, 26915, 26933, 26953, 26968, 26984, 27006, 27013, 8931, 27026, 27048,
    27066, 27074, 27088, 27113, 27129, 27144, 27153, 27175, 27188, 27200, 27217, 27233, 27261,
    27273, 27290, 27303, 27321, 27340, 27345, 27371, 27376, 27397, 27416]
private theorem eq7 : m6 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (4, -1, -1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat := [9062]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (8, -1, -1) (0, 1, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [27439, 27449, 27468, 27477, 27495, 27513, 27528, 27546, 27556, 27571, 27595, 27611, 27618,
    27634, 27655, 27667, 196, 180, 27691, 27696, 27712, 27736, 27749, 27763, 27781, 27795, 27811,
    27825, 27853, 27859, 27876, 27888, 27912, 27922, 27950, 27965, 27976, 1075, 27994, 28013,
    28018, 28042, 28062, 28077, 28086, 28098, 28117, 28129, 28146, 28160, 28190, 28193, 28218,
    28234, 28242, 28268, 28273, 28296, 28315, 28331, 28341, 28362, 28378, 28394, 28403, 28422,
    28432, 28457, 28469, 28493, 28496, 28523, 28541, 28553, 28574, 28584, 28594, 28612, 28628,
    28641, 28661, 28681, 3142, 28701, 28710, 28720, 28750, 28757, 28776, 28791, 28815, 28823,
    28836, 28855, 28878, 28880, 28903, 28920, 28933, 28953, 28975, 28990, 29007, 29009, 29026,
    29042, 29059, 29086, 29098, 29119, 29125, 29146, 29154, 29177, 29191, 29208, 29220, 29238,
    29248, 29271, 29293, 29305, 29320, 29332, 29349, 29365, 29390, 29405, 29414, 29424, 5818,
    29442, 29462, 29478, 29503, 29506, 29532, 29540, 29559, 29582, 29584, 29615, 29617, 29645,
    29661, 29671, 29686, 29704, 29712, 29730, 29753, 29769, 29785, 29797]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (8, -3, -3) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [28, 29812, 27439, 29839, 27468, 27495, 27477, 29849, 27912, 29864, 29882, 27655, 29901, 29906,
    180, 27634, 379, 421, 338, 27691, 27920, 27950, 27965, 29923, 29944, 287, 29962, 27795, 27811,
    29971, 29992, 30002, 668, 1075, 30024, 27876, 30039, 27825, 28129, 27859, 30050, 28457, 30071,
    30089, 28013, 30098, 28275, 30127, 28701, 28394, 28146, 30137, 30155, 30173, 30176, 28750,
    30197, 28776, 28878, 30218, 30231, 28933, 28523, 28234, 30253, 30267, 28315, 2952, 30286,
    30302, 30315, 28720, 28378, 30332, 30351, 28836, 30362, 28903, 2426, 28218, 28493, 30373,
    28990, 30391, 30411, 29026, 2719, 30426, 30437, 30459, 28296, 29119, 30472, 2897, 29146,
    29177, 29191, 30487, 29226, 28612, 4077, 29238, 29248, 28641, 30502, 29305, 30527, 29332,
    30540, 29349, 29365, 29405, 3143, 30552, 4280, 30565, 30585, 30592, 6916, 29540, 30614, 7070,
    30631, 30654, 7215, 30671, 30687, 7610, 30703, 8220, 29582, 30710, 30735, 30744, 30764, 30776,
    30792, 29617, 30813, 30823, 30843, 30857, 30864, 30882, 30910, 30923]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (8, -1, -3) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [9062]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (8, -3, -1) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [27439, 30930, 22272, 27458, 27449, 29823, 22325, 22340, 27495, 22367, 27477, 93, 29841, 27595,
    22393, 22375, 27513, 22414, 22438, 30954, 27546, 22478, 196, 22859, 27571, 180, 30974, 30985,
    31000, 27781, 31011, 31029, 27749, 287, 22618, 31045, 27691, 31056, 27922, 23102, 31086,
    31090, 31110, 29962, 31122, 23290, 22592, 31144, 27736, 27853, 28018, 27712, 31158, 22864,
    31174, 28146, 27611, 31197, 31209, 31217, 27876, 22778, 31236, 29923, 31255, 27825, 1025,
    27811, 31271, 23108, 27976, 31280, 31297, 23246, 1612, 31314, 27950, 30137, 23670, 28457,
    27763, 31339, 27888, 28086, 31349, 22798, 27618, 28750, 23475, 23904, 31367, 23520, 23062,
    31377, 31396, 31420, 31426, 28378, 23251, 31452, 27994, 31460, 31479, 31491, 31512, 31533,
    23427, 31540, 28218, 31555, 31573, 28117, 28710, 27859, 23852, 23042, 1487, 31599, 28757,
    31603, 31625, 23181, 30332, 31633, 31650, 31674, 31688, 28193, 31710, 31718, 29026, 28541,
    31728, 31747, 28553, 24510, 31760, 28296, 28574, 31789, 23798, 28681, 24261, 31799, 28362,
    23862, 2147, 28432, 23923, 31811, 23308, 31829, 31847, 28878, 23970, 31866, 31880, 28496,
    31890, 29009, 25271, 31911, 24036, 28268, 29086, 31929, 31946, 29125, 31960, 31982, 31996,
    2807, 32010, 32018, 3702, 32034, 25632, 29154, 28594, 24090, 32051, 25777, 28628, 32078,
    29320, 28661, 32080, 32096, 29349, 24175, 32123, 24996, 28701, 32142, 32156, 25056, 32170,
    32179, 32205, 32217, 28855, 25202, 32239, 32255, 3564, 29059, 25368, 25392, 29119, 32264,
    25430, 32286, 25470, 25567, 32299, 32306, 32330, 32345, 32362, 32377, 2836, 32399, 32406,
    32430, 29146, 32444, 29177, 29208, 29220, 32455, 28612, 4063, 28331, 4126, 29238, 24717,
    32476, 32488, 32500, 29293, 29305, 32519, 24811, 24840, 32535, 24869, 32545, 29332, 32569,
    32579, 29405, 3142, 24950, 32593, 29414, 24221, 25986, 26004, 32617, 32632, 32653, 32656,
    32679, 32691, 32710, 32724, 32749, 5615, 32766, 32770, 26212, 32797, 32813, 29442, 32821,
    26225, 32836, 32861, 32873, 32885, 29478, 32899, 32917, 29503, 32942, 26313, 29506, 32957,
    26668, 32960, 32978, 32992, 33023, 33038, 33051, 33064, 33075, 33097, 33116, 33124, 29615,
    33139, 33163, 33171, 33199, 33208, 33228, 33244, 27006, 29619, 33259, 33267, 29645, 27066,
    33287, 33308, 33317, 33337, 33359, 33360, 33385, 33404, 33419, 27129, 29686, 29706, 33432,
    29730, 30882, 27345, 27371, 33448, 33462, 27397, 33482, 33498, 33516, 29797]
private theorem eq12 : m6 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (4, -3, -3) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [29839, 22317, 33522, 27655, 27696, 33549, 33563, 22488, 22643, 33577, 22994, 33593, 27965,
    33604, 33623, 33635, 23211, 22896, 23463, 23121, 23489, 23505, 777, 33663, 23372, 33668,
    33684, 28776, 33700, 2522, 23791, 33727, 33743, 28720, 24284, 23445, 24466, 33757, 24540,
    24597, 33771, 33783, 33804, 25906, 33809, 33833, 33847, 23340, 2140, 23818, 23344, 23606,
    28077, 33869, 23153, 28190, 33887, 33898, 33916, 24383, 24514, 33930, 33946, 25473, 25501,
    25588, 33965, 33975, 33991, 34015, 34016, 25814, 24770, 24824, 34045, 24235, 34052, 34079,
    29532, 29540, 26606, 29584, 8578, 30764, 34095, 34100, 34112, 34133]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (8, -5, -5) (0, 1, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [2, 22317, 34152, 33522, 34166, 33549, 27696, 34184, 22488, 27655, 22643, 34201, 34218, 34235,
    34247, 34265, 30176, 33684, 777, 34279, 33663, 34303, 34307, 23791, 33645, 27955, 34331,
    33700, 34343, 34355, 34382, 34399, 33727, 33783, 34411, 34429, 33847, 34439, 34454, 24284,
    23818, 34477, 34481, 34510, 34519, 34543, 2305, 34557, 24566, 34570, 34588, 33804, 24770,
    34602, 34052, 34609, 6506, 34628, 34644, 34670, 26675, 29584, 34674, 34697, 34719, 34726]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (8, -7, -7) (0, 1, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [29839, 34201, 22643, 22488, 33549, 34750, 30176, 33623, 34279, 27965, 34753, 34783, 34786,
    34807, 34454, 23372, 22896, 34818, 33692, 33727, 34834, 28720, 34858, 1456, 28776, 34307,
    28933, 34867, 33645, 34893, 33743, 22733, 33847, 34909, 28190, 24383, 28234, 34916, 33775,
    33783, 33804, 34411, 34439, 24284, 23606, 34510, 34519, 33887, 34934, 28815, 2305, 34951,
    2522, 34974, 34557, 34976, 35001, 24566, 33975, 34570, 34588, 24824, 35011, 35032, 35055,
    34045, 4280, 30565, 34602, 35058, 34052, 35074, 35088, 6506, 29540, 35115, 35125, 35136,
    35159, 35183, 35192, 8578, 34674, 30764, 34697, 35201, 35223, 34100, 35247, 35252]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (8, -5, -7) (0, 1, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [2, 35267, 22317, 34152, 33522, 33549, 34184, 27696, 35286, 22643, 33577, 35305, 34247, 35313,
    777, 33635, 34235, 28160, 33700, 35337, 23791, 23211, 22992, 35352, 22733, 23463, 33668,
    35368, 33869, 33916, 34382, 3479, 23818, 34303, 35388, 34543, 34355, 34399, 25588, 35394,
    3663, 34588, 24597, 35420, 33804, 24770, 25906, 33809, 24989, 24235, 35436, 34052, 26200,
    34628, 29532, 29584, 35444, 35465, 34697, 35478, 34726, 34095]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (8, -7, -5) (0, 1, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [27439, 30930, 22272, 29839, 27468, 22317, 22325, 22342, 27495, 22367, 27477, 29849, 22430,
    22375, 22393, 22438, 22478, 22488, 35488, 180, 33623, 22544, 34753, 27691, 27611, 27634,
    27920, 33563, 22778, 28018, 33847, 27749, 421, 29962, 27965, 31573, 22896, 28146, 30176,
    35513, 22733, 27859, 27618, 23290, 33604, 1568, 27876, 287, 31144, 23246, 22618, 31209, 1075,
    23475, 22798, 27950, 35520, 31197, 31271, 31255, 35549, 28750, 27811, 29923, 31426, 23108,
    35562, 27825, 23670, 22592, 22969, 34454, 35580, 31452, 31512, 31314, 1487, 28086, 23520,
    31479, 35590, 22983, 31799, 28378, 30050, 34818, 31533, 28720, 1396, 23372, 23042, 35610,
    30173, 35621, 27888, 35644, 28190, 31377, 35662, 23427, 28003, 28234, 24510, 28273, 28117,
    2140, 24284, 32170, 23606, 912, 23937, 35666, 35682, 31540, 28218, 30098, 28553, 24514, 28268,
    28296, 24066, 25758, 34867, 3142, 24261, 30155, 34506, 28776, 23181, 35707, 31396, 35720,
    35737, 1759, 28836, 2522, 35758, 35765, 25271, 31911, 30426, 35789, 25368, 35807, 31789,
    35808, 28594, 34015, 24720, 35011, 24175, 30565, 30315, 28701, 35827, 2147, 32205, 35845,
    23413, 34934, 35856, 28815, 35879, 35902, 28855, 31847, 35914, 35924, 28878, 23970, 24383,
    28193, 25199, 35938, 25202, 31880, 28933, 29007, 29009, 29026, 28541, 2719, 30459, 35962,
    29059, 35972, 35994, 36009, 25392, 35001, 24566, 31996, 36022, 36037, 36050, 36070, 29146,
    36084, 24629, 24698, 24111, 29238, 24717, 33783, 24811, 24824, 34411, 24865, 36111, 35032,
    32096, 34045, 24996, 32156, 25056, 36124, 23308, 36138, 36145, 24354, 36174, 36176, 28493,
    32239, 30373, 30391, 36193, 31728, 31747, 36216, 29119, 25468, 25473, 25522, 36239, 25567,
    36247, 36257, 36286, 29125, 32330, 33975, 36293, 36318, 36335, 36347, 32362, 36357, 36369,
    29177, 36390, 36400, 29191, 29226, 36427, 36441, 29248, 25777, 29271, 36460, 36477, 29305,
    30527, 24840, 28661, 29332, 29365, 36492, 29405, 4280, 32617, 36500, 32656, 36523, 36530,
    36557, 36574, 32679, 32691, 32710, 29424, 30585, 36580, 36593, 36620, 36628, 36643, 36667,
    5818, 26212, 36678, 29442, 26225, 36690, 32836, 29462, 36704, 32885, 26281, 29503, 32942,
    26313, 6506, 26359, 34079, 36732, 29540, 32957, 36737, 36754, 36771, 36784, 30703, 36802,
    36819, 7917, 36844, 33064, 36861, 33116, 8578, 34674, 30744, 30764, 36873, 29615, 36884,
    35201, 26953, 8931, 33259, 27066, 36896, 36921, 36939, 36948, 36966, 36990, 36995, 37013,
    37025, 34100, 37052, 37060, 37080, 37094, 27129, 30823, 37114, 29661, 29671, 37132, 30857,
    29686, 29730, 30882, 27345, 27371, 37149, 29769, 29785, 30923, 37160, 29797]
private theorem eq17 : m6 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (4, -1, -3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [37170, 22256, 37188, 22291, 22414, 93, 29901, 29882, 379, 22499, 22859, 27655, 22582, 37201,
    22952, 22864, 22563, 37216, 37233, 22824, 37262, 23890, 29944, 23199, 37268, 30002, 37284,
    29992, 23571, 37303, 29906, 37324, 23340, 23344, 30197, 29864, 1585, 23489, 23505, 37337,
    30411, 24466, 25712, 25814, 22698, 23228, 23589, 23463, 23121, 30071, 37352, 4364, 30253,
    24036, 30267, 25391, 25426, 37371, 37383, 37393, 37408, 30472, 2897, 24597, 37429, 37455,
    37466, 24090, 3040, 24789, 25831, 30302, 37482, 26092, 26134, 37501, 37514, 37525, 30776,
    37546]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (8, -1, -5) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [37170, 29823, 37188, 27513, 22414, 29882, 30985, 22563, 27781, 37557, 27571, 22859, 93, 34786,
    27595, 34750, 31011, 37216, 34439, 27712, 22864, 37268, 37569, 31217, 37584, 34201, 34279,
    31090, 31174, 31110, 27853, 31674, 37337, 31045, 31000, 37324, 28710, 37602, 1456, 1622,
    37623, 23489, 31688, 37352, 4364, 33930, 37635, 33804, 23102, 34834, 37663, 27736, 1612,
    31339, 31599, 23923, 34909, 31603, 31811, 31367, 30253, 31555, 24036, 28574, 25430, 37665,
    37393, 37681, 37709, 32377, 37721, 37731, 24090, 28628, 32535, 28681, 32080, 32569, 37753,
    37770, 37780, 32821, 33051, 33075, 35192, 34697, 37804, 33199, 37814]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (8, -3, -7) (0, 1, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [37170, 22256, 37188, 27513, 22291, 37557, 29901, 34786, 34750, 29882, 379, 37828, 22499, 37840,
    27712, 37860, 37303, 31000, 37569, 22563, 31011, 37873, 37268, 37262, 37216, 31174, 37623,
    29992, 29906, 37201, 23340, 37337, 29944, 34834, 37324, 29864, 1585, 37899, 34909, 37904,
    37933, 37429, 25814, 22715, 22698, 30137, 23589, 37602, 1456, 37936, 1622, 23121, 37967,
    37972, 37352, 31555, 37987, 38003, 38030, 37393, 34916, 38047, 2897, 38059, 37455, 37466,
    38071, 38090, 38111, 24789, 38112, 38139, 32569, 30302, 34602, 37780, 37501, 37514, 30776]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (8, -1, -7) (0, 1, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [22256, 27513, 22291, 27546, 27571, 22414, 93, 22643, 27595, 27781, 22859, 37860, 22563, 22864,
    23062, 31045, 31000, 22582, 27712, 23215, 34834, 544, 27853, 777, 27736, 23818, 23463, 23121,
    38148, 23199, 23890, 23505, 23153, 23571, 38170, 22994, 27763, 23340, 28710, 23344, 31339,
    31599, 28432, 23904, 23489, 38185, 38197, 23445, 31688, 1896, 28496, 24466, 24036, 24597,
    28612, 24090, 24789, 28681, 23102, 22698, 30137, 23852, 23923, 28757, 30332, 31460, 23643,
    24435, 31555, 28574, 25391, 25430, 25588, 32399, 25632, 30472, 37731, 3938, 29208, 3040,
    28628, 25814, 29293, 24770, 32535, 25906, 32080, 32569, 38208, 24202, 24221, 24235, 38227,
    32770, 26170, 38244, 26606, 26668, 8426, 33124, 37546, 29712]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (8, -3, -5) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [38259, 27439, 22274, 27449, 22317, 22342, 27495, 22414, 27595, 93, 33522, 22451, 27546, 22478,
    196, 134, 27781, 22534, 176, 27528, 31000, 22815, 27556, 30985, 35305, 22643, 38275, 27611,
    33593, 27667, 22864, 31573, 38289, 22859, 34235, 28018, 27655, 38317, 27571, 38321, 22992,
    22733, 27825, 33577, 38339, 27618, 38367, 23102, 23211, 38383, 27942, 27712, 27736, 31314,
    27976, 38384, 38405, 23246, 35337, 31512, 35590, 38430, 33833, 22913, 23108, 27859, 23042,
    1612, 23062, 777, 31396, 28710, 38442, 31479, 38453, 23199, 22896, 23475, 23181, 28086, 23520,
    35313, 38467, 23571, 31420, 28362, 23661, 38495, 28129, 27853, 1025, 38508, 1100, 30332,
    38515, 28160, 38539, 38558, 33700, 38560, 38581, 28378, 28062, 23818, 28403, 23251, 31339,
    38593, 38620, 31674, 28218, 38637, 23791, 38647, 24036, 38661, 24514, 33930, 38685, 25351,
    38695, 38704, 24284, 23344, 38720, 38744, 38761, 23121, 23288, 38783, 33887, 38788, 23970,
    23643, 31866, 31718, 28496, 3479, 24466, 38800, 38822, 38837, 29059, 31760, 38852, 29086,
    38868, 25392, 28584, 29154, 38882, 28594, 38903, 28681, 24180, 31799, 3230, 38916, 1054,
    23852, 23862, 28750, 28432, 38943, 23904, 23266, 28757, 28878, 28903, 38958, 28953, 38963,
    29026, 31728, 29042, 38978, 33946, 38994, 29119, 32264, 39020, 31960, 39027, 32010, 32035,
    39046, 24654, 28612, 24090, 4143, 39067, 29248, 25777, 34016, 39080, 32078, 30525, 39100,
    28661, 24869, 39111, 39135, 39144, 1206, 31599, 23445, 39167, 39178, 39190, 24383, 28920,
    3372, 39201, 39224, 28990, 25253, 39238, 39259, 39266, 25271, 39287, 25319, 39303, 39316,
    39343, 36216, 25430, 39349, 25501, 39367, 39383, 25588, 39405, 39414, 33991, 39437, 39440,
    39469, 39486, 39502, 3663, 32377, 39507, 25632, 24597, 29177, 39527, 39542, 39561, 25742,
    29191, 29208, 39581, 29220, 32455, 39590, 39615, 32051, 35420, 24115, 32476, 39624, 25800,
    25814, 29293, 29305, 24770, 29320, 25906, 39646, 39653, 39677, 39694, 29390, 39698, 39715,
    24937, 39730, 24950, 24989, 32593, 39751, 29414, 24202, 24221, 25986, 29478, 39762, 39785,
    29506, 34628, 29532, 39802, 39808, 39835, 39850, 26606, 26668, 39857, 39886, 39892, 39910,
    39931, 39938, 33116, 29584, 39964, 35465, 29615, 26892, 34726, 33208, 34095, 29619, 27066,
    39983, 33308, 39996, 40011, 40020, 40033, 40057, 40065, 33404, 40091, 40103, 27175, 40116,
    40143, 40150, 40174, 27233, 40180, 40194, 27273, 34133, 29686, 29704, 33432, 27371, 27376,
    40221, 40236, 33482, 40246, 29785, 29797]
private theorem eq22 : m6 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (4, -3, -1) (0, 1, 1) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat := [9062]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (8, -5, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 20 30 m23 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [35267, 27458, 40266, 30930, 40276, 22367, 22438, 22375, 40294, 31011, 35286, 30974, 31029,
    33549, 40308, 31217, 31090, 29962, 27749, 31209, 31174, 40323, 31118, 24261, 31297, 40341,
    31540, 28193, 31710, 40352, 40374, 40386, 24510, 28268, 24175, 40409, 23670, 2147, 31349,
    31533, 40430, 40441, 28541, 31555, 28296, 28574, 32018, 24996, 33635, 35352, 31086, 33743,
    22798, 27763, 28117, 27876, 40458, 31452, 35388, 31460, 31650, 40465, 40480, 23427, 34382,
    34399, 31890, 29009, 31747, 32299, 40504, 40519, 2807, 40540, 23798, 28628, 33804, 32080,
    40548, 24967, 40562, 40581, 32917, 40597, 30631, 33064, 33139, 40621, 40625, 40642, 33360,
    40657, 40672, 40696, 40711, 40735, 29730, 40751, 27397, 40757]
private theorem eq24 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (8, -7, -3) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [9062]
private theorem eq25 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (8, -5, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat := [9062]
private theorem eq26 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (8, -7, -1) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c27c0 : List Nat :=
  [28, 27468, 40783, 22391, 29841, 22375, 22563, 40797, 40803, 40816, 22438, 40839, 22430, 180,
    9201, 40859, 9309, 22488, 40877, 40892, 29906, 40908, 40916, 27655, 40931, 248, 22715, 22778,
    287, 22499, 29901, 29864, 379, 22913, 22698, 9491, 9453, 27634, 35511, 421, 40947, 10109,
    27811, 668, 40969, 31271, 464, 40987, 522, 23108, 41007, 41022, 41039, 41054, 41071, 41072,
    1147, 22895, 23589, 41097, 1568, 41107, 1585, 41135, 23083, 41151, 29944, 30173, 847, 906,
    912, 41158, 23619, 41176, 29992, 22983, 10406, 10008, 22896, 41185, 35827, 41207, 30197, 744,
    30071, 31637, 41223, 35707, 30137, 24294, 23042, 41244, 23606, 41254, 804, 10950, 31348,
    41265, 10712, 23308, 41283, 41302, 10967, 2140, 41313, 1487, 1489, 41329, 41347, 29971, 28720,
    41365, 41377, 1192, 1075, 10082, 10152, 1396, 36124, 1228, 23666, 41400, 23246, 41419, 1690,
    11493, 36138, 2329, 23997, 41428, 41447, 11592, 30231, 41468, 30098, 41474, 24431, 35856,
    25092, 24314, 41495, 41504, 41524, 41540, 41564, 41583, 35924, 12980, 11572, 28013, 24383,
    12175, 41591, 41602, 41623, 12311, 25170, 2435, 35938, 2508, 41634, 41648, 25202, 30411,
    41666, 41690, 41704, 30426, 41727, 41734, 28275, 41756, 41771, 11403, 41782, 38059, 41803,
    41813, 41826, 14674, 41848, 2952, 12674, 37466, 41860, 2971, 14816, 41886, 41890, 41918,
    24720, 41929, 25814, 24757, 41944, 41958, 41969, 41995, 42001, 42027, 42042, 42058, 42078,
    11550, 34959, 42088, 30218, 31705, 2426, 42100, 42125, 42135, 42157, 42164, 28234, 31898,
    13042, 42187, 42199, 42219, 30253, 2719, 42237, 42246, 30437, 42267, 42287, 11337, 42297,
    42315, 42335, 42346, 13075, 42362, 13102, 42380, 42392, 42405, 35972, 24066, 36009, 42431,
    24547, 2750, 42444, 39437, 42460, 42473, 42480, 35808, 42505, 15418, 36369, 42515, 2897,
    13556, 42536, 42546, 42569, 42584, 42593, 24629, 42618, 42634, 37455, 3001, 42645, 42663,
    42682, 42689, 24698, 42714, 42735, 42748, 42762, 42769, 42794, 42815, 42830, 42836, 42863,
    25777, 42874, 42881, 42901, 24860, 14966, 42917, 42943, 42955, 42968, 42991, 12869, 42992,
    12883, 43009, 43035, 43041, 30302, 43061, 30127, 43076, 43091, 43114, 3320, 1961, 43121,
    43151, 43159, 37904, 25311, 43174, 43194, 28553, 43202, 43219, 43232, 30267, 43251, 43277,
    12498, 33965, 43285, 14386, 43309, 33975, 14405, 43316, 37681, 31982, 43340, 43348, 43363,
    36335, 3642, 36347, 43383, 43404, 43414, 43429, 43446, 43470, 43472, 14609, 3732, 36050,
    32035, 43499, 43512, 30472, 43527, 43544, 43552, 43578, 43591, 43606, 24111, 43617, 43642,
    43662, 24789, 30527, 24811, 24840, 43676, 43693, 35032, 43703, 43727, 43740, 12910, 43747,
    43769, 4280, 43785, 14180, 32239, 2698, 11756, 15318, 43794, 36293, 4519, 13410, 14533, 32001,
    43823, 13424, 4603, 36070, 43830, 43840, 28315, 43866, 24824, 4216, 43881, 43900, 43914,
    43927, 43946, 36574, 43964, 43973, 5114, 43995, 44008, 44021, 44042, 44059, 44067, 5172,
    44081, 5218, 44111, 44115, 44138, 44151, 44162, 44183, 44201, 44221, 44230, 44248, 44261,
    16264, 16289, 44281, 44298, 35077, 44315, 44324, 5521, 16479, 26092, 44337, 44352, 44377,
    16607, 44397, 44406, 44418, 44437, 36582, 44450, 44476, 44486, 44507, 44518, 44538]
private theorem eq27c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (2, 1, -1) (0, 1, 1)
  c27c0 = m27c0 := by decide +kernel
private noncomputable def c27c450 : List Nat :=
  [44558, 44573, 16875, 44584, 44593, 44609, 44637, 44642, 44656, 44673, 44697, 44704, 5882,
    44728, 44737, 36690, 44754, 5915, 5926, 44783, 44788, 44803, 44823, 6116, 6167, 44838, 44850,
    6237, 44877, 44882, 44908, 44917, 44932, 44947, 44960, 44976, 44995, 45018, 45025, 45055,
    45071, 6385, 45086, 45098, 45109, 45133, 45136, 45152, 45170, 45189, 45206, 45220, 45233,
    45251, 45264, 45280, 45306, 45319, 26368, 45332, 30592, 45356, 45360, 45378, 45395, 6669,
    6739, 45416, 45427, 6916, 45442, 45463, 45477, 45497, 45505, 45523, 45543, 45556, 26416,
    17829, 45576, 45586, 30631, 45600, 45622, 45639, 45659, 7226, 45664, 45684, 30671, 45703,
    45723, 45740, 45745, 45767, 45784, 45794, 45822, 45824, 45840, 45869, 45873, 45892, 45916,
    45932, 45936, 7389, 45964, 18220, 45968, 45998, 18224, 7454, 46000, 46020, 46033, 46049,
    26619, 46072, 46087, 46109, 46126, 18285, 46130, 46151, 46173, 46176, 46205, 46208, 46224,
    46243, 46262, 46283, 46299, 46310, 46335, 46341, 46353, 46382, 46396, 46412, 46421, 46440,
    8220, 46454, 46467, 46482, 46503, 46518, 46537, 46559, 19231, 46566, 46577, 19259, 46607,
    46622, 46627, 46653, 36861, 46666, 46680, 46692, 46708, 46726, 46742, 46753, 46770, 46798,
    46810, 46830, 46832, 8546, 46849, 46868, 26842, 8649, 46893, 46911, 46920, 46929, 46952,
    46963, 26876, 46982, 46997, 47016, 30776, 47031, 19817, 36873, 47041, 47056, 47081, 47092,
    26902, 47108, 47122, 47136, 47165, 47183, 47199, 35201, 8840, 47201, 47231, 47240, 47254,
    47278, 47294, 47311, 8931, 47319, 47331, 47354, 47370, 47379, 20271, 47394, 47412, 47428,
    47448, 47464, 47487, 47488, 47508, 47529, 21241, 47542, 47567, 47576, 47586, 47614, 27175,
    27188, 47620, 47645, 47663, 47665, 21480, 37114, 21524, 47689, 47696, 21597, 47715, 47736,
    47754, 21683, 47767, 47780, 21739, 47799, 47815, 47839, 27303, 47846, 47868, 47881, 47895,
    47915, 21856, 47922, 47947, 47967, 30910, 47968, 22000, 47995, 48007, 48019, 22027, 48046,
    22051, 48060, 48068, 48093, 22098, 48096, 48112, 48138, 30923]
private theorem eq27c450 : m27c0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (2, 1, -1) (0, 1, 1)
  c27c450 = m27 := by decide +kernel
private theorem eq27 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (2, 1, -1) (0, 1, 1) (c27c0
  ++ c27c450) = m27 := (fastChain eq27c0 eq27c450)
private noncomputable def c28 : List Nat := [9062]
private theorem eq28 : m27 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (4, 3, -1) (0, 1, 1) c28 =
  m28 := by decide +kernel
private theorem sp28 : fastSparse 20 30 m28 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [37170, 22256, 37188, 29839, 9103, 22272, 22367, 9146, 37828, 9124, 37303, 54, 37268, 27477,
    48151, 48161, 48180, 27920, 48204, 48222, 29882, 48233, 9162, 48247, 9280, 22798, 48268,
    27965, 35488, 37324, 9457, 48286, 22733, 9594, 9173, 22669, 9476, 37201, 48295, 31174, 9656,
    35549, 23427, 37337, 37262, 48313, 37233, 48333, 35644, 23520, 10785, 10519, 37602, 10041,
    23937, 37284, 10282, 48349, 10500, 48356, 28378, 27859, 22836, 28750, 48371, 30050, 23706,
    34454, 24261, 24284, 28394, 48391, 28146, 10867, 23148, 31847, 48413, 35765, 48426, 11354,
    12014, 37429, 14089, 48440, 32170, 30155, 34265, 48451, 10024, 10860, 37936, 37967, 48465,
    34934, 28815, 48480, 48496, 12078, 48517, 28933, 48531, 11213, 25271, 48557, 48568, 12036,
    13551, 48588, 36400, 14690, 48597, 14760, 48609, 38090, 12819, 48630, 14039, 1647, 23372,
    1622, 23121, 37352, 4364, 11553, 3436, 28990, 30391, 3459, 48653, 29009, 48665, 48685, 48701,
    24510, 12476, 48717, 48727, 13456, 48740, 13530, 48764, 48773, 36085, 48793, 14731, 48807,
    28594, 13644, 48831, 13656, 24717, 48838, 34015, 48856, 48873, 48881, 38112, 13896, 24865,
    25831, 36111, 48900, 48913, 29365, 24918, 29405, 24175, 3178, 24996, 48930, 48950, 48973,
    37482, 14147, 48977, 49005, 49020, 15990, 49030, 49050, 16063, 49061, 29438, 49077, 49100,
    49107, 36593, 49122, 49150, 16989, 49162, 26212, 36678, 19073, 30710, 49181, 19239, 37501,
    19342, 37514, 30744, 49197, 49202, 20009, 49221, 20026, 49232, 49251, 49266, 37080, 49289,
    49305, 49321, 49336, 37132, 30857, 21830, 49357, 49363, 49377, 21985, 49392, 49410, 49437,
    49440]
private theorem eq29 : m27 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (4, 1, -3) (0, 1, 1) c29 =
  m29 := by decide +kernel
private noncomputable def c30 : List Nat :=
  [45, 40267, 27439, 49462, 49478, 338, 49492, 263, 37569, 23199, 37557, 22952, 9938, 49506,
    49520, 49536, 49561, 34750, 49583, 49590, 597, 23340, 1447, 49612, 49627, 31695, 49642, 49655,
    2204, 49675, 11677, 11805, 49693, 24514, 13510, 49710, 25650, 49727, 38071, 49738, 49753,
    49766, 49787, 49793, 49823, 49837, 49855, 49868]
private theorem eq30 : m29 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (8, 3, -5) (0, 1, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [22340, 30930, 49462, 27439, 9241, 34786, 31009, 37557, 104, 37569, 27950, 9574, 34750, 1387,
    49885, 37873, 31799, 10460, 37623, 49890, 10700, 49912, 49612, 30459, 23340, 27876, 35610,
    37972, 31396, 35914, 49927, 11805, 11846, 49948, 12028, 49710, 25650, 38071, 33783, 49957,
    10435, 23475, 49969, 37933, 35789, 24514, 11325, 28296, 49990, 25758, 50007, 38139, 35011,
    50022, 50044, 28701, 16003, 16026, 36643, 37780, 17148, 50055, 20050, 50068, 50092, 50104,
    27129, 30823, 50120, 49823, 50131, 50148, 30882, 50160, 49855, 50191]
private theorem eq31 : m29 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (8, 1, -7) (0, 1, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [50201, 49462, 27439, 30930, 49478, 9241, 49492, 263, 31009, 37557, 338, 23199, 22952, 34750,
    49520, 1447, 104, 50216, 37873, 37623, 50232, 50254, 597, 50256, 50274, 10460, 49885, 10700,
    31695, 49612, 49693, 49890, 35610, 50292, 50317, 50334, 50350, 50355, 50371, 50395, 49948,
    49642, 3963, 1387, 23475, 50401, 50426, 37972, 49675, 50440, 50457, 37933, 11805, 28296,
    49710, 25650, 50478, 29177, 33783, 50007, 38139, 50022, 39737, 50485, 37780, 50510, 37525,
    50512, 50104, 50536, 30823, 49823, 50554, 50566, 50589, 50600, 50617, 40716, 49837, 50191,
    50629]
private theorem eq32 : m29 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (8, 3, -7) (0, 1, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [22342, 49462, 93, 27439, 263, 37557, 22414, 9241, 338, 22544, 27912, 9574, 23199, 9938, 1387,
    104, 22952, 30024, 1447, 10460, 23571, 9993, 23290, 10700, 35621, 10629, 27618, 23340, 10193,
    49912, 49693, 50653, 12028, 25650, 38071, 28701, 10435, 23475, 31695, 11677, 11701, 50671,
    37933, 11805, 11846, 24514, 11325, 28296, 12434, 13510, 24597, 49727, 49990, 4077, 33783,
    36427, 50007, 3142, 14065, 16003, 16026, 36643, 37525, 30792, 50068, 21178, 27129, 30823,
    29661, 30882, 50191]
private theorem eq33 : m29 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (8, 1, -5) (0, 1, 1) c33 =
  m33 := by decide +kernel
private theorem sp33 : fastSparse 20 30 m33 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [37170, 50201, 37188, 50673, 29839, 9146, 37828, 27439, 22367, 37303, 49462, 54, 48149, 50691,
    50706, 37268, 27920, 50732, 263, 50751, 31009, 29882, 49478, 27965, 50765, 48268, 9173, 50778,
    50785, 22798, 338, 50814, 50825, 50216, 34750, 34439, 450, 50834, 1054, 50858, 48286, 23427,
    410, 50865, 9656, 50893, 31174, 50897, 37201, 48333, 10899, 10810, 37324, 30024, 49583, 10282,
    49885, 23937, 49561, 50922, 23199, 50933, 30155, 50950, 1447, 10041, 50401, 50975, 50232,
    50985, 51006, 51023, 11110, 10867, 51029, 51055, 50334, 37233, 1019, 28042, 32170, 51064,
    30050, 48349, 936, 51078, 51097, 1387, 24284, 28146, 51116, 51120, 37602, 51141, 22836, 51155,
    51171, 48465, 37337, 2204, 51186, 51201, 50350, 51228, 51243, 35765, 51251, 48665, 11222,
    51273, 34454, 51288, 51298, 48391, 51320, 10727, 11135, 51337, 51355, 51369, 51376, 51398,
    51409, 48413, 51435, 51440, 50355, 48426, 51460, 51486, 51498, 51519, 51523, 51542, 51559,
    48588, 36400, 3963, 39543, 51577, 51584, 51603, 51630, 51639, 51659, 51667, 51683, 51701,
    28394, 34265, 48451, 28750, 48375, 1622, 23923, 50317, 51724, 48496, 51735, 51746, 30375,
    51769, 3459, 48653, 50440, 3472, 29009, 2098, 51787, 40374, 51797, 51811, 3554, 51824, 51852,
    51866, 48685, 49693, 11961, 51882, 12006, 51889, 51917, 51923, 51940, 51958, 51974, 36357,
    51990, 2837, 52008, 48764, 52024, 52042, 49642, 14731, 52056, 52068, 4168, 52095, 52111,
    52125, 29271, 14929, 50007, 38112, 38139, 24865, 50022, 48913, 52141, 49753, 52155, 48973,
    4873, 52168, 52188, 5008, 52199, 15990, 49030, 16063, 49766, 52210, 52229, 49083, 49100,
    52250, 52268, 52283, 50485, 52298, 52318, 50510, 52327, 37501, 37514, 52342, 30744, 52353,
    37525, 49202, 50512, 50536, 52377, 49321, 49823, 52386, 52410, 49336, 50566, 52418, 52443,
    52457, 52471, 30857, 40716, 49357, 52488, 49377, 49855, 49868, 52496]
private theorem eq34 : m27 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (4, 3, -3) (0, 1, 1) c34 =
  m34 := by decide +kernel
private noncomputable def c35 : List Nat := [9062]
private theorem eq35 : m34 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (8, 7, -5) (0, 1, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [52517, 9072, 22272, 9103, 9162, 27477, 37557, 49492, 52540, 33563, 22669, 50274, 35644, 37873,
    37623, 23520, 49948, 48233, 52559, 31197, 23706, 35549, 10669, 52574, 50371, 11354, 48568,
    48630, 24261, 34858, 27736, 11553, 28990, 48557, 50395, 38016, 14444, 39451, 52580, 52597,
    13456, 52616, 48773, 33783, 34015, 52628, 52643, 52671, 8282, 37080, 49289, 49305, 50554,
    52679, 52702]
private theorem eq36 : m34 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (8, 5, -7) (0, 1, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [9062]
private theorem eq37 : m34 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (8, 7, -7) (0, 1, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [45, 22256, 9103, 40267, 22272, 52704, 52733, 9162, 9457, 52745, 48161, 35644, 27477, 22665,
    52755, 52775, 50274, 9124, 49506, 49590, 52794, 52811, 24261, 1237, 950, 52831, 31847, 50371,
    13456, 13510, 48773, 52837, 52853, 52869, 52886, 8280, 49289, 52679]
private theorem eq38 : m34 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (8, 5, -5) (0, 1, 1) c38 =
  m38 := by decide +kernel
private theorem sp38 : fastSparse 20 30 m38 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [45, 22256, 52904, 29812, 9095, 22272, 50, 9124, 73, 93, 197, 22798, 22414, 52921, 27920, 338,
    22618, 9457, 263, 52937, 9264, 52957, 22592, 710, 22665, 22733, 9938, 577, 23340, 544, 9190,
    597, 22952, 23228, 10676, 23199, 30039, 50864, 49520, 48297, 23427, 23571, 29962, 52968,
    10810, 104, 652, 214, 31695, 52988, 950, 974, 10500, 24261, 10435, 10867, 10041, 48356, 51683,
    23344, 14760, 48432, 1387, 24284, 1447, 1607, 23923, 48465, 14731, 48597, 53006, 53018, 10127,
    10024, 23384, 53038, 23121, 23745, 53051, 51201, 53061, 53078, 31847, 53091, 12201, 11677,
    11213, 48643, 53117, 3504, 53125, 11292, 53147, 50653, 13510, 24597, 53159, 3896, 53175,
    36085, 14690, 4036, 13656, 53190, 13675, 4077, 53200, 53230, 53234, 24918, 38219, 53262,
    14039, 34045, 14065, 24996, 3191, 1643, 1549, 1423, 23372, 51141, 10212, 2175, 2204, 2282,
    53276, 53290, 23970, 30362, 53303, 12212, 23761, 3372, 3381, 3402, 53313, 1906, 28493, 1941,
    2534, 2546, 53333, 53359, 11196, 11692, 3459, 50671, 28541, 53372, 31747, 48701, 24466, 49693,
    24514, 53387, 12014, 53400, 25406, 53414, 53436, 12036, 25650, 49727, 4615, 48807, 49990,
    24650, 53455, 24664, 53456, 53481, 53497, 3032, 48913, 3103, 53509, 25906, 30540, 15525,
    24175, 3143, 30552, 14089, 24989, 53525, 24235, 3208, 53548, 16063, 53564, 53573, 5302, 49061,
    53598, 5449, 16394, 16461, 53615, 16585, 49122, 17047, 17064, 53630, 6005, 17537, 6842, 53638,
    6855, 53658, 29540, 7030, 7070, 7083, 53671, 17875, 26457, 26466, 18001, 8126, 53690, 8294,
    53697, 8386, 8436, 53720, 53738, 8578, 53752, 53768, 53787, 53802, 30792, 53811, 27013, 53824,
    53846, 53865, 27088, 21178, 21280, 53878, 49321, 53897, 49837, 49855, 53910, 22164, 49868,
    27416]
private theorem eq39 : m27 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (4, 1, -1) (0, 1, 1) c39 =
  m39 := by decide +kernel
private noncomputable def c40 : List Nat :=
  [9, 40278, 40267, 29839, 52745, 50691, 48247, 9261, 292, 53920, 306, 37262, 37201, 34750, 52733,
    333, 37303, 29882, 638, 28457, 53940, 52755, 698, 760, 53961, 9354, 53977, 53987, 35621, 1369,
    1554, 1676, 1054, 22836, 10193, 1526, 54011, 54023, 936, 3963, 134, 1330, 51288, 1661, 50933,
    54038, 1206, 54049, 1057, 1457, 30176, 23890, 1504, 1315, 54073, 54092, 30391, 54110, 24028,
    2877, 54127, 54141, 54146, 54163, 4660, 54180, 4200, 39737, 54200, 48930, 48973, 49050, 49766,
    54216, 54229, 54242, 54258, 7042, 7281, 54281, 8402, 8426, 54294, 54304, 54320]
private theorem eq40 : m39 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (8, 3, -1) (0, 1, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [9146, 29839, 48161, 48204, 22478, 48247, 9260, 27477, 22367, 22544, 54346, 49506, 22643, 30002,
    9848, 37262, 9574, 9594, 54362, 37284, 9162, 22638, 37201, 54376, 29882, 54387, 1554, 9280,
    31573, 53987, 34265, 10700, 35621, 28457, 10785, 9354, 27859, 10193, 1057, 10490, 37303, 9173,
    34454, 28378, 30155, 48451, 27882, 22838, 54049, 23290, 23520, 48480, 28933, 48531, 2877,
    25632, 48740, 13530, 14777, 48831, 24717, 51116, 10860, 30176, 48371, 37936, 23148, 11415,
    34934, 11553, 54403, 11629, 54424, 28990, 11701, 35765, 12368, 24028, 54439, 11805, 54456,
    11325, 12028, 54464, 48764, 29177, 48588, 36400, 13604, 28594, 36492, 29405, 3178, 48930,
    37482, 14151, 48977, 49005, 49030, 16003, 49050, 54495, 49100, 26214, 52886, 6572, 26443,
    30710, 49181, 19342, 54500, 49266, 20255, 27066, 37052, 27129, 30823]
private theorem eq41 : m39 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (8, 1, -3) (0, 1, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [37170, 37188, 37828, 52745, 9146, 29839, 48204, 48268, 50691, 52733, 40267, 49506, 27477,
    22367, 48247, 50732, 31573, 34750, 49561, 37201, 9162, 54397, 31174, 9173, 52775, 34454,
    50933, 1054, 22836, 936, 48480, 54512, 48313, 54531, 28378, 54038, 10860, 23290, 23148, 54023,
    34934, 28990, 30391, 2722, 54456, 52811, 54127, 3828, 50478, 48588, 36400, 24717, 39737,
    49753, 3178, 48930, 37482, 14147, 49005, 15990, 49030, 49050, 54495, 49766, 49793, 49100,
    8402, 49266, 49392, 54556]
private theorem eq42 : m39 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (8, 3, -3) (0, 1, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [9, 40278, 40267, 52745, 22451, 292, 22478, 9260, 53920, 22638, 22824, 306, 9162, 50732, 333,
    22643, 37201, 54376, 52733, 9698, 10785, 1526, 54565, 53940, 53987, 22838, 54576, 23148, 9354,
    1554, 1676, 27882, 10197, 23475, 54600, 2073, 54611, 54624, 1330, 1661, 1133, 1206, 54049,
    1057, 1504, 23904, 23290, 1315, 23520, 54654, 54092, 54110, 24028, 2877, 54671, 13530, 54163,
    24090, 3109, 54686, 12973, 49793, 54692, 5720, 26170, 26183, 32815, 54242, 54258, 7042, 54718,
    7281, 54727, 54281, 26776, 19470, 19474, 54739, 20255, 54753]
private theorem eq43 : m39 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (8, 1, -1) (0, 1, 1) c43 =
  m43 := by decide +kernel
private theorem sp43 : fastSparse 20 30 m43 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat := [9062]
private theorem eq44 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (2, -1, 1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private theorem sp44 : fastSparse 20 30 m44 maskTab R00.flagTab = true := by decide +kernel

private theorem done2 : Certified 19 29 dirs19 dirs29 (0,1,3) (4,3,3) (0,1,1) R00.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq2
    sp2
private theorem done3 : Certified 19 29 dirs19 dirs29 (0,1,3) (4,1,1) (0,1,1) R00.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (0,1,3) (4,3,1) (0,1,1) R00.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (0,1,3) (4,1,3) (0,1,1) R00.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq5
    sp5
private theorem done1 : Certified 19 29 dirs19 dirs29 (0,1,3) (2,1,1) (0,1,1) R00.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done5
private theorem done8 : Certified 19 29 dirs19 dirs29 (0,1,3) (8,-1,-1) (0,1,1) R00.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (0,1,3) (8,-3,-3) (0,1,1) R00.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (0,1,3) (8,-1,-3) (0,1,1) R00.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (0,1,3) (8,-3,-1) (0,1,1) R00.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (0,1,3) (4,-1,-1) (0,1,1) R00.union m6 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (0,1,3) (8,-5,-5) (0,1,1) R00.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (0,1,3) (8,-7,-7) (0,1,1) R00.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (0,1,3) (8,-5,-7) (0,1,1) R00.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (0,1,3) (8,-7,-5) (0,1,1) R00.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (0,1,3) (4,-3,-3) (0,1,1) R00.union m6 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (0,1,3) (8,-1,-5) (0,1,1) R00.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (0,1,3) (8,-3,-7) (0,1,1) R00.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (0,1,3) (8,-1,-7) (0,1,1) R00.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (0,1,3) (8,-3,-5) (0,1,1) R00.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (0,1,3) (4,-1,-3) (0,1,1) R00.union m6 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 19 29 dirs19 dirs29 (0,1,3) (8,-5,-1) (0,1,1) R00.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 29 dirs19 dirs29 (0,1,3) (8,-7,-3) (0,1,1) R00.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (0,1,3) (8,-5,-3) (0,1,1) R00.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (0,1,3) (8,-7,-1) (0,1,1) R00.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq26
    sp26
private theorem done22 : Certified 19 29 dirs19 dirs29 (0,1,3) (4,-3,-1) (0,1,1) R00.union m6 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done6 : Certified 19 29 dirs19 dirs29 (0,1,3) (2,-1,-1) (0,1,1) R00.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq6 done7 done12
    done17 done22
private theorem done28 : Certified 19 29 dirs19 dirs29 (0,1,3) (4,3,-1) (0,1,1) R00.union m27 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq28
    sp28
private theorem done30 : Certified 19 29 dirs19 dirs29 (0,1,3) (8,3,-5) (0,1,1) R00.union m29 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (0,1,3) (8,1,-7) (0,1,1) R00.union m29 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (0,1,3) (8,3,-7) (0,1,1) R00.union m29 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq32
    sp32
private theorem done33 : Certified 19 29 dirs19 dirs29 (0,1,3) (8,1,-5) (0,1,1) R00.union m29 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq33
    sp33
private theorem done29 : Certified 19 29 dirs19 dirs29 (0,1,3) (4,1,-3) (0,1,1) R00.union m27 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq29 done30 done31
    done32 done33
private theorem done35 : Certified 19 29 dirs19 dirs29 (0,1,3) (8,7,-5) (0,1,1) R00.union m34 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (0,1,3) (8,5,-7) (0,1,1) R00.union m34 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (0,1,3) (8,7,-7) (0,1,1) R00.union m34 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq37
    sp37
private theorem done38 : Certified 19 29 dirs19 dirs29 (0,1,3) (8,5,-5) (0,1,1) R00.union m34 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq38
    sp38
private theorem done34 : Certified 19 29 dirs19 dirs29 (0,1,3) (4,3,-3) (0,1,1) R00.union m27 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq34 done35 done36
    done37 done38
private theorem done40 : Certified 19 29 dirs19 dirs29 (0,1,3) (8,3,-1) (0,1,1) R00.union m39 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (0,1,3) (8,1,-3) (0,1,1) R00.union m39 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (0,1,3) (8,3,-3) (0,1,1) R00.union m39 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq42
    sp42
private theorem done43 : Certified 19 29 dirs19 dirs29 (0,1,3) (8,1,-1) (0,1,1) R00.union m39 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq43
    sp43
private theorem done39 : Certified 19 29 dirs19 dirs29 (0,1,3) (4,1,-1) (0,1,1) R00.union m27 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq39 done40 done41
    done42 done43
private theorem done27 : Certified 19 29 dirs19 dirs29 (0,1,3) (2,1,-1) (0,1,1) R00.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done29
    done34 done39
private theorem done44 : Certified 19 29 dirs19 dirs29 (0,1,3) (2,-1,1) (0,1,1) R00.union m0 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq44
    sp44
private theorem done0 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,0,0) (0,1,1) R00.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done6 done27
    done44

theorem complete : Certified 19 29 dirs19 dirs29 (0,1,3) (1,0,0) (0,1,1) R00.union 0 :=
  done0

end Sun273568.Quad.Geo6.R00.PosX
