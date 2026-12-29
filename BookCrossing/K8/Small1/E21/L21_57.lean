import BookCrossing.K8.Small1.E21.Cert
import BookCrossing.Cyclic.LocTest
namespace BookCrossing.K8.Small1.E21
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

noncomputable def l21_163 : LocC where
  n := 20
  N := 16
  t := 36
  K := 268435456
  k := 386920
  B := 11924752609
  E := [[], [], [], [2064, 2145, 2172, 2174, 4251, 6438], [2266, 2428, 4615], [], [1323, 1809, 1810, 3510, 3996, 6183, 6192], []]
  O := [0, 0, 0, 0, 6, 9, 9, 16]
  T := wide2 12 36 4 0 0xe6a1decb18c4f5490125997a48084d58dd5dffeb6f355097
  H := wide2 29 36 4 0 0x629f7bec2592995a0ea3bce2695c65fdaa7938c433b612e1cb709846ca8fefd1ec4d3889241c2098eeefa76642fd76b983665a5502c8533abf31
  oh := 0
  S := 322617137
  G := [⟨1, 19015, 16, wide2 16 36 4 0 0x240a28a259b64a4a31913d57675e77516ef991c500001b2f2f251de909641e1c, -4008, -4008⟩,
    ⟨1, 12762, 15, wide2 15 36 4 0 0x65809fd85ed99b2c1f44640da50b566d156fce9432f7c5a6883d00001bad, -2453, -2453⟩,
    ⟨1, 11541, 15, wide2 15 36 4 0 0x6044f72cdcd134a3faea2933d5be480000d91648e2f1f40fadf90dff3dcd, -427, -427⟩,
    ⟨1, 14991, 15, wide2 15 36 4 0 0x4966a16249e00009ee8926c3d6492647a4ad028704cf0c3efdf82317470f, 1287, 1287⟩,
    ⟨1, 21180, 16, wide2 16 36 4 0 0x30b36c3f12195f293f1028d54230906f7cc98ade48982d6f3d2b4f8900002bab, 439, 439⟩,
    ⟨1, 17147, 15, wide2 15 36 4 0 0x9d9ba8d2de5db0489437eea7fc00002880ee0b5836b794fa5372ea48ff70, 1804, 1804⟩,
    ⟨1, 7909, 15, wide2 15 36 4 0 0x166b0b8cc92378255ecbf5db9e000061861b9a50235932fca3e882ffc54d, 1109, 1109⟩,
    ⟨1, 22591, 16, wide2 16 36 4 0 0x84318bed68ba4cd3804b893797071754000025a19e7d964f567152a459f28eb8, -819, -819⟩]
  P := []
  u := 0
theorem k21_163 : l21_163.Ok 795 := LocC.okD_sound (by decide +kernel)
noncomputable def r21_163 : DC.LR := ⟨(40, 1, 470149659), (40, 1, 493197634), 100, l21_163.El false, fun _ => [], l21_163.Ol false, fun i => Nat.mul 215123 (dgt l21_163.t l21_163.T i), false⟩
noncomputable def r21_163m : DC.LR := ⟨(40, 1, 470149659), (40, 1, 493197634), 251, l21_163.El true, fun _ => [], l21_163.Ol true, fun i => Nat.mul 215123 (dgt l21_163.t l21_163.T i), false⟩
noncomputable def l21_164 : LocC where
  n := 20
  N := 16
  t := 36
  K := 268435456
  k := 386920
  B := 11924752609
  E := [[], [], [], [2064, 2145, 2172, 2174, 4251, 6438], [2266, 2428, 4615], [], [1323, 1809, 1810, 3510, 3996, 6183, 6192], []]
  O := [0, 0, 0, 0, 6, 9, 9, 16]
  T := wide2 12 36 4 0 0xe6a1decb18c4f5490125997a48084d58dd5dffeb6f355097
  H := wide2 29 36 4 0 0x629f7bec2592995a0ea3bce2695c65fdaa7938c433b612e1cb709846ca8fefd1ec4d3889241c2098eeefa76642fd76b983665a5502c8533abf31
  oh := 0
  S := 322617137
  G := [⟨1, 19015, 16, wide2 16 36 4 0 0x240a28a259b64a4a31913d57675e77516ef991c500001b2f2f251de909641e1c, -4008, -4008⟩,
    ⟨1, 12762, 15, wide2 15 36 4 0 0x65809fd85ed99b2c1f44640da50b566d156fce9432f7c5a6883d00001bad, -2453, -2453⟩,
    ⟨1, 11541, 15, wide2 15 36 4 0 0x6044f72cdcd134a3faea2933d5be480000d91648e2f1f40fadf90dff3dcd, -427, -427⟩,
    ⟨1, 14991, 15, wide2 15 36 4 0 0x4966a16249e00009ee8926c3d6492647a4ad028704cf0c3efdf82317470f, 1287, 1287⟩,
    ⟨1, 21180, 16, wide2 16 36 4 0 0x30b36c3f12195f293f1028d54230906f7cc98ade48982d6f3d2b4f8900002bab, 439, 439⟩,
    ⟨1, 17147, 15, wide2 15 36 4 0 0x9d9ba8d2de5db0489437eea7fc00002880ee0b5836b794fa5372ea48ff70, 1804, 1804⟩,
    ⟨1, 7909, 15, wide2 15 36 4 0 0x166b0b8cc92378255ecbf5db9e000061861b9a50235932fca3e882ffc54d, 1109, 1109⟩,
    ⟨1, 22591, 16, wide2 16 36 4 0 0x84318bed68ba4cd3804b893797071754000025a19e7d964f567152a459f28eb8, -819, -819⟩]
  P := []
  u := 0
theorem k21_164 : l21_164.Ok 797 := LocC.okD_sound (by decide +kernel)
noncomputable def r21_164 : DC.LR := ⟨(40, 1, 470149659), (40, 1, 493197634), 101, l21_164.El false, fun _ => [], l21_164.Ol false, fun i => Nat.mul 215123 (dgt l21_164.t l21_164.T i), false⟩
noncomputable def r21_164m : DC.LR := ⟨(40, 1, 470149659), (40, 1, 493197634), 252, l21_164.El true, fun _ => [], l21_164.Ol true, fun i => Nat.mul 215123 (dgt l21_164.t l21_164.T i), false⟩
noncomputable def l21_165 : LocC where
  n := 20
  N := 16
  t := 36
  K := 268435456
  k := 436460
  B := 11948721659
  E := [[], [], [4250, 6192, 6430, 6431, 6435, 6436, 6437], [], [2211, 2212, 2266], [974, 5348, 5429, 5454, 5455, 5456], [], []]
  O := [0, 0, 0, 7, 7, 10, 16, 16]
  T := wide2 12 36 4 0 0x97d5d58d355b6fffe84d48097a901cb11de2598c4e6af54
  H := wide2 29 36 4 0 0x9e05c6dbc07a7624e588272a3fcb16eb6ea92f777a721b1b75f1a91e9c8181121b8c5f26d93b2554ffc30e480905e9b7c41ded9b80a7cb427692
  oh := 0
  S := 331397339
  G := [⟨1, 12526, 15, wide2 15 36 4 0 0x4abe298550c9da443e883ddcabbfc86df355fc0001e12a89494d07801ff4, -3018, -3018⟩,
    ⟨1, 10073, 15, wide2 15 36 4 0 0xa0b1052c903a309a3b8a7b80000b5753056d6255f3572382c462c46f2f7e, 122, 122⟩,
    ⟨1, 18072, 16, wide2 16 36 4 0 0x15811c670190000016e81b889ac05f4248e131b74888358a50f8581b25a039df, -4152, -4152⟩,
    ⟨1, 10679, 15, wide2 15 36 4 0 0x5f61e1c90868ea07202055d658895a44f9241ac1c197903897ac3354, 1551, 1551⟩,
    ⟨1, 18257, 15, wide2 15 36 4 0 0x7411a31c00054e76c6cdcbf10df415c3732866676b9c4a2714f241b9bb2b, 2197, 2197⟩,
    ⟨1, 21691, 16, wide2 16 36 4 0 0x848aa7ce9c688d9830284aa4287f0592000073ff89237ced659586d165fb808d, 2984, 2984⟩,
    ⟨1, 21339, 16, wide2 16 36 4 0 0x3fb819cd2c645adc7c256f0960f39dec1cf461a54bf0269e354a18f55c80, -2929, -2929⟩,
    ⟨1, 12485, 15, wide2 15 36 4 0 0x500ce1791e98e4a6a0f0144f9e8c2e0000a3726e144ba2dce91e082db73c, -5741, -5741⟩]
  P := []
  u := 0
theorem k21_165 : l21_165.Ok 1047 := LocC.okD_sound (by decide +kernel)
noncomputable def r21_165 : DC.LR := ⟨(40, 1, 470149659), (40, 1, 493197634), 125, l21_165.El false, fun _ => [], l21_165.Ol false, fun i => Nat.mul 215123 (dgt l21_165.t l21_165.T i), false⟩
noncomputable def r21_165m : DC.LR := ⟨(40, 1, 470149659), (40, 1, 493197634), 276, l21_165.El true, fun _ => [], l21_165.Ol true, fun i => Nat.mul 215123 (dgt l21_165.t l21_165.T i), false⟩
noncomputable def l21_166 : LocC where
  n := 20
  N := 16
  t := 36
  K := 268435456
  k := 412063
  B := 11937388713
  E := [[], [], [123, 124, 125, 129, 130, 368, 2310], [], [4294, 4348, 4349], [1104, 1105, 1106, 1131, 1212, 5586], [], []]
  O := [0, 0, 0, 7, 7, 10, 16, 16]
  T := wide2 12 36 4 0 0xffeb6f35558dd5d09797a48084df54e6a8c42591decb1901
  H := wide2 29 36 4 0 0x6261e4d38219bb647cb8ed2ee86067ea70bcce71a33a02d0d0f1cdd0db89d167cb09677c997222d4dcaf3ea7f90d4ec287b395ad28f50de338c9
  oh := 0
  S := 329017550
  G := [⟨1, 16063, 15, wide2 15 36 4 0 0x52e6ceaa162999d0b42598f0ca6644a45d4a0400038b0a8f48368e1da786, -3629, -3629⟩,
    ⟨1, 11460, 15, wide2 15 36 4 0 0x56b4669c54c2365c672a20071880006ffd5d830f7b656572cb98c59db19a, -751, -751⟩,
    ⟨1, 20162, 16, wide2 16 36 4 0 0x6e816b10332f00001d50091aa818899d5d9a2c0947a246e827303aa9334b3974, -2822, -2822⟩,
    ⟨1, 6781, 15, wide2 15 36 4 0 0x73a0001de60da696e2799823a1ebd40006f59ec53ffa45470d08f8fb07c, 3270, 3270⟩,
    ⟨1, 16717, 15, wide2 15 36 4 0 0xacfbddc02f3b7ea3bba3d87cf1f629c498d9ad7f0950b3896d3040002257, 672, 672⟩,
    ⟨1, 19839, 16, wide2 16 36 4 0 0x4a6e76777be6ae068ad891000f020000013a7d026cbb494e540e7d995431782c, 3182, 3182⟩,
    ⟨1, 14026, 15, wide2 15 36 4 0 0x8389b483d18000264679bde8c2763f14c3dde31858d078728714593c3eb, -2940, -2940⟩,
    ⟨1, 13176, 15, wide2 15 36 4 0 0x912337a9e12967f9cbafff59309fc100009842b6fd0533876a3d4b38bd6e, -3857, -3857⟩]
  P := []
  u := 0
theorem k21_166 : l21_166.Ok 1139 := LocC.okD_sound (by decide +kernel)
noncomputable def r21_166 : DC.LR := ⟨(40, 1, 470149659), (40, 1, 493197634), 144, l21_166.El false, fun _ => [], l21_166.Ol false, fun i => Nat.mul 215123 (dgt l21_166.t l21_166.T i), false⟩
noncomputable def r21_166m : DC.LR := ⟨(40, 1, 470149659), (40, 1, 493197634), 295, l21_166.El true, fun _ => [], l21_166.Ol true, fun i => Nat.mul 215123 (dgt l21_166.t l21_166.T i), false⟩
noncomputable def l21_167 : LocC where
  n := 20
  N := 15
  t := 36
  K := 268435456
  k := 143170
  B := 11827812791
  E := [[861, 3075, 3077, 5235], [4414], [], [1209, 1210, 3393, 3397, 3399, 5583, 5585], [], [5836], [3618, 4347], []]
  O := [0, 4, 5, 5, 12, 12, 13, 15]
  T := wide2 12 36 4 0 0x65d4c200da80d5cffeee08c7d2ab173820af661ffb054
  H := wide2 29 36 4 0 0x4393e76a2131f6f36e7dd194ffbac466c0aea5b395492b426989f82d23c8fa6206513d358fc4aeea6ed36f4b973c8c5b81f64ade5ed30
  oh := 0
  S := 334518855
  G := [⟨1, 8750, 15, wide2 15 36 4 0 0x94620ca9b3b25ee9029cb432ad60433ca40001d9809a865587031726, -892, -892⟩,
    ⟨1, 10906, 15, wide2 15 36 4 0 0xfcc46578000e03ed461a563959c55bad134b62f923a5ea5e87fd2485, 2092, 2092⟩,
    ⟨1, 7183, 15, wide2 15 36 4 0 0xf23cb9c82726494e233711e4107d316b82515151c0000e584e5683dc, 3372, 3372⟩,
    ⟨1, 20132, 16, wide2 16 36 4 0 0x45e651da0000760953d52a9881015456573f71924e6284da7c1b62598ab6, 3224, 3224⟩,
    ⟨1, 21970, 16, wide2 16 36 4 0 0x695a176ab3bf49a61fdd4b49548936113ddc505a4d2538083edc0000361b, -820, -820⟩,
    ⟨1, 23194, 15, wide2 15 36 4 0 0x18e3acd376a6559d1b2e78880001cc71cd5d5ce075d99dcf8a1d472ad, -3312, -3312⟩,
    ⟨1, 17601, 15, wide2 15 36 4 0 0x16ae256de6dfc86761aaa4bcb37fe10dddaf8fd3420000b2e105a874e, -464, -464⟩,
    ⟨1, 14274, 16, wide2 16 36 4 0 0x711b55fb00007d19855b9336702173a377937d6952be0c17503735b9002b, 2363, 2363⟩]
  P := []
  u := 0
theorem k21_167 : l21_167.Ok 861 := LocC.okD_sound (by decide +kernel)
noncomputable def r21_167 : DC.LR := ⟨(40, 1, 470149659), (40, 1, 493197634), 105, l21_167.El false, fun _ => [], l21_167.Ol false, fun i => Nat.mul 193760 (dgt l21_167.t l21_167.T i), false⟩
noncomputable def r21_167m : DC.LR := ⟨(40, 1, 470149659), (40, 1, 493197634), 256, l21_167.El true, fun _ => [], l21_167.Ol true, fun i => Nat.mul 193760 (dgt l21_167.t l21_167.T i), false⟩
noncomputable def l21_168 : LocC where
  n := 20
  N := 15
  t := 36
  K := 268435456
  k := 612032
  B := 12013296377
  E := [[], [], [1811, 6183, 6184, 6185], [], [], [1970, 2697, 3167, 3428, 4157, 4886, 6344], [5454, 6183, 6192, 6435], []]
  O := [0, 0, 0, 4, 4, 4, 11, 15]
  T := wide2 12 36 4 0 0x46100ab5fbd3eb8ede8e0affceec32db183cffe16ef76
  H := wide2 29 36 4 0 0x3e12f51659fd14cd5920f2706b3d3276978295645cfad775bed684f6aa31bcb49d77a45e4a178c438103a17b0f5c03e7016f34c97e14d
  oh := 0
  S := 327202714
  G := [⟨1, 14321, 15, wide2 15 36 4 0 0xacb69543d18550b370e801d07ea8579ed534a44f20dbc17780000b34, -1617, -1617⟩,
    ⟨1, 13273, 16, wide2 16 36 4 0 0x31d809d8211c49bc2be614411e9d543b820145e0382e06c80eec0000088c, -2261, -2261⟩,
    ⟨1, 17280, 16, wide2 16 36 4 0 0x57662c80189500004fd67d0b83d63a87455473a35dd61a79287b287723b0, -1235, -1235⟩,
    ⟨1, 14292, 15, wide2 15 36 4 0 0x9c566370afbbab20000441ba7620327f491dd9d14b77bba1ebdde8e1, 73, 73⟩,
    ⟨1, 18488, 15, wide2 15 36 4 0 0x1c750000584e811b4b72298f810c615657ae31585e73032774a33bb5a, 3056, 3056⟩,
    ⟨1, 20399, 16, wide2 16 36 4 0 0x65955bc76f5b69c0481e5c1400001a0945b4416c382a770e8ad05fb28868, 495, 495⟩,
    ⟨1, 16105, 16, wide2 16 36 4 0 0x5ea22d1b39a702387565516d5e2d8fa7347f677370020000123100fc1908, -802, -802⟩,
    ⟨1, 17962, 15, wide2 15 36 4 0 0x1aa064c623c90c9decffe4e625e998d3a4790bf61010f835fc4340000, -4502, -4502⟩]
  P := []
  u := 0
theorem k21_168 : l21_168.Ok 966 := LocC.okD_sound (by decide +kernel)
noncomputable def r21_168 : DC.LR := ⟨(40, 1, 470149659), (40, 1, 493197634), 113, l21_168.El false, fun _ => [], l21_168.Ol false, fun i => Nat.mul 222287 (dgt l21_168.t l21_168.T i), false⟩
noncomputable def r21_168m : DC.LR := ⟨(40, 1, 470149659), (40, 1, 493197634), 264, l21_168.El true, fun _ => [], l21_168.Ol true, fun i => Nat.mul 222287 (dgt l21_168.t l21_168.T i), false⟩
noncomputable def l21_169 : LocC where
  n := 20
  N := 14
  t := 36
  K := 268435456
  k := 575341
  B := 12006612490
  E := [[1194, 1195], [], [122, 125], [5836, 6322], [], [377, 1106, 1833, 1834, 4021, 6207, 6209], [], [6481]]
  O := [0, 2, 2, 4, 6, 6, 13, 13]
  T := wide2 12 36 4 0 0x3ece52ceba1ecb7ad9f0587fffe0093844f80e709b
  H := wide2 29 36 4 0 0x1e521be6e98b9f577eb5a7bed06025d584a80fd9ccac74a78d946f36bfd6b5cae92f551be81b737ebe9aea6db3d778ad9f587b
  oh := 0
  S := 318067134
  G := [⟨1, 18966, 16, wide2 16 36 4 0 0x6ace8e49acc9988f9e3fac8a996ea6110000094769386dcd10fb2b3d, 5061, 5061⟩,
    ⟨1, 18451, 16, wide2 16 36 4 0 0x278032bf4acb2e2f28da308b672765a2747d85f94ec93b940ebf0000, -1592, -1592⟩,
    ⟨1, 13561, 15, wide2 15 36 4 0 0x1087825c091248ba429ba2c0000b7f9d2ab9803dc4bed614e4083, -2775, -2775⟩,
    ⟨1, 20159, 15, wide2 15 36 4 0 0x305300006246018803b345a216c40be7906d2861d1451b6197f24, -3742, -3742⟩,
    ⟨1, 16019, 15, wide2 15 36 4 0 0x1b868568f17083a358678cc09772ef032e6d46c7d15f40001025, 4097, 4097⟩,
    ⟨1, 13980, 15, wide2 15 36 4 0 0x21f9d1b749311d6a75d00001e89098dcbd3fa67c9d7f1191c42f1, 320, 320⟩,
    ⟨1, 16952, 16, wide2 16 36 4 0 0x36d82081000025c511ea102a4e2b043078c7858c25b81cf21e813278, -4146, -4146⟩,
    ⟨1, 13367, 15, wide2 15 36 4 0 0x1e3700001f38b1e1bdc16ac1c6489f5a224ef55fd6ce10f27a1ea, -5591, -5591⟩]
  P := []
  u := 0
theorem k21_169 : l21_169.Ok 1195 := LocC.okD_sound (by decide +kernel)
noncomputable def r21_169 : DC.LR := ⟨(40, 1, 470149659), (40, 1, 493197634), 146, l21_169.El false, fun _ => [], l21_169.Ol false, fun i => Nat.mul 217938 (dgt l21_169.t l21_169.T i), false⟩
noncomputable def r21_169m : DC.LR := ⟨(40, 1, 470149659), (40, 1, 493197634), 297, l21_169.El true, fun _ => [], l21_169.Ol true, fun i => Nat.mul 217938 (dgt l21_169.t l21_169.T i), false⟩
noncomputable def l21_170 : LocC where
  n := 20
  N := 13
  t := 36
  K := 268435456
  k := 137757
  B := 11818560323
  E := [[25, 1130, 4399, 5503, 5504], [], [], [], [3318], [40, 2201, 4386, 4387, 4388, 4414, 4415], [], []]
  O := [0, 5, 5, 5, 5, 6, 13, 13]
  T := wide2 12 36 4 0 0x95e00f88167db8cf209d200a6cbe34ffed335e0
  H := wide2 29 36 4 0 0x1261179e95b6d71cc0309e67818c4539b6721979d75447384ba26c4cb50eb6b8567b217ee3fbb92d1e1b568f169dc84
  oh := 0
  S := 331400738
  G := [⟨1, 29777, 16, wide2 16 36 4 0 0xb27fb5c698d9b22bc977b89bc916000080da8961a2e55b03ae52, 5275, 5275⟩,
    ⟨1, 18890, 15, wide2 15 36 4 0 0x18f2826c8274d210f6b6471714f8afd2bdf1083bc14340000, -4423, -4423⟩,
    ⟨1, 15500, 15, wide2 15 36 4 0 0x163c7c6af1f48150966dbcefe928211d84dc5144bdbe4, -3057, -3057⟩,
    ⟨1, 15040, 15, wide2 15 36 4 0 0x96b430341b1c81d31d626ea708b622271138cdf5fd01f, -1908, -1908⟩,
    ⟨1, 17573, 16, wide2 16 36 4 0 0x301e076a176823f62ef816c5368e951a2f17471318e5000019ec, -2031, -2031⟩,
    ⟨1, 15627, 15, wide2 15 36 4 0 0x5c5658fb536af318000409350f23a6367549e3aae599bcd41, 313, 313⟩,
    ⟨1, 21545, 16, wide2 16 36 4 0 0x3bc02fff53ea3c8f2fb576e119ee6e0d43780000347628589b55, -3619, -3619⟩,
    ⟨1, 8246, 15, wide2 15 36 4 0 0x4cdad21e1a81e38080674f809db2df2f5c91d0339b9f6, -3393, -3393⟩]
  P := []
  u := 0
theorem k21_170 : l21_170.Ok 157 := LocC.okD_sound (by decide +kernel)
noncomputable def r21_170 : DC.LR := ⟨(40, 1, 470149659), (40, 1, 493197634), 44, l21_170.El false, fun _ => [], l21_170.Ol false, fun i => Nat.mul 224276 (dgt l21_170.t l21_170.T i), false⟩
noncomputable def r21_170m : DC.LR := ⟨(40, 1, 470149659), (40, 1, 493197634), 195, l21_170.El true, fun _ => [], l21_170.Ol true, fun i => Nat.mul 224276 (dgt l21_170.t l21_170.T i), false⟩
noncomputable def l21_171 : LocC where
  n := 20
  N := 13
  t := 36
  K := 268435456
  k := 604555
  B := 12012074032
  E := [[1115, 5489], [], [], [4348, 4349, 6481], [1104, 1106, 1131, 1212, 3399, 5505, 5586], [], [5836], []]
  O := [0, 2, 2, 2, 5, 12, 12, 13]
  T := wide2 12 36 4 0 0xa8cc9c1cd68e860e6a6f69574ffed84d59e9e
  H := wide2 29 36 4 0 0x110b1b4172b97e1be872ca194413e4ee937d68f0cb903d6381d56830e4f18a9e63511383d2d0460fd1f9becc86cd27a
  oh := 0
  S := 299996960
  G := [⟨1, 9064, 15, wide2 15 36 4 0 0x3eaf381e1d336c397f34c549ef129828e074f86f98756, -112, -112⟩,
    ⟨1, 18396, 16, wide2 16 36 4 0 0x38317c7b771e37493fd08b4c911d8058000014251b133f9f4414, 142, 142⟩,
    ⟨1, 17309, 15, wide2 15 36 4 0 0x2f927d173be7f6173907cb9c1639d20000616cee1f0ba7128, 1324, 1324⟩,
    ⟨1, 14341, 15, wide2 15 36 4 0 0x224cb7f4000097f57363ac45294fb3c131bfa7bbaa5a471ab, 1163, 1163⟩,
    ⟨1, 12101, 15, wide2 15 36 4 0 0x4e2944a340f4df2464f9f290396525c4bf2e7a708800031bb, 3090, 3090⟩,
    ⟨1, 18648, 15, wide2 15 36 4 0 0x71b251548ec2a95800002229ffd1a5ffe385c76315dc6e6c4, -2073, -2073⟩,
    ⟨1, 15784, 16, wide2 16 36 4 0 0x33ce3bf0711d383837af83b14ee881d81cf21b98283600002133, -683, -683⟩,
    ⟨1, 19925, 16, wide2 16 36 4 0 0x2507649c811d85e2593f57ef67367820000039b7402744ea4d11, -2401, -2401⟩]
  P := []
  u := 0
theorem k21_171 : l21_171.Ok 380 := LocC.okD_sound (by decide +kernel)
noncomputable def r21_171 : DC.LR := ⟨(40, 1, 470149659), (40, 1, 493197634), 78, l21_171.El false, fun _ => [], l21_171.Ol false, fun i => Nat.mul 219914 (dgt l21_171.t l21_171.T i), false⟩
noncomputable def r21_171m : DC.LR := ⟨(40, 1, 470149659), (40, 1, 493197634), 229, l21_171.El true, fun _ => [], l21_171.Ol true, fun i => Nat.mul 219914 (dgt l21_171.t l21_171.T i), false⟩
noncomputable def l21_172 : LocC where
  n := 20
  N := 12
  t := 36
  K := 268435456
  k := 109093
  B := 11803390602
  E := [[], [], [5836, 6076, 6327, 6329], [2837, 5427], [376, 377, 1104, 1105, 1131], [4388], [], []]
  O := [0, 0, 0, 4, 6, 11, 12, 12]
  T := wide2 12 36 4 0 0xbf72b53f0022e33ffeed2e0df4ff32cde445
  H := wide2 29 36 4 0 0x93ecbdb4d27ba32576148138e4be28ca3bd346b741321216377027765c78041463c76266e1806c890e5cfe2
  oh := 0
  S := 328092642
  G := [⟨1, 17513, 16, wide2 16 36 4 0 0x2a664d74f478466ebf89691c1f15bf57b232c629e70000, -594, -594⟩,
    ⟨1, 16405, 16, wide2 16 36 4 0 0x862f0904157f0000403a609370878515525f36ae20f03e0a, -638, -638⟩,
    ⟨1, 13373, 15, wide2 15 36 4 0 0x1995014f6a7f2cf1faeeefafa700003a8f06ed0c638b9, -903, -903⟩,
    ⟨1, 18460, 16, wide2 16 36 4 0 0x982c000004c52edb08530d93611d7ff041a56a8855349708, -86, -86⟩,
    ⟨1, 17255, 15, wide2 15 36 4 0 0x730924b9f79ebb683c3295e5eebbc67491006c0004255, 1915, 1915⟩,
    ⟨1, 15148, 15, wide2 15 36 4 0 0x9f9f2b6ea888000220b2a3589041137523990983bdafc, 703, 703⟩,
    ⟨1, 15117, 15, wide2 15 36 4 0 0x6fbd07a4f961e6ba3da00034dad2dd31a095e08c7d4d1, -1976, -1976⟩,
    ⟨1, 9158, 15, wide2 15 36 4 0 0x52eab376096123e00008bd3140191c2c0cb908320a9df, -3375, -3375⟩]
  P := []
  u := 0
theorem k21_172 : l21_172.Ok 154 := LocC.okD_sound (by decide +kernel)
noncomputable def r21_172 : DC.LR := ⟨(40, 1, 470149659), (40, 1, 493197634), 43, l21_172.El false, fun _ => [], l21_172.Ol false, fun i => Nat.mul 224169 (dgt l21_172.t l21_172.T i), false⟩
noncomputable def r21_172m : DC.LR := ⟨(40, 1, 470149659), (40, 1, 493197634), 194, l21_172.El true, fun _ => [], l21_172.Ol true, fun i => Nat.mul 224169 (dgt l21_172.t l21_172.T i), false⟩
noncomputable def l21_173 : LocC where
  n := 20
  N := 12
  t := 36
  K := 268435456
  k := 506885
  B := 11977560582
  E := [[1078, 1132, 3265], [108, 2295], [], [79, 241, 2211, 2212], [974, 5427, 5481], [], [], []]
  O := [0, 3, 5, 5, 9, 12, 12, 12]
  T := wide2 12 36 4 0 0x82c3a3ffe733f3443b01aba6ea2a48d4fc00
  H := wide2 29 36 4 0 0x7eedd5bca237d156d536a8e6c738755df3eacf2ae1ea59d8d5eabed5174db5b3732a262dda11bda6be2ad57
  oh := 0
  S := 332052602
  G := [⟨1, 12602, 15, wide2 15 36 4 0 0x79215816320c32c760730e84dd3353aaca000001f90f0, -658, -658⟩,
    ⟨1, 27354, 16, wide2 16 36 4 0 0x89c34d2f3f685fbb7ac6da06c3e2647e70bf02bb39e80000, -2324, -2324⟩,
    ⟨1, 7358, 15, wide2 15 36 4 0 0x10bc0001bbe56292122087990b2f9d2e4ea948b6a221c, -732, -732⟩,
    ⟨1, 24173, 16, wide2 16 36 4 0 0x42f900002ffd7e6c5acc5f2386ce5e6d43a39eb58eeb911c, 477, 477⟩,
    ⟨1, 5613, 14, wide2 14 36 4 0 0xaf399cb68d714955e3441ef9c807829131f0000893, 3539, 3539⟩,
    ⟨1, 16755, 15, wide2 15 36 4 0 0x997da3ee4ec0000395e15a440e46b59ccdaaa974fd524, -1035, -1035⟩,
    ⟨1, 15805, 15, wide2 15 36 4 0 0x8aa72dbaf40bbd0d8fa00020ed59cb650ccc2462fd30f, -575, -575⟩,
    ⟨1, 29638, 16, wide2 16 36 4 0 0xae84da55b16982c550bb3f6568b89548722b26fb000018e6, -5007, -5007⟩]
  P := []
  u := 0
theorem k21_173 : l21_173.Ok 348 := LocC.okD_sound (by decide +kernel)
noncomputable def r21_173 : DC.LR := ⟨(40, 1, 470149659), (40, 1, 493197634), 56, l21_173.El false, fun _ => [], l21_173.Ol false, fun i => Nat.mul 214550 (dgt l21_173.t l21_173.T i), false⟩
noncomputable def r21_173m : DC.LR := ⟨(40, 1, 470149659), (40, 1, 493197634), 207, l21_173.El true, fun _ => [], l21_173.Ol true, fun i => Nat.mul 214550 (dgt l21_173.t l21_173.T i), false⟩
noncomputable def l21_174 : LocC where
  n := 20
  N := 12
  t := 36
  K := 268435456
  k := 507368
  B := 11977554523
  E := [[1078, 1132, 3265], [108, 2295], [], [79, 241, 2211, 2212], [974, 5427, 5481], [], [], []]
  O := [0, 3, 5, 5, 9, 12, 12, 12]
  T := wide2 12 36 4 0 0x82d3a7ffe72cf2a43400eba0e9ba49d4bbff
  H := wide2 29 36 4 0 0x7ee39fa4a1bbb496d23edce6e8e7055f33e74f33ba0e5a75176ac021d84dc0f98b29c45c1a121d52be1cf7f
  oh := 0
  S := 332197507
  G := [⟨1, 12599, 15, wide2 15 36 4 0 0x7919580a31fc329760130d84dc3351aac4000001e90ef, -658, -658⟩,
    ⟨1, 27356, 16, wide2 16 36 4 0 0x89c14d2d3f675fbd7ac6da05c3e7648170c102bc39eb0000, -2325, -2325⟩,
    ⟨1, 7358, 15, wide2 15 36 4 0 0x10bc0001bbe56292124088190b2f9d2e4ea944b69a21b, -732, -732⟩,
    ⟨1, 24172, 16, wide2 16 36 4 0 0x42fa00002ffa7e6b5aca5f2386cb5e6c43a19eb18ee99118, 476, 476⟩,
    ⟨1, 5613, 14, wide2 14 36 4 0 0xaf319ca68d714955df440efa0808829531f0000892, 3539, 3539⟩,
    ⟨1, 16754, 15, wide2 15 36 4 0 0x997da3ee4ec8000395e15ac40cc6b49ccbaaad74fd526, -1034, -1034⟩,
    ⟨1, 15805, 15, wide2 15 36 4 0 0x8aa52dbaf40bbd1d90000020ed59cc650ccc2862fd310, -575, -575⟩,
    ⟨1, 29636, 16, wide2 16 36 4 0 0xae7fda52b16982c350be3f6668b89547722a26fc000018e8, -5006, -5006⟩]
  P := []
  u := 0
theorem k21_174 : l21_174.Ok 349 := LocC.okD_sound (by decide +kernel)
noncomputable def r21_174 : DC.LR := ⟨(40, 1, 470149659), (40, 1, 493197634), 57, l21_174.El false, fun _ => [], l21_174.Ol false, fun i => Nat.mul 214760 (dgt l21_174.t l21_174.T i), false⟩
noncomputable def r21_174m : DC.LR := ⟨(40, 1, 470149659), (40, 1, 493197634), 208, l21_174.El true, fun _ => [], l21_174.Ol true, fun i => Nat.mul 214760 (dgt l21_174.t l21_174.T i), false⟩
noncomputable def l21_175 : LocC where
  n := 20
  N := 11
  t := 36
  K := 268435456
  k := 75188
  B := 11789236935
  E := [[52, 53, 159, 160], [], [], [], [], [2228, 2309, 4387, 4388, 4414, 4415, 4496], [], []]
  O := [0, 4, 4, 4, 4, 4, 11, 11]
  T := wide2 12 36 4 0 0x9c97744abf400d69de1da93ffef1ff48
  H := wide2 29 36 4 0 0x41f74f4a2f545e71ca0f0792e4b974a729fa21c26c830746b0a7119be837f83f0de80b1d2e91e928
  oh := 0
  S := 312256488
  G := [⟨1, 15630, 15, wide2 15 36 4 0 0x10f0b0c1cb8fa3c5da30a0bbd8d1fe00001344c114, -1240, -1240⟩,
    ⟨1, 14118, 15, wide2 15 36 4 0 0x8d8d5ad32bbb451bd0b2c34d8b0000438075432ec, -566, -566⟩,
    ⟨1, 7897, 15, wide2 15 36 4 0 0x4bf2e7bd1611afcfbfe57aa7ad00003d80573b357, 159, 159⟩,
    ⟨1, 12561, 15, wide2 15 36 4 0 0x367800053d52c2216325b33376a411b07d932346c, 704, 704⟩,
    ⟨1, 19047, 15, wide2 15 36 4 0 0x8571c8adfc8894f5276983b826948342580003943, 653, 653⟩,
    ⟨1, 20447, 16, wide2 16 36 4 0 0x640b5d0d000015f2433449553db96d1987fd48df5b71, -719, -719⟩,
    ⟨1, 14986, 16, wide2 16 36 4 0 0x4d4b4c3c43f790e4414f64045e9c0000196412ab6444, 902, 902⟩,
    ⟨1, 8928, 15, wide2 15 36 4 0 0x132d7283b8e93d92f0670f15318000013cc5b8c12e, -533, -533⟩]
  P := []
  u := 0
theorem k21_175 : l21_175.Ok 889 := LocC.okD_sound (by decide +kernel)
noncomputable def r21_175 : DC.LR := ⟨(40, 1, 470149659), (40, 1, 493197634), 107, l21_175.El false, fun _ => [], l21_175.Ol false, fun i => Nat.mul 219755 (dgt l21_175.t l21_175.T i), false⟩
noncomputable def r21_175m : DC.LR := ⟨(40, 1, 470149659), (40, 1, 493197634), 258, l21_175.El true, fun _ => [], l21_175.Ol true, fun i => Nat.mul 219755 (dgt l21_175.t l21_175.T i), false⟩
noncomputable def l21_176 : LocC where
  n := 20
  N := 11
  t := 36
  K := 268435456
  k := 54438
  B := 11780505344
  E := [[1052, 1079, 3239, 5453], [], [], [79, 241, 2211, 2212, 2265, 2266, 2428], [], [], [], []]
  O := [0, 4, 4, 4, 11, 11, 11, 11]
  T := wide2 12 36 4 0 0xc0e993e3e0b16b701945dffef2ba93f5d
  H := wide2 29 36 4 0 0x48d2fdb237aaff3160675d858f9bcc1bc2fb26bcddcb1207a346c8e1063b847031cdd5ba6ecd14b8
  oh := 0
  S := 324955877
  G := [⟨1, 10540, 15, wide2 15 36 4 0 0xbb5e356b4866ddb76ec000249d70e85f0498ead32, -266, -266⟩,
    ⟨1, 9656, 15, wide2 15 36 4 0 0x96709eb210b77fd3c76c7e3a80409e6e64000217e, 328, 328⟩,
    ⟨1, 11257, 15, wide2 15 36 4 0 0xf44b67f61f50c2af64ef22384a0000e4946774077, 343, 343⟩,
    ⟨1, 10281, 15, wide2 15 36 4 0 0x35b4000529e25f815ea17733d543132615950ab84, 621, 621⟩,
    ⟨1, 15557, 15, wide2 15 36 4 0 0xeabd55557885d9cf6426062e5b76bae2a00002ba1, 1145, 1145⟩,
    ⟨1, 17726, 15, wide2 15 36 4 0 0x172bf1e800003f9f67d5e26c24a7c89c3e1d48d0d0, -134, -134⟩,
    ⟨1, 16423, 15, wide2 15 36 4 0 0x1f3d25a347eeefa07b1fca1614119d8ab7800069e1, 525, 525⟩,
    ⟨1, 16386, 16, wide2 16 36 4 0 0x89ee88f45a623023524d874676fc04834b4200005e50, -335, -335⟩]
  P := []
  u := 0
theorem k21_176 : l21_176.Ok 1072 := LocC.okD_sound (by decide +kernel)
noncomputable def r21_176 : DC.LR := ⟨(40, 1, 470149659), (40, 1, 493197634), 134, l21_176.El false, fun _ => [], l21_176.Ol false, fun i => Nat.mul 219040 (dgt l21_176.t l21_176.T i), false⟩
noncomputable def r21_176m : DC.LR := ⟨(40, 1, 470149659), (40, 1, 493197634), 285, l21_176.El true, fun _ => [], l21_176.Ol true, fun i => Nat.mul 219040 (dgt l21_176.t l21_176.T i), false⟩
end BookCrossing.K8.Small1.E21
