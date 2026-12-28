import BookCrossing.K8.Small.E28.Cert
import BookCrossing.Cyclic.LocTest
namespace BookCrossing.K8.Small.E28
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

noncomputable def l28_107 : LocC where
  n := 27
  N := 13
  t := 37
  K := 268435456
  k := 502530
  B := 16368616853
  E := [[3321, 3323], [], [], [], [649, 650, 2107, 3630, 4212, 4294, 5023], [1104, 1106, 3318], [6192], []]
  O := [0, 2, 2, 2, 2, 9, 12, 13]
  T := wide2 12 37 4 0 0x7dc95fd9fb382affe0afdc87401dc08528c034
  H := wide2 29 37 4 0 0x132368527a3aa743d3fd055eeb67a10652cd17313ee74a466271daefc3914f79e292728bdca0420ea03782231388ca0
  oh := 0
  S := 321087570
  G := [⟨1, 17050, 16, wide2 16 37 4 0 0x2ccf30b24bbe54cd69b86e9583c41a166c036f6a61c300a90000, 299, 299⟩,
    ⟨1, 20454, 16, wide2 16 37 4 0 0x234f77a74b6347ef522a85389a35813f8b2985df7b620d510000, 1014, 1014⟩,
    ⟨1, 9250, 15, wide2 15 37 4 0 0x1d563414dfea461bdfb38c089aa54ea1cb3c24d8fc9610000, -72, -72⟩,
    ⟨1, 24867, 16, wide2 16 37 4 0 0x318f2f800de0000081366b3547d9784881cc9013a1607b1985f2, 126, 126⟩,
    ⟨1, 14498, 16, wide2 16 37 4 0 0x3b3c23ef497b430b8b88735b62b1433392417c0b8f1e00001162, 5001, 5001⟩,
    ⟨1, 22987, 16, wide2 16 37 4 0 0x8dcca1f59eab9b3500000f1d5aa44cad1621131e34aa57497795, -748, -748⟩,
    ⟨1, 10484, 15, wide2 15 37 4 0 0x233b3612b549711220b910600026de2de82fde75a0527a02c, -1059, -1059⟩,
    ⟨1, 19336, 16, wide2 16 37 4 0 0x4b4c848096588931206420a84e4685852858101622a815570000, -3243, -3243⟩]
  P := []
  u := 0
theorem k28_107 : l28_107.Ok 893 := LocC.okD_sound (by decide +kernel)
noncomputable def r28_107 : DC.LR := ⟨(54, 1, 504742259), (54, 1, 515114260), 76, l28_107.El false, fun _ => [], l28_107.Ol false, fun i => Nat.mul 128977 (dgt l28_107.t l28_107.T i), false⟩
noncomputable def r28_107m : DC.LR := ⟨(54, 1, 504742259), (54, 1, 515114260), 179, l28_107.El true, fun _ => [], l28_107.Ol true, fun i => Nat.mul 128977 (dgt l28_107.t l28_107.T i), false⟩
noncomputable def l28_108 : LocC where
  n := 27
  N := 13
  t := 38
  K := 1073741824
  k := 102072
  B := 66852591258
  E := [[230], [], [], [2061, 2064, 4248, 4251, 6435, 6438], [], [2212, 2213, 2267, 2924, 2941, 2942], [], []]
  O := [0, 1, 1, 1, 7, 7, 13, 13]
  T := wide2 18 38 4 0 0x1c9e89145c315bfff200b96e7c040926b7c7ff9ebe6ddfcff2e762394ef
  H := wide2 31 38 4 0 0x36ae6c475dd833a127cde2fc6ac059ad287bee838d9adf3429725351e70dd914ded06531752c3c628e53fcd34891c0ae1bd45
  oh := 0
  S := 1384627944
  G := [⟨1, 28321, 16, wide2 16 38 4 0 0x608fb3fb81c3714f8d16632d675000000c0c61f805de1b06a994, -3413, -3413⟩,
    ⟨1, 30539, 17, wide2 17 38 4 0 0x7138325e16edc08a01e0c341dc1685981ab9ec58e9a9ebcce2a0000, -1298, -1298⟩,
    ⟨1, 31303, 16, wide2 16 38 4 0 0x148100000c93b65880bc01e14a37bcd32a57b6e9316e9d58d416, -4293, -4293⟩,
    ⟨1, 14845, 16, wide2 16 38 4 0 0x167232c32a441a6145971d1b59f6580b6fdc78579fcc85210000, 2640, 2640⟩,
    ⟨1, 25997, 17, wide2 17 38 4 0 0x105146364a86f92ec6bea6521e1bdc0e35a795a22f79ded000001300, 6786, 6786⟩,
    ⟨1, 59734, 17, wide2 17 38 4 0 0x9b8a379935c2d102c00001abad5a16771f639784e7da585f2bb8e84, -931, -931⟩,
    ⟨1, 57064, 17, wide2 17 38 4 0 0x15aa2ac2856bfa0b79091ba69c06f4072a62ced000009f9001e71f38, -6255, -6255⟩,
    ⟨1, 34078, 16, wide2 16 38 4 0 0x4e07582c69c14d8c4547000047c04fee28fa521812941e5cced7, -12048, -12048⟩]
  P := []
  u := 0
theorem k28_108 : l28_108.Ok 959 := LocC.okD_sound (by decide +kernel)
noncomputable def r28_108 : DC.LR := ⟨(54, 1, 504742259), (54, 1, 515114260), 78, l28_108.El false, fun _ => [], l28_108.Ol false, fun i => Nat.mul 2096 (dgt l28_108.t l28_108.T i), false⟩
noncomputable def r28_108m : DC.LR := ⟨(54, 1, 504742259), (54, 1, 515114260), 181, l28_108.El true, fun _ => [], l28_108.Ol true, fun i => Nat.mul 2096 (dgt l28_108.t l28_108.T i), false⟩
noncomputable def l28_109 : LocC where
  n := 27
  N := 13
  t := 36
  K := 268435456
  k := 513825
  B := 16372296762
  E := [[1079, 3266], [], [3636], [241, 2267, 2428], [1057, 3296, 4139, 5428, 5429, 5430, 5431], [], [], []]
  O := [0, 2, 2, 3, 6, 13, 13, 13]
  T := wide2 12 36 4 0 0x8682fff9733de80e21e0ffbca5ffe01b02e287
  H := wide2 29 36 4 0 0x125d11a97f186d4b885c0ee295fa00ebabcad91f6c1fc6655091ef9ca06f05f1367beba05cd0e2bf2284a5ff0603509
  oh := 0
  S := 323193596
  G := [⟨1, 16194, 16, wide2 16 36 4 0 0x74cb8fe08232994b49ea66098e86000016791bde1078177829cd, 1172, 1172⟩,
    ⟨1, 17633, 15, wide2 15 36 4 0 0x32d2a0d2e8e5b933dc7e9b55db3bfbdbe5f0eef04800004c0, -502, -502⟩,
    ⟨1, 13734, 15, wide2 15 36 4 0 0x106d0000658235267cd157ee44a6f3bb4c7fff09a5ff2b417, -834, -834⟩,
    ⟨1, 28962, 16, wide2 16 36 4 0 0x89b26da0d25000099cf3e9e2450963f9f1bab5bb3e49d2fafb6, -1134, -1134⟩,
    ⟨1, 17161, 16, wide2 16 36 4 0 0x5f7a48f65dff65675958581e51098dc95d7f8baf53400000193b, 3894, 3894⟩,
    ⟨1, 17848, 15, wide2 15 36 4 0 0x6d0686016876b5a8000586d67f09a899a00adf3bf6ac5ee65, -1009, -1009⟩,
    ⟨1, 20321, 16, wide2 16 36 4 0 0x536233c85441405c4ccb7c6b2c4184667f1a825f527d0000129a, -671, -671⟩,
    ⟨1, 15763, 15, wide2 15 36 4 0 0x26404b710f0671ad3c670acca7224b4459954ac6c83590000, -3457, -3457⟩]
  P := []
  u := 0
theorem k28_109 : l28_109.Ok 1068 := LocC.okD_sound (by decide +kernel)
noncomputable def r28_109 : DC.LR := ⟨(54, 1, 504742259), (54, 1, 515114260), 91, l28_109.El false, fun _ => [], l28_109.Ol false, fun i => Nat.mul 128763 (dgt l28_109.t l28_109.T i), false⟩
noncomputable def r28_109m : DC.LR := ⟨(54, 1, 504742259), (54, 1, 515114260), 194, l28_109.El true, fun _ => [], l28_109.Ol true, fun i => Nat.mul 128763 (dgt l28_109.t l28_109.T i), false⟩
noncomputable def l28_110 : LocC where
  n := 27
  N := 7
  t := 36
  K := 268435456
  k := 32446
  B := 16215882896
  E := [[1130, 2318, 3317, 5856], [], [], [1432, 3618, 3619], [], [], [], []]
  O := [0, 4, 4, 4, 7, 7, 7, 7]
  T := wide2 12 36 3 0 0x9ae04cee5ffea8c1657ac
  H := wide2 29 36 3 0 0x4852d1ba3f4d8571598e2d8645b68c5d082aa084dcb916a5c9a
  oh := 0
  S := 303346798
  G := [⟨1, 10207, 15, wide2 15 36 3 0 0x14f751610d3fa7320002655abe5, -200, -200⟩,
    ⟨1, 5999, 14, wide2 14 36 3 0 0x2fc133725dd08980001915335, 212, 212⟩,
    ⟨1, 8276, 14, wide2 14 36 3 0 0x2792be44ef2ae50ee900034d2, 391, 391⟩,
    ⟨1, 9057, 15, wide2 15 36 3 0 0x636a54ea76d8094650800026bc, 85, 85⟩,
    ⟨1, 5627, 15, wide2 15 36 3 0 0x113ba5c7156231fa8c9c00004d7, -121, -121⟩,
    ⟨1, 18191, 16, wide2 16 36 3 0 0x83a0447a73a62f44686b000052a1, 627, 627⟩,
    ⟨1, 9429, 15, wide2 15 36 3 0 0x17a5707234450eac82e00004e8f, -91, -91⟩]
  P := []
  u := 0
theorem k28_110 : l28_110.Ok 49 := LocC.okD_sound (by decide +kernel)
noncomputable def r28_110 : DC.LR := ⟨(54, 1, 504742259), (54, 1, 515114260), 12, l28_110.El false, fun _ => [], l28_110.Ol false, fun i => Nat.mul 130558 (dgt l28_110.t l28_110.T i), false⟩
noncomputable def r28_110m : DC.LR := ⟨(54, 1, 504742259), (54, 1, 515114260), 115, l28_110.El true, fun _ => [], l28_110.Ol true, fun i => Nat.mul 130558 (dgt l28_110.t l28_110.T i), false⟩
noncomputable def l28_111 : LocC where
  n := 27
  N := 7
  t := 36
  K := 268435456
  k := 15544
  B := 16217508224
  E := [[1203, 3390], [], [2924], [], [], [1077, 1079, 5451], [], [4295]]
  O := [0, 2, 2, 3, 3, 3, 6, 6]
  T := wide2 12 36 3 0 0xb840fe58359c04cffe103
  H := wide2 29 36 3 0 0x4af9c95a509343d245e14093fae354e94dcb9e020df2f5da465
  oh := 0
  S := 329594670
  G := [⟨1, 14776, 15, wide2 15 36 3 0 0x1871578b1f94989e0002c4d3ea6, -740, -740⟩,
    ⟨1, 2912, 14, wide2 14 36 3 0 0x24ff0b698af00d000067c9a7a, 928, 928⟩,
    ⟨1, 6630, 14, wide2 14 36 3 0 0x13b78e38000b704baa1117c6e, 477, 477⟩,
    ⟨1, 13324, 15, wide2 15 36 3 0 0xa4dee40b9f1c58ce6e4000220c, 69, 69⟩,
    ⟨1, 24198, 16, wide2 16 36 3 0 0x9ea89fd56daa83b58f752f4d0000, -7, -7⟩,
    ⟨1, 18978, 16, wide2 16 36 3 0 0x8721541c79f26f7398b300000986, 1038, 1038⟩,
    ⟨1, 9273, 15, wide2 15 36 3 0 0x120663c5219700002258bb72c63, -1081, -1081⟩]
  P := []
  u := 0
theorem k28_111 : l28_111.Ok 1203 := LocC.okD_sound (by decide +kernel)
noncomputable def r28_111 : DC.LR := ⟨(54, 1, 504742259), (54, 1, 515114260), 100, l28_111.El false, fun _ => [], l28_111.Ol false, fun i => Nat.mul 54576 (dgt l28_111.t l28_111.T i), false⟩
noncomputable def r28_111m : DC.LR := ⟨(54, 1, 504742259), (54, 1, 515114260), 203, l28_111.El true, fun _ => [], l28_111.Ol true, fun i => Nat.mul 54576 (dgt l28_111.t l28_111.T i), false⟩
noncomputable def l28_112 : LocC where
  n := 27
  N := 5
  t := 36
  K := 268435456
  k := 28229
  B := 16215290800
  E := [[3266], [], [], [], [4432], [2061, 2063, 6435], [], []]
  O := [0, 1, 1, 1, 1, 2, 5, 5]
  T := wide2 12 36 3 0 0x77b87856ffee20
  H := wide2 29 36 3 0 0x119973dd8aaa94ac725a326427a664ff2b941
  oh := 0
  S := 303289138
  G := [⟨1, 5999, 14, wide2 14 36 3 0 0x1352000037d8c05b75, 0, 0⟩,
    ⟨1, 4459, 14, wide2 14 36 3 0 0x3d2500012beec94d31, 0, 0⟩,
    ⟨1, 19047, 15, wide2 15 36 3 0 0x351e8090000345adee5, 0, 0⟩,
    ⟨1, 5765, 14, wide2 14 36 3 0 0x21c58ec4f8500019e0, 0, 0⟩,
    ⟨1, 10366, 15, wide2 15 36 3 0 0x456793b4027c000175a, 0, 0⟩]
  P := []
  u := 0
theorem k28_112 : l28_112.Ok 321 := LocC.okD_sound (by decide +kernel)
noncomputable def r28_112 : DC.LR := ⟨(54, 1, 504742259), (54, 1, 515114260), 41, l28_112.El false, fun _ => [], l28_112.Ol false, fun i => Nat.mul 120207 (dgt l28_112.t l28_112.T i), false⟩
noncomputable def r28_112m : DC.LR := ⟨(54, 1, 504742259), (54, 1, 515114260), 144, l28_112.El true, fun _ => [], l28_112.Ol true, fun i => Nat.mul 120207 (dgt l28_112.t l28_112.T i), false⟩
noncomputable def l28_113 : LocC where
  n := 27
  N := 5
  t := 36
  K := 268435456
  k := 22308
  B := 16215290874
  E := [[53, 160], [], [], [], [], [4135, 4136, 6322], [], []]
  O := [0, 2, 2, 2, 2, 2, 5, 5]
  T := wide2 12 36 3 0 0xa38fc661b6cffe
  H := wide2 29 36 3 0 0x11994a438b40ccb475d8919e3b5a6cff907e9
  oh := 0
  S := 299328070
  G := [⟨1, 5999, 14, wide2 14 36 3 0 0x1352000037d8c05b75, 0, 0⟩,
    ⟨1, 4459, 14, wide2 14 36 3 0 0x3d2500012beec94d31, 0, 0⟩,
    ⟨1, 19047, 15, wide2 15 36 3 0 0x351e8090000345adee5, 0, 0⟩,
    ⟨1, 5765, 14, wide2 14 36 3 0 0x21c58ec4f8500019e0, 0, 0⟩,
    ⟨1, 10366, 15, wide2 15 36 3 0 0x456793b4027c000175a, 0, 0⟩]
  P := []
  u := 0
theorem k28_113 : l28_113.Ok 889 := LocC.okD_sound (by decide +kernel)
noncomputable def r28_113 : DC.LR := ⟨(54, 1, 504742259), (54, 1, 515114260), 75, l28_113.El false, fun _ => [], l28_113.Ol false, fun i => Nat.mul 94993 (dgt l28_113.t l28_113.T i), false⟩
noncomputable def r28_113m : DC.LR := ⟨(54, 1, 504742259), (54, 1, 515114260), 178, l28_113.El true, fun _ => [], l28_113.Ol true, fun i => Nat.mul 94993 (dgt l28_113.t l28_113.T i), false⟩
noncomputable def l28_114 : LocC where
  n := 27
  N := 5
  t := 36
  K := 268435456
  k := 22495
  B := 16215290700
  E := [[1079, 3239], [], [], [714, 715, 2901], [], [], [], []]
  O := [0, 2, 2, 2, 5, 5, 5, 5]
  T := wide2 12 36 3 0 0x8ec0a4655ffeb64
  H := wide2 29 36 3 0 0x117d456a8c205f3c75d73c2091f916ecd0e6c
  oh := 0
  S := 299326704
  G := [⟨1, 5999, 14, wide2 14 36 3 0 0x1352000037d8c05b75, 0, 0⟩,
    ⟨1, 4459, 14, wide2 14 36 3 0 0x3d2500012beec94d31, 0, 0⟩,
    ⟨1, 19047, 15, wide2 15 36 3 0 0x351e8090000345adee5, 0, 0⟩,
    ⟨1, 5765, 14, wide2 14 36 3 0 0x21c58ec4f8500019e0, 0, 0⟩,
    ⟨1, 10366, 15, wide2 15 36 3 0 0x456793b4027c000175a, 0, 0⟩]
  P := []
  u := 0
theorem k28_114 : l28_114.Ok 1072 := LocC.okD_sound (by decide +kernel)
noncomputable def r28_114 : DC.LR := ⟨(54, 1, 504742259), (54, 1, 515114260), 92, l28_114.El false, fun _ => [], l28_114.Ol false, fun i => Nat.mul 95791 (dgt l28_114.t l28_114.T i), false⟩
noncomputable def r28_114m : DC.LR := ⟨(54, 1, 504742259), (54, 1, 515114260), 195, l28_114.El true, fun _ => [], l28_114.Ol true, fun i => Nat.mul 95791 (dgt l28_114.t l28_114.T i), false⟩
noncomputable def l28_115 : LocC where
  n := 27
  N := 4
  t := 36
  K := 268435456
  k := 23352
  B := 16218093997
  E := [[2454], [], [], [], [], [2061, 2063, 6435], [], []]
  O := [0, 1, 1, 1, 1, 1, 4, 4]
  T := wide2 12 36 2 0 0xbaffec3e5ff
  H := wide2 29 36 2 0 0x91ad8c4461ae40e2d11f7b05ce81a
  oh := 0
  S := 305508744
  G := [⟨1, 23038, 16, wide2 16 36 2 0 0x2e0b2c65c15c, 321, 321⟩,
    ⟨1, 10196, 14, wide2 14 36 2 0 0x7dc8000c77bf99, 244, 244⟩,
    ⟨1, 13385, 15, wide2 15 36 2 0 0x309df38c539, -642, -642⟩,
    ⟨1, 6277, 14, wide2 14 36 2 0 0x9d19f6d41c000, -267, -267⟩]
  P := []
  u := 0
theorem k28_115 : l28_115.Ok 322 := LocC.okD_sound (by decide +kernel)
noncomputable def r28_115 : DC.LR := ⟨(54, 1, 504742259), (54, 1, 515114260), 42, l28_115.El false, fun _ => [], l28_115.Ol false, fun i => Nat.mul 77369 (dgt l28_115.t l28_115.T i), false⟩
noncomputable def r28_115m : DC.LR := ⟨(54, 1, 504742259), (54, 1, 515114260), 145, l28_115.El true, fun _ => [], l28_115.Ol true, fun i => Nat.mul 77369 (dgt l28_115.t l28_115.T i), false⟩
end BookCrossing.K8.Small.E28
