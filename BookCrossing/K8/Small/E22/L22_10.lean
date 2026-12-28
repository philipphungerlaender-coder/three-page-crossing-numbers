import BookCrossing.K8.Small.E22.Cert
import BookCrossing.Cyclic.LocTest
namespace BookCrossing.K8.Small.E22
open BookCrossing BookCrossing.Check BookCrossing.Cyclic
set_option Elab.async false

noncomputable def l22_34 : LocC where
  n := 21
  N := 22
  t := 36
  K := 268435456
  k := 819820
  B := 12742670991
  E := [[477, 1208, 3394, 5580, 5581], [], [13, 2956, 3659, 3671, 5833, 5845, 5846, 5872], [6318, 6319, 6320], [], [2078, 2304, 2307, 3267, 3293, 6452], [], []]
  O := [0, 5, 5, 13, 16, 16, 22, 22]
  T := wide2 12 36 5 0 0x3bf38486ebeac4f553ffe697daac8384d12175436d0c7ed660c191b3a13c1548f0
  H := wide2 29 36 5 0 0x1f0194533f9495a7b914e4a63e35414278c12e8263623fd1a60b78a20452333c04bd6743a819a0dbcfe8e209e98bb59047bf7da45f5a42c05d2f9faa3136e08ef153faf2f53937c65dca68210952bde8
  oh := 0
  S := 344714056
  G := [⟨1, 12521, 15, wide2 15 36 5 0 0x3774b7d21984facedb92efd3980550e5b83b0616526c761462e0328e919680001b9640384c489c8a08e, -3861, -3861⟩,
    ⟨1, 11350, 15, wide2 15 36 5 0 0xd70ce6e772056e5dd680b85c328e00f953ae0dc03515939b26588dcb9cdf19580002148290c58a0aed, -199, -199⟩,
    ⟨1, 19590, 16, wide2 16 36 5 0 0x46d2000055382866118620765a306a234dfc385f80727af7692b99a57b3f39a975e045d54576542247576183, 2292, 2292⟩,
    ⟨1, 21418, 16, wide2 16 36 5 0 0x8750432802ca46ce508e71d7437245524b95274e29e0172e00007b961a9e47ad4617b415bd7dba40b9938aa9, 2707, 2707⟩,
    ⟨1, 13629, 16, wide2 16 36 5 0 0x4f9e95936dd82345470f617d08292c6c0000663a550749671afc2a0937a573dc36130b6118d013870af1109e, 2149, 2149⟩,
    ⟨1, 22670, 16, wide2 16 36 5 0 0x7b8a69203a438dd175e07c5834e3617554d45c710000187446d60e6101cb4eb620c8692e6799749764716c11, -3822, -3822⟩,
    ⟨1, 11399, 15, wide2 15 36 5 0 0x2623dc686400cf4f2800452f4326ae1a1c9a09d257de1f232c36c98cf2564c4050614b8359800021f7, -52, -52⟩,
    ⟨1, 29663, 16, wide2 16 36 5 0 0x3ffd0000432a66ef71bf46629c51b61e8e8e52eb6dfa74aaa74da55a6c963b7b7e7e83448f61873783617db9, -3158, -3158⟩]
  P := []
  u := 0
theorem k22_34 : l22_34.Ok 1207 := LocC.okD_sound (by decide +kernel)
noncomputable def r22_34 : DC.LR := ⟨(42, 1, 489679045), (42, 1, 490873149), 101, l22_34.El false, fun d => ([[], [], [], [], [], [133, 134, 2319, 2321, 4506, 4507], [], []] : List (List Nat)).getD d [], l22_34.Ol false, fun i => Nat.mul 10688 (dgt l22_34.t l22_34.T i), false⟩
noncomputable def r22_34m : DC.LR := ⟨(42, 1, 489679045), (42, 1, 490873149), 204, l22_34.El true, fun d => ([[], [], [], [4239, 6426, 2053, 6427, 2054, 4241], [], [], [], []] : List (List Nat)).getD d [], l22_34.Ol true, fun i => Nat.mul 10688 (dgt l22_34.t l22_34.T i), false⟩
noncomputable def l22_35 : LocC where
  n := 21
  N := 19
  t := 37
  K := 268435456
  k := 605394
  B := 12620856623
  E := [[3176, 3401, 5358, 5360], [4293], [], [80, 229, 241, 715, 2146], [], [3318, 3393, 3399, 4293, 4347, 5455, 5456, 6184], [], [79]]
  O := [0, 4, 5, 5, 10, 10, 18, 18]
  T := wide2 12 37 5 0 0x241ffecc409e70410c1f56221041201956066acc1b171cdb1120b17ab
  H := wide2 29 37 5 0 0x4709250d5233786ce6d8999671213c4d08b7e4f2b9513cda0f189cdbef49a6f136585d32538ac13d9354b91c3a7ed2db8021993557438437a195b92594567326edab9a7f0f
  oh := 0
  S := 332243185
  G := [⟨1, 21585, 16, wide2 16 37 5 0 0x84b18fc68341978a99f4b0323bbb37c930f598209b232dd0817001f613600000062b22aa24cf, -1255, -1255⟩,
    ⟨1, 15347, 16, wide2 16 37 5 0 0x24ef3e6412553d1040c62a935ebf881c533b0f0320456e9b8205922256060f9307b61f3a0000, -176, -176⟩,
    ⟨1, 16028, 16, wide2 16 37 5 0 0x43d1a5a41ab78c5504708601fa1169d589348c1270e3f454daf8c584496401454e5419d, 550, 550⟩,
    ⟨1, 21809, 16, wide2 16 37 5 0 0x270677dd473b2a1d7768895d0000545e13750f184c8a419c297e758a3c498e258cc774877bd9, -439, -439⟩,
    ⟨1, 25724, 16, wide2 16 37 5 0 0x546d8fe1c2b5b142a78a62538686640446316214852f646d85306b325d4b428f453400004081, 4120, 4120⟩,
    ⟨1, 19752, 16, wide2 16 37 5 0 0x48d27c2097c07c5331232826374411fe427f60f00000050828743fc122c98b4ba28825258ca1, -1917, -1917⟩,
    ⟨1, 26604, 16, wide2 16 37 5 0 0x6eda33333106000054c82ff89deb8fdd8cf645604f08c2ee694aa476b9903df13dec7e885858, -910, -910⟩,
    ⟨1, 13771, 15, wide2 15 37 5 0 0xdd514973b04646f16a0e6d1e62a1b11066c18c1780000f860dd54bb2346c2e2817a2fc0, -5766, -5766⟩]
  P := []
  u := 0
theorem k22_35 : l22_35.Ok 986 := LocC.okD_sound (by decide +kernel)
noncomputable def r22_35 : DC.LR := ⟨(42, 1, 489679045), (42, 1, 490873149), 83, l22_35.El false, fun _ => [], l22_35.Ol false, fun i => Nat.mul 11824 (dgt l22_35.t l22_35.T i), false⟩
noncomputable def r22_35m : DC.LR := ⟨(42, 1, 489679045), (42, 1, 490873149), 186, l22_35.El true, fun _ => [], l22_35.Ol true, fun i => Nat.mul 11824 (dgt l22_35.t l22_35.T i), false⟩
noncomputable def l22_36 : LocC where
  n := 21
  N := 18
  t := 37
  K := 268435456
  k := 1065598
  B := 12819456484
  E := [[125, 4497, 4498, 4499], [], [3620, 5806, 6534], [3393, 3399], [], [12, 742, 985, 2929, 3658, 4134, 5115, 5116, 6331], [], []]
  O := [0, 4, 4, 7, 9, 9, 18, 18]
  T := wide2 12 37 5 0 0xf1307c91b61250ca958fe87ccb728affe48c24963015c960126cf2
  H := wide2 29 37 5 0 0x11f143eb32bfd535d5f93bb90475d9fabc8e2ae265fd5790371b12d54693a6fc0d10c2d7833993133d6deb8e46370b4ef6501c739f54220472f41d8556025097a45
  oh := 0
  S := 321650003
  G := [⟨1, 19329, 16, wide2 16 37 5 0 0x8632472047c35be27b9950244e6e4ed76afc5ac04b1569145c76642b064810d7000021b3, -1559, -1559⟩,
    ⟨1, 16325, 16, wide2 16 37 5 0 0x401d25cd4256000035272874272622f541e3545581f74cc655b24be3303533dc2ef42bae, -2003, -2003⟩,
    ⟨1, 29245, 16, wide2 16 37 5 0 0x47ac608a2b1a54de579b17175ec170f897d58aa0c4b1b9acb9bd70bc81a86edb726c, -809, -809⟩,
    ⟨1, 15755, 16, wide2 16 37 5 0 0x5cc627401154388d3ec6146b614e17c600008a3b64a81a4210360bcc4f62562149c141b5, -646, -646⟩,
    ⟨1, 6527, 15, wide2 15 37 5 0 0x21bb3004415311c9164be281f943aece10be61603a000059c8eb945bab3b4a6da75b, 4567, 4567⟩,
    ⟨1, 20604, 16, wide2 16 37 5 0 0x5ef59fa086457b178b5898f9680495bc8eb60000007d48b22ca031773be44df3395641e7, 1232, 1232⟩,
    ⟨1, 12530, 16, wide2 16 37 5 0 0x570f23340b1a38122e9e253d107723bc3dbf5c158507288c4f774ad40cab000004e11367, -856, -856⟩,
    ⟨1, 28101, 16, wide2 16 37 5 0 0x80059e2890aa5c59a6aa7b0945a09a98ac9b77fc57417b4ba8cc9fc30fb00b240e820000, -4938, -4938⟩]
  P := []
  u := 0
theorem k22_36 : l22_36.Ok 123 := LocC.okD_sound (by decide +kernel)
noncomputable def r22_36 : DC.LR := ⟨(42, 1, 489679045), (42, 1, 490873149), 27, l22_36.El false, fun _ => [], l22_36.Ol false, fun i => Nat.mul 11483 (dgt l22_36.t l22_36.T i), false⟩
noncomputable def r22_36m : DC.LR := ⟨(42, 1, 489679045), (42, 1, 490873149), 130, l22_36.El true, fun _ => [], l22_36.Ol true, fun i => Nat.mul 11483 (dgt l22_36.t l22_36.T i), false⟩
noncomputable def l22_37 : LocC where
  n := 21
  N := 14
  t := 38
  K := 1073741824
  k := 12312
  B := 49861899777
  E := [[377, 1835, 3293, 4047], [5836], [79, 2924], [2213, 3375, 3397, 4106, 6291], [], [], [6322], [3393]]
  O := [0, 4, 5, 7, 12, 12, 12, 13]
  T := wide2 18 38 4 0 0xee0268938ba6ea646de96530bba15bc211dfe7ec71aa7b1d8a121bdf4568a5
  H := wide2 31 38 4 0 0x23a19ac7cbccd25b9033852f168d2429dec03b04939bad48e617b29284364fe1664221cabcd1cf7f96a905098348adeb4171f3df69726
  oh := 0
  S := 1271714395
  G := [⟨1, 28807, 16, wide2 16 38 4 0 0xc7b88ace83139cf7d110ac6eb1e7d1521ff213b8301900000c420165, -2682, -2682⟩,
    ⟨1, 30570, 16, wide2 16 38 4 0 0x89b5e6ee9508465da4e0da4be26fd84edbbc41a72c9212c948f6, 1405, 1405⟩,
    ⟨1, 19440, 16, wide2 16 38 4 0 0x1a7300005041706d9ad8a85603417e20a2133b5251be451e625c65b9, 1343, 1343⟩,
    ⟨1, 35083, 17, wide2 17 38 4 0 0x1136a0000667b9d58018a6c3ac1fb20f0b5761894bf76c6c1a61b55b0d05, 2993, 2993⟩,
    ⟨1, 39140, 17, wide2 17 38 4 0 0x582548a7303f0eb54fe5c994e71c2b7c5153a316a40d7c962c400001a25, 2509, 2509⟩,
    ⟨1, 56331, 17, wide2 17 38 4 0 0x1ce67188319a11c8699ac6000037afba3f98fe8b8525afad9f3634ab739d, -3943, -3943⟩,
    ⟨1, 33141, 17, wide2 17 38 4 0 0x6d72aa603ca12887c90ee81f7859e2075dbd8acd553b4c8d7c800005e7a, -1098, -1098⟩,
    ⟨1, 30359, 17, wide2 17 38 4 0 0x819400006ccec68c162aee0292ed124da1e8186ede534b92ec8aff25dab, -2081, -2081⟩]
  P := []
  u := 0
theorem k22_37 : l22_37.Ok 367 := LocC.okD_sound (by decide +kernel)
noncomputable def r22_37 : DC.LR := ⟨(42, 1, 489679045), (42, 1, 490873149), 52, l22_37.El false, fun _ => [], l22_37.Ol false, fun i => Nat.mul 161 (dgt l22_37.t l22_37.T i), false⟩
noncomputable def r22_37m : DC.LR := ⟨(42, 1, 489679045), (42, 1, 490873149), 155, l22_37.El true, fun _ => [], l22_37.Ol true, fun i => Nat.mul 161 (dgt l22_37.t l22_37.T i), false⟩
noncomputable def l22_38 : LocC where
  n := 21
  N := 9
  t := 36
  K := 268435456
  k := 57148
  B := 12406169038
  E := [[352, 3293, 3320, 5480], [], [], [3321, 3401], [1945, 4347], [], [4131], []]
  O := [0, 4, 4, 4, 6, 8, 8, 9]
  T := wide2 12 36 4 0 0xffeecd14b3db5630fb97d31c205
  H := wide2 29 36 4 0 0x10b753e393ef35a4661dbd66badfe536e91778db5eab479940da370cdb5002f88d
  oh := 0
  S := 326013303
  G := [⟨1, 15627, 16, wide2 16 36 4 0 0x66002e95660a03a8507131fd000025958524, -287, -287⟩,
    ⟨1, 26024, 16, wide2 16 36 4 0 0x55d8a9539dd6a48c9c9d29808853294a0000, -386, -386⟩,
    ⟨1, 21699, 16, wide2 16 36 4 0 0x85e01c1080ba750640da0000292310949dbd, -1694, -1694⟩,
    ⟨1, 7764, 14, wide2 14 36 4 0 0x334150e532dc0663c30002a902cd8b47, -740, -740⟩,
    ⟨1, 20803, 15, wide2 15 36 4 0 0x7a92a7c9b30b5fbe9a25a3f15880005aba, 1454, 1454⟩,
    ⟨1, 21865, 16, wide2 16 36 4 0 0x1852600b776313ef731a9d3a657062b7, 113, 113⟩,
    ⟨1, 13369, 15, wide2 15 36 4 0 0x4a4ac830c3ce0a6ec0c1cbc51c80000187, -891, -891⟩,
    ⟨1, 20858, 15, wide2 15 36 4 0 0x585489c5d5cf9eef3aa0001045c4a53cb8, -2836, -2836⟩]
  P := []
  u := 0
theorem k22_38 : l22_38.Ok 359 := LocC.okD_sound (by decide +kernel)
noncomputable def r22_38 : DC.LR := ⟨(42, 1, 489679045), (42, 1, 490873149), 47, l22_38.El false, fun _ => [], l22_38.Ol false, fun i => Nat.mul 8563 (dgt l22_38.t l22_38.T i), false⟩
noncomputable def r22_38m : DC.LR := ⟨(42, 1, 489679045), (42, 1, 490873149), 150, l22_38.El true, fun _ => [], l22_38.Ol true, fun i => Nat.mul 8563 (dgt l22_38.t l22_38.T i), false⟩
noncomputable def l22_39 : LocC where
  n := 21
  N := 8
  t := 36
  K := 268435456
  k := 88119
  B := 12421313707
  E := [[755, 809], [], [], [], [364, 2266, 4450, 4453], [5427], [5463], []]
  O := [0, 2, 2, 2, 2, 6, 7, 8]
  T := wide2 12 36 3 0 0x3ebbb5e79ffe54b928103dfe
  H := wide2 29 36 3 0 0xa9f82e640e7737a7cfb4f72ab04cca0589d6cb13526dd35c992e2617dc
  oh := 0
  S := 356451788
  G := [⟨1, 17179, 16, wide2 16 36 3 0 0x8756845c000048ab0f147b5423c94874, 380, 380⟩,
    ⟨1, 14796, 15, wide2 15 36 3 0 0xacf10816f2267816d12ad240001ff7, -739, -739⟩,
    ⟨1, 18823, 15, wide2 15 36 3 0 0x111e3f15efd9d2caa62aed2f28d, 731, 731⟩,
    ⟨1, 10828, 15, wide2 15 36 3 0 0x1fd27053067ba388f29368b498, 381, 381⟩,
    ⟨1, 24744, 16, wide2 16 36 3 0 0xa1394e928da77d2ea4a39b4d000049b9, 3217, 3217⟩,
    ⟨1, 8710, 15, wide2 15 36 3 0 0xb1a80381eb9781977c07e94d9b, 318, 318⟩,
    ⟨1, 16986, 16, wide2 16 36 3 0 0x60521c38868468dd6776211a00003096, -197, -197⟩,
    ⟨1, 25686, 16, wide2 16 36 3 0 0x393db36cb62bab033295444b8372, -990, -990⟩]
  P := []
  u := 0
theorem k22_39 : l22_39.Ok 808 := LocC.okD_sound (by decide +kernel)
noncomputable def r22_39 : DC.LR := ⟨(42, 1, 489679045), (42, 1, 490873149), 73, l22_39.El false, fun _ => [], l22_39.Ol false, fun i => Nat.mul 8935 (dgt l22_39.t l22_39.T i), false⟩
noncomputable def r22_39m : DC.LR := ⟨(42, 1, 489679045), (42, 1, 490873149), 176, l22_39.El true, fun _ => [], l22_39.Ol true, fun i => Nat.mul 8935 (dgt l22_39.t l22_39.T i), false⟩
noncomputable def l22_40 : LocC where
  n := 21
  N := 6
  t := 36
  K := 268435456
  k := 124606
  B := 12425159370
  E := [[4417], [], [3636], [3399], [41, 4415, 5872], [], [], []]
  O := [0, 1, 1, 2, 3, 6, 6, 6]
  T := wide2 12 36 3 0 0x1cd922ffe3a11c10c6
  H := wide2 29 36 3 0 0x2974d6713353ef29688665c99249768c36798ecc9919
  oh := 0
  S := 347761464
  G := [⟨1, 29295, 16, wide2 16 36 3 0 0x3c94b64caec10000915959e8, -181, -181⟩,
    ⟨1, 18791, 16, wide2 16 36 3 0 0x4df3596b71e745b286c70000, -42, -42⟩,
    ⟨1, 17681, 16, wide2 16 36 3 0 0xd1634df43a3090b0000b793, -162, -162⟩,
    ⟨1, 26782, 16, wide2 16 36 3 0 0xdbe7bc3ace93470c00004663, 1920, 1920⟩,
    ⟨1, 6900, 15, wide2 15 36 3 0 0x22f13f7b7070a750a4d8000, 2120, 2120⟩,
    ⟨1, 11022, 15, wide2 15 36 3 0 0x230dc85376664e9800022db, -422, -422⟩]
  P := []
  u := 0
theorem k22_40 : l22_40.Ok 43 := LocC.okD_sound (by decide +kernel)
noncomputable def r22_40 : DC.LR := ⟨(42, 1, 489679045), (42, 1, 490873149), 10, l22_40.El false, fun _ => [], l22_40.Ol false, fun i => Nat.mul 11633 (dgt l22_40.t l22_40.T i), false⟩
noncomputable def r22_40m : DC.LR := ⟨(42, 1, 489679045), (42, 1, 490873149), 113, l22_40.El true, fun _ => [], l22_40.Ol true, fun i => Nat.mul 11633 (dgt l22_40.t l22_40.T i), false⟩
noncomputable def l22_41 : LocC where
  n := 21
  N := 4
  t := 36
  K := 268435456
  k := 23761
  B := 12391535520
  E := [[3293], [], [6318], [3401], [6235], [], [], []]
  O := [0, 1, 1, 2, 3, 4, 4, 4]
  T := wide2 12 36 2 0 0xffe9c80a4134
  H := wide2 29 36 2 0 0x92527cd5a20ea5e57c1b0300e38cf
  oh := 0
  S := 378026647
  G := [⟨1, 16351, 15, wide2 15 36 2 0 0x16afbebbe64, 518, 518⟩,
    ⟨1, 28246, 16, wide2 16 36 2 0 0x5825000069c1cfb7, 5, 5⟩,
    ⟨1, 40617, 16, wide2 16 36 2 0 0x466e0000cdcbdf61, -1676, -1676⟩,
    ⟨1, 15919, 16, wide2 16 36 2 0 0x23ad906504ee, -918, -918⟩]
  P := []
  u := 0
theorem k22_41 : l22_41.Ok 371 := LocC.okD_sound (by decide +kernel)
noncomputable def r22_41 : DC.LR := ⟨(42, 1, 489679045), (42, 1, 490873149), 55, l22_41.El false, fun _ => [], l22_41.Ol false, fun i => Nat.mul 6393 (dgt l22_41.t l22_41.T i), false⟩
noncomputable def r22_41m : DC.LR := ⟨(42, 1, 489679045), (42, 1, 490873149), 158, l22_41.El true, fun _ => [], l22_41.Ol true, fun i => Nat.mul 6393 (dgt l22_41.t l22_41.T i), false⟩
noncomputable def l22_42 : LocC where
  n := 21
  N := 4
  t := 36
  K := 268435456
  k := 63257
  B := 12398758306
  E := [[3395], [], [5833], [], [403, 404], [], [], []]
  O := [0, 1, 1, 2, 2, 4, 4, 4]
  T := wide2 12 36 2 0 0xb05ce31cffe
  H := wide2 29 36 2 0 0x9a490414a3300da82c6dd4eadd5ce
  oh := 0
  S := 337000170
  G := [⟨1, 17605, 15, wide2 15 36 2 0 0xc6d75abe37d, 1115, 1115⟩,
    ⟨1, 10643, 15, wide2 15 36 2 0 0x3f640003ac802fc, 318, 318⟩,
    ⟨1, 14485, 16, wide2 16 36 2 0 0x24812d188ce0000, -863, -863⟩,
    ⟨1, 15255, 15, wide2 15 36 2 0 0x3860c927fd80000, -533, -533⟩]
  P := []
  u := 0
theorem k22_42 : l22_42.Ok 1126 := LocC.okD_sound (by decide +kernel)
noncomputable def r22_42 : DC.LR := ⟨(42, 1, 489679045), (42, 1, 490873149), 98, l22_42.El false, fun _ => [], l22_42.Ol false, fun i => Nat.mul 12062 (dgt l22_42.t l22_42.T i), false⟩
noncomputable def r22_42m : DC.LR := ⟨(42, 1, 489679045), (42, 1, 490873149), 201, l22_42.El true, fun _ => [], l22_42.Ol true, fun i => Nat.mul 12062 (dgt l22_42.t l22_42.T i), false⟩
noncomputable def l22_43 : LocC where
  n := 21
  N := 1
  t := 36
  K := 268435456
  k := 687
  B := 12386120667
  E := [[], [], [], [], [], [], [13], []]
  O := [0, 0, 0, 0, 0, 0, 0, 1]
  T := wide2 12 36 1 0 0xff5
  H := wide2 29 36 1 0 0x11a664c7
  oh := 0
  S := 296117447
  G := [⟨1, 0, 11, wide2 11 36 1 0 0x406, 0, 0⟩]
  P := []
  u := 0
theorem k22_43 : l22_43.Ok 478 := LocC.okD_sound (by decide +kernel)
noncomputable def r22_43 : DC.LR := ⟨(42, 1, 489679045), (42, 1, 490873149), 66, l22_43.El false, fun _ => [], l22_43.Ol false, fun i => Nat.mul 262 (dgt l22_43.t l22_43.T i), false⟩
noncomputable def r22_43m : DC.LR := ⟨(42, 1, 489679045), (42, 1, 490873149), 169, l22_43.El true, fun _ => [], l22_43.Ol true, fun i => Nat.mul 262 (dgt l22_43.t l22_43.T i), false⟩
end BookCrossing.K8.Small.E22
