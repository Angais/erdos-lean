import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v2064380 : checked 20 2064380 = true := by decide +kernel
theorem v4128762 : checked 21 4128762 = true := by decide +kernel
theorem v8257526 : checked 22 8257526 = true := by decide +kernel
theorem v16515054 : checked 23 16515054 = true := by decide +kernel
theorem v33030110 : checked 24 33030110 = true := by decide +kernel
theorem v66060222 : checked 25 66060222 = true := by decide +kernel
theorem v132120446 : checked 26 132120446 = true := by decide +kernel
theorem v264240894 : checked 27 264240894 = true := by decide +kernel
theorem v528481790 : checked 28 528481790 = true := by decide +kernel
theorem v1056963582 : checked 29 1056963582 = true := by decide +kernel
theorem v2113927166 : checked 30 2113927166 = true := by decide +kernel
theorem v4227854334 : checked 31 4227854334 = true := by decide +kernel
theorem v8455708670 : checked 32 8455708670 = true := by decide +kernel
theorem v16911417342 : checked 33 16911417342 = true := by decide +kernel
theorem v33822834686 : checked 34 33822834686 = true := by decide +kernel
theorem v67645669374 : checked 35 67645669374 = true := by decide +kernel
theorem v135291338750 : checked 36 135291338750 = true := by decide +kernel
theorem v270582677502 : checked 37 270582677502 = true := by decide +kernel
theorem v541165355006 : checked 38 541165355006 = true := by decide +kernel
theorem v1082330710014 : checked 39 1082330710014 = true := by decide +kernel
theorem v2164661420030 : checked 40 2164661420030 = true := by decide +kernel
theorem v4329322840062 : checked 41 4329322840062 = true := by decide +kernel
theorem v8658645680126 : checked 42 8658645680126 = true := by decide +kernel
theorem v17317291360254 : checked 43 17317291360254 = true := by decide +kernel
theorem v34634582720510 : checked 44 34634582720510 = true := by decide +kernel
theorem v69269165441022 : checked 45 69269165441022 = true := by decide +kernel
theorem v138538330882046 : checked 46 138538330882046 = true := by decide +kernel
theorem v138538330882047 : checked 46 138538330882047 = true := by decide +kernel
theorem v69269165441023 : checked 45 69269165441023 = true := join 45 69269165441023 (by decide +kernel) v138538330882046 v138538330882047
theorem v34634582720511 : checked 44 34634582720511 = true := join 44 34634582720511 (by decide +kernel) v69269165441022 v69269165441023
theorem v17317291360255 : checked 43 17317291360255 = true := join 43 17317291360255 (by decide +kernel) v34634582720510 v34634582720511
theorem v8658645680127 : checked 42 8658645680127 = true := join 42 8658645680127 (by decide +kernel) v17317291360254 v17317291360255
theorem v4329322840063 : checked 41 4329322840063 = true := join 41 4329322840063 (by decide +kernel) v8658645680126 v8658645680127
theorem v2164661420031 : checked 40 2164661420031 = true := join 40 2164661420031 (by decide +kernel) v4329322840062 v4329322840063
theorem v1082330710015 : checked 39 1082330710015 = true := join 39 1082330710015 (by decide +kernel) v2164661420030 v2164661420031
theorem v541165355007 : checked 38 541165355007 = true := join 38 541165355007 (by decide +kernel) v1082330710014 v1082330710015
theorem v270582677503 : checked 37 270582677503 = true := join 37 270582677503 (by decide +kernel) v541165355006 v541165355007
theorem v135291338751 : checked 36 135291338751 = true := join 36 135291338751 (by decide +kernel) v270582677502 v270582677503
theorem v67645669375 : checked 35 67645669375 = true := join 35 67645669375 (by decide +kernel) v135291338750 v135291338751
theorem v33822834687 : checked 34 33822834687 = true := join 34 33822834687 (by decide +kernel) v67645669374 v67645669375
theorem v16911417343 : checked 33 16911417343 = true := join 33 16911417343 (by decide +kernel) v33822834686 v33822834687
theorem v8455708671 : checked 32 8455708671 = true := join 32 8455708671 (by decide +kernel) v16911417342 v16911417343
theorem v4227854335 : checked 31 4227854335 = true := join 31 4227854335 (by decide +kernel) v8455708670 v8455708671
theorem v2113927167 : checked 30 2113927167 = true := join 30 2113927167 (by decide +kernel) v4227854334 v4227854335
theorem v1056963583 : checked 29 1056963583 = true := join 29 1056963583 (by decide +kernel) v2113927166 v2113927167
theorem v528481791 : checked 28 528481791 = true := join 28 528481791 (by decide +kernel) v1056963582 v1056963583
theorem v264240895 : checked 27 264240895 = true := join 27 264240895 (by decide +kernel) v528481790 v528481791
theorem v132120447 : checked 26 132120447 = true := join 26 132120447 (by decide +kernel) v264240894 v264240895
theorem v66060223 : checked 25 66060223 = true := join 25 66060223 (by decide +kernel) v132120446 v132120447
theorem v33030111 : checked 24 33030111 = true := join 24 33030111 (by decide +kernel) v66060222 v66060223
theorem v16515055 : checked 23 16515055 = true := join 23 16515055 (by decide +kernel) v33030110 v33030111
theorem v8257527 : checked 22 8257527 = true := join 22 8257527 (by decide +kernel) v16515054 v16515055
theorem v4128763 : checked 21 4128763 = true := join 21 4128763 (by decide +kernel) v8257526 v8257527
theorem v2064381 : checked 20 2064381 = true := join 20 2064381 (by decide +kernel) v4128762 v4128763
theorem v1032190 : checked 19 1032190 = true := join 19 1032190 (by decide +kernel) v2064380 v2064381
theorem v4128764 : checked 21 4128764 = true := by decide +kernel
theorem v8257530 : checked 22 8257530 = true := by decide +kernel
theorem v16515062 : checked 23 16515062 = true := by decide +kernel
theorem v33030126 : checked 24 33030126 = true := by decide +kernel
theorem v66060254 : checked 25 66060254 = true := by decide +kernel
theorem v132120510 : checked 26 132120510 = true := by decide +kernel
theorem v264241022 : checked 27 264241022 = true := by decide +kernel
theorem v528482046 : checked 28 528482046 = true := by decide +kernel
theorem v1056964094 : checked 29 1056964094 = true := by decide +kernel
theorem v2113928190 : checked 30 2113928190 = true := by decide +kernel
theorem v4227856382 : checked 31 4227856382 = true := by decide +kernel
theorem v8455712766 : checked 32 8455712766 = true := by decide +kernel
theorem v16911425534 : checked 33 16911425534 = true := by decide +kernel
theorem v33822851070 : checked 34 33822851070 = true := by decide +kernel
theorem v67645702142 : checked 35 67645702142 = true := by decide +kernel
theorem v135291404286 : checked 36 135291404286 = true := by decide +kernel
theorem v270582808574 : checked 37 270582808574 = true := by decide +kernel
theorem v541165617150 : checked 38 541165617150 = true := by decide +kernel
theorem v1082331234302 : checked 39 1082331234302 = true := by decide +kernel
theorem v2164662468606 : checked 40 2164662468606 = true := by decide +kernel
theorem v4329324937214 : checked 41 4329324937214 = true := by decide +kernel
theorem v8658649874430 : checked 42 8658649874430 = true := by decide +kernel
theorem v17317299748862 : checked 43 17317299748862 = true := by decide +kernel
theorem v17317299748863 : checked 43 17317299748863 = true := by decide +kernel
theorem v8658649874431 : checked 42 8658649874431 = true := join 42 8658649874431 (by decide +kernel) v17317299748862 v17317299748863
theorem v4329324937215 : checked 41 4329324937215 = true := join 41 4329324937215 (by decide +kernel) v8658649874430 v8658649874431
theorem v2164662468607 : checked 40 2164662468607 = true := join 40 2164662468607 (by decide +kernel) v4329324937214 v4329324937215
theorem v1082331234303 : checked 39 1082331234303 = true := join 39 1082331234303 (by decide +kernel) v2164662468606 v2164662468607
theorem v541165617151 : checked 38 541165617151 = true := join 38 541165617151 (by decide +kernel) v1082331234302 v1082331234303
theorem v270582808575 : checked 37 270582808575 = true := join 37 270582808575 (by decide +kernel) v541165617150 v541165617151
theorem v135291404287 : checked 36 135291404287 = true := join 36 135291404287 (by decide +kernel) v270582808574 v270582808575
theorem v67645702143 : checked 35 67645702143 = true := join 35 67645702143 (by decide +kernel) v135291404286 v135291404287
theorem v33822851071 : checked 34 33822851071 = true := join 34 33822851071 (by decide +kernel) v67645702142 v67645702143
theorem v16911425535 : checked 33 16911425535 = true := join 33 16911425535 (by decide +kernel) v33822851070 v33822851071
theorem v8455712767 : checked 32 8455712767 = true := join 32 8455712767 (by decide +kernel) v16911425534 v16911425535
theorem v4227856383 : checked 31 4227856383 = true := join 31 4227856383 (by decide +kernel) v8455712766 v8455712767
theorem v2113928191 : checked 30 2113928191 = true := join 30 2113928191 (by decide +kernel) v4227856382 v4227856383
theorem v1056964095 : checked 29 1056964095 = true := join 29 1056964095 (by decide +kernel) v2113928190 v2113928191
theorem v528482047 : checked 28 528482047 = true := join 28 528482047 (by decide +kernel) v1056964094 v1056964095
theorem v264241023 : checked 27 264241023 = true := join 27 264241023 (by decide +kernel) v528482046 v528482047
theorem v132120511 : checked 26 132120511 = true := join 26 132120511 (by decide +kernel) v264241022 v264241023
theorem v66060255 : checked 25 66060255 = true := join 25 66060255 (by decide +kernel) v132120510 v132120511
theorem v33030127 : checked 24 33030127 = true := join 24 33030127 (by decide +kernel) v66060254 v66060255
theorem v16515063 : checked 23 16515063 = true := join 23 16515063 (by decide +kernel) v33030126 v33030127
theorem v8257531 : checked 22 8257531 = true := join 22 8257531 (by decide +kernel) v16515062 v16515063
theorem v4128765 : checked 21 4128765 = true := join 21 4128765 (by decide +kernel) v8257530 v8257531
theorem v2064382 : checked 20 2064382 = true := join 20 2064382 (by decide +kernel) v4128764 v4128765
theorem v8257532 : checked 22 8257532 = true := by decide +kernel
theorem v16515066 : checked 23 16515066 = true := by decide +kernel
theorem v33030134 : checked 24 33030134 = true := by decide +kernel
theorem v66060270 : checked 25 66060270 = true := by decide +kernel
theorem v132120542 : checked 26 132120542 = true := by decide +kernel
theorem v264241086 : checked 27 264241086 = true := by decide +kernel
theorem v528482174 : checked 28 528482174 = true := by decide +kernel
theorem v1056964350 : checked 29 1056964350 = true := by decide +kernel
theorem v2113928702 : checked 30 2113928702 = true := by decide +kernel
theorem v4227857406 : checked 31 4227857406 = true := by decide +kernel
theorem v8455714814 : checked 32 8455714814 = true := by decide +kernel
theorem v16911429630 : checked 33 16911429630 = true := by decide +kernel
theorem v33822859262 : checked 34 33822859262 = true := by decide +kernel
theorem v67645718526 : checked 35 67645718526 = true := by decide +kernel
theorem v135291437054 : checked 36 135291437054 = true := by decide +kernel
theorem v270582874110 : checked 37 270582874110 = true := by decide +kernel
theorem v541165748222 : checked 38 541165748222 = true := by decide +kernel
theorem v1082331496446 : checked 39 1082331496446 = true := by decide +kernel
theorem v2164662992894 : checked 40 2164662992894 = true := by decide +kernel
theorem v4329325985790 : checked 41 4329325985790 = true := by decide +kernel
theorem v8658651971582 : checked 42 8658651971582 = true := by decide +kernel
theorem v17317303943166 : checked 43 17317303943166 = true := by decide +kernel
theorem v34634607886334 : checked 44 34634607886334 = true := by decide +kernel
theorem v69269215772670 : checked 45 69269215772670 = true := by decide +kernel
theorem v138538431545342 : checked 46 138538431545342 = true := by decide +kernel
theorem v138538431545343 : checked 46 138538431545343 = true := by decide +kernel
theorem v69269215772671 : checked 45 69269215772671 = true := join 45 69269215772671 (by decide +kernel) v138538431545342 v138538431545343
theorem v34634607886335 : checked 44 34634607886335 = true := join 44 34634607886335 (by decide +kernel) v69269215772670 v69269215772671
theorem v17317303943167 : checked 43 17317303943167 = true := join 43 17317303943167 (by decide +kernel) v34634607886334 v34634607886335
theorem v8658651971583 : checked 42 8658651971583 = true := join 42 8658651971583 (by decide +kernel) v17317303943166 v17317303943167
theorem v4329325985791 : checked 41 4329325985791 = true := join 41 4329325985791 (by decide +kernel) v8658651971582 v8658651971583
theorem v2164662992895 : checked 40 2164662992895 = true := join 40 2164662992895 (by decide +kernel) v4329325985790 v4329325985791
theorem v1082331496447 : checked 39 1082331496447 = true := join 39 1082331496447 (by decide +kernel) v2164662992894 v2164662992895
theorem v541165748223 : checked 38 541165748223 = true := join 38 541165748223 (by decide +kernel) v1082331496446 v1082331496447
theorem v270582874111 : checked 37 270582874111 = true := join 37 270582874111 (by decide +kernel) v541165748222 v541165748223
theorem v135291437055 : checked 36 135291437055 = true := join 36 135291437055 (by decide +kernel) v270582874110 v270582874111
theorem v67645718527 : checked 35 67645718527 = true := join 35 67645718527 (by decide +kernel) v135291437054 v135291437055
theorem v33822859263 : checked 34 33822859263 = true := join 34 33822859263 (by decide +kernel) v67645718526 v67645718527
theorem v16911429631 : checked 33 16911429631 = true := join 33 16911429631 (by decide +kernel) v33822859262 v33822859263
theorem v8455714815 : checked 32 8455714815 = true := join 32 8455714815 (by decide +kernel) v16911429630 v16911429631
theorem v4227857407 : checked 31 4227857407 = true := join 31 4227857407 (by decide +kernel) v8455714814 v8455714815
theorem v2113928703 : checked 30 2113928703 = true := join 30 2113928703 (by decide +kernel) v4227857406 v4227857407
theorem v1056964351 : checked 29 1056964351 = true := join 29 1056964351 (by decide +kernel) v2113928702 v2113928703
theorem v528482175 : checked 28 528482175 = true := join 28 528482175 (by decide +kernel) v1056964350 v1056964351
theorem v264241087 : checked 27 264241087 = true := join 27 264241087 (by decide +kernel) v528482174 v528482175
theorem v132120543 : checked 26 132120543 = true := join 26 132120543 (by decide +kernel) v264241086 v264241087
theorem v66060271 : checked 25 66060271 = true := join 25 66060271 (by decide +kernel) v132120542 v132120543
theorem v33030135 : checked 24 33030135 = true := join 24 33030135 (by decide +kernel) v66060270 v66060271
theorem v16515067 : checked 23 16515067 = true := join 23 16515067 (by decide +kernel) v33030134 v33030135
theorem v8257533 : checked 22 8257533 = true := join 22 8257533 (by decide +kernel) v16515066 v16515067
theorem v4128766 : checked 21 4128766 = true := join 21 4128766 (by decide +kernel) v8257532 v8257533
theorem v16515068 : checked 23 16515068 = true := by decide +kernel
theorem v33030138 : checked 24 33030138 = true := by decide +kernel
theorem v66060278 : checked 25 66060278 = true := by decide +kernel
theorem v132120558 : checked 26 132120558 = true := by decide +kernel
theorem v264241118 : checked 27 264241118 = true := by decide +kernel
theorem v528482238 : checked 28 528482238 = true := by decide +kernel
theorem v1056964478 : checked 29 1056964478 = true := by decide +kernel
theorem v2113928958 : checked 30 2113928958 = true := by decide +kernel
theorem v4227857918 : checked 31 4227857918 = true := by decide +kernel
theorem v8455715838 : checked 32 8455715838 = true := by decide +kernel
theorem v16911431678 : checked 33 16911431678 = true := by decide +kernel
theorem v33822863358 : checked 34 33822863358 = true := by decide +kernel
theorem v67645726718 : checked 35 67645726718 = true := by decide +kernel
theorem v135291453438 : checked 36 135291453438 = true := by decide +kernel
theorem v270582906878 : checked 37 270582906878 = true := by decide +kernel
theorem v541165813758 : checked 38 541165813758 = true := by decide +kernel
theorem v1082331627518 : checked 39 1082331627518 = true := by decide +kernel
theorem v2164663255038 : checked 40 2164663255038 = true := by decide +kernel
theorem v4329326510078 : checked 41 4329326510078 = true := by decide +kernel
theorem v8658653020158 : checked 42 8658653020158 = true := by decide +kernel
theorem v17317306040318 : checked 43 17317306040318 = true := by decide +kernel
theorem v34634612080638 : checked 44 34634612080638 = true := by decide +kernel
theorem v69269224161278 : checked 45 69269224161278 = true := by decide +kernel
theorem v69269224161279 : checked 45 69269224161279 = true := by decide +kernel
theorem v34634612080639 : checked 44 34634612080639 = true := join 44 34634612080639 (by decide +kernel) v69269224161278 v69269224161279
theorem v17317306040319 : checked 43 17317306040319 = true := join 43 17317306040319 (by decide +kernel) v34634612080638 v34634612080639
theorem v8658653020159 : checked 42 8658653020159 = true := join 42 8658653020159 (by decide +kernel) v17317306040318 v17317306040319
theorem v4329326510079 : checked 41 4329326510079 = true := join 41 4329326510079 (by decide +kernel) v8658653020158 v8658653020159
theorem v2164663255039 : checked 40 2164663255039 = true := join 40 2164663255039 (by decide +kernel) v4329326510078 v4329326510079
theorem v1082331627519 : checked 39 1082331627519 = true := join 39 1082331627519 (by decide +kernel) v2164663255038 v2164663255039
theorem v541165813759 : checked 38 541165813759 = true := join 38 541165813759 (by decide +kernel) v1082331627518 v1082331627519
theorem v270582906879 : checked 37 270582906879 = true := join 37 270582906879 (by decide +kernel) v541165813758 v541165813759
theorem v135291453439 : checked 36 135291453439 = true := join 36 135291453439 (by decide +kernel) v270582906878 v270582906879
theorem v67645726719 : checked 35 67645726719 = true := join 35 67645726719 (by decide +kernel) v135291453438 v135291453439
theorem v33822863359 : checked 34 33822863359 = true := join 34 33822863359 (by decide +kernel) v67645726718 v67645726719
theorem v16911431679 : checked 33 16911431679 = true := join 33 16911431679 (by decide +kernel) v33822863358 v33822863359
theorem v8455715839 : checked 32 8455715839 = true := join 32 8455715839 (by decide +kernel) v16911431678 v16911431679
theorem v4227857919 : checked 31 4227857919 = true := join 31 4227857919 (by decide +kernel) v8455715838 v8455715839
theorem v2113928959 : checked 30 2113928959 = true := join 30 2113928959 (by decide +kernel) v4227857918 v4227857919
theorem v1056964479 : checked 29 1056964479 = true := join 29 1056964479 (by decide +kernel) v2113928958 v2113928959
theorem v528482239 : checked 28 528482239 = true := join 28 528482239 (by decide +kernel) v1056964478 v1056964479
theorem v264241119 : checked 27 264241119 = true := join 27 264241119 (by decide +kernel) v528482238 v528482239
theorem v132120559 : checked 26 132120559 = true := join 26 132120559 (by decide +kernel) v264241118 v264241119
theorem v66060279 : checked 25 66060279 = true := join 25 66060279 (by decide +kernel) v132120558 v132120559
theorem v33030139 : checked 24 33030139 = true := join 24 33030139 (by decide +kernel) v66060278 v66060279
theorem v16515069 : checked 23 16515069 = true := join 23 16515069 (by decide +kernel) v33030138 v33030139
theorem v8257534 : checked 22 8257534 = true := join 22 8257534 (by decide +kernel) v16515068 v16515069
theorem v33030140 : checked 24 33030140 = true := by decide +kernel
theorem v66060282 : checked 25 66060282 = true := by decide +kernel
theorem v132120566 : checked 26 132120566 = true := by decide +kernel
theorem v264241134 : checked 27 264241134 = true := by decide +kernel
theorem v528482270 : checked 28 528482270 = true := by decide +kernel
theorem v1056964542 : checked 29 1056964542 = true := by decide +kernel
theorem v2113929086 : checked 30 2113929086 = true := by decide +kernel
theorem v4227858174 : checked 31 4227858174 = true := by decide +kernel
theorem v8455716350 : checked 32 8455716350 = true := by decide +kernel
theorem v16911432702 : checked 33 16911432702 = true := by decide +kernel
theorem v33822865406 : checked 34 33822865406 = true := by decide +kernel
theorem v67645730814 : checked 35 67645730814 = true := by decide +kernel
theorem v135291461630 : checked 36 135291461630 = true := by decide +kernel
theorem v270582923262 : checked 37 270582923262 = true := by decide +kernel
theorem v541165846526 : checked 38 541165846526 = true := by decide +kernel
theorem v1082331693054 : checked 39 1082331693054 = true := by decide +kernel
theorem v2164663386110 : checked 40 2164663386110 = true := by decide +kernel
theorem v4329326772222 : checked 41 4329326772222 = true := by decide +kernel
theorem v8658653544446 : checked 42 8658653544446 = true := by decide +kernel
theorem v17317307088894 : checked 43 17317307088894 = true := by decide +kernel
theorem v34634614177790 : checked 44 34634614177790 = true := by decide +kernel
theorem v69269228355582 : checked 45 69269228355582 = true := by decide +kernel
theorem v69269228355583 : checked 45 69269228355583 = true := by decide +kernel
theorem v34634614177791 : checked 44 34634614177791 = true := join 44 34634614177791 (by decide +kernel) v69269228355582 v69269228355583
theorem v17317307088895 : checked 43 17317307088895 = true := join 43 17317307088895 (by decide +kernel) v34634614177790 v34634614177791
theorem v8658653544447 : checked 42 8658653544447 = true := join 42 8658653544447 (by decide +kernel) v17317307088894 v17317307088895
theorem v4329326772223 : checked 41 4329326772223 = true := join 41 4329326772223 (by decide +kernel) v8658653544446 v8658653544447
theorem v2164663386111 : checked 40 2164663386111 = true := join 40 2164663386111 (by decide +kernel) v4329326772222 v4329326772223
theorem v1082331693055 : checked 39 1082331693055 = true := join 39 1082331693055 (by decide +kernel) v2164663386110 v2164663386111
theorem v541165846527 : checked 38 541165846527 = true := join 38 541165846527 (by decide +kernel) v1082331693054 v1082331693055
theorem v270582923263 : checked 37 270582923263 = true := join 37 270582923263 (by decide +kernel) v541165846526 v541165846527
theorem v135291461631 : checked 36 135291461631 = true := join 36 135291461631 (by decide +kernel) v270582923262 v270582923263
theorem v67645730815 : checked 35 67645730815 = true := join 35 67645730815 (by decide +kernel) v135291461630 v135291461631
theorem v33822865407 : checked 34 33822865407 = true := join 34 33822865407 (by decide +kernel) v67645730814 v67645730815
theorem v16911432703 : checked 33 16911432703 = true := join 33 16911432703 (by decide +kernel) v33822865406 v33822865407
theorem v8455716351 : checked 32 8455716351 = true := join 32 8455716351 (by decide +kernel) v16911432702 v16911432703
theorem v4227858175 : checked 31 4227858175 = true := join 31 4227858175 (by decide +kernel) v8455716350 v8455716351
theorem v2113929087 : checked 30 2113929087 = true := join 30 2113929087 (by decide +kernel) v4227858174 v4227858175
theorem v1056964543 : checked 29 1056964543 = true := join 29 1056964543 (by decide +kernel) v2113929086 v2113929087
theorem v528482271 : checked 28 528482271 = true := join 28 528482271 (by decide +kernel) v1056964542 v1056964543
theorem v264241135 : checked 27 264241135 = true := join 27 264241135 (by decide +kernel) v528482270 v528482271
theorem v132120567 : checked 26 132120567 = true := join 26 132120567 (by decide +kernel) v264241134 v264241135
theorem v66060283 : checked 25 66060283 = true := join 25 66060283 (by decide +kernel) v132120566 v132120567
theorem v33030141 : checked 24 33030141 = true := join 24 33030141 (by decide +kernel) v66060282 v66060283
theorem v16515070 : checked 23 16515070 = true := join 23 16515070 (by decide +kernel) v33030140 v33030141

end Erdos789
