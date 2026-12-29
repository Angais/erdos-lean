import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v1008 : checked 9 1008 = true := by decide +kernel
theorem v2018 : checked 10 2018 = true := by decide +kernel
theorem v4038 : checked 11 4038 = true := by decide +kernel
theorem v8078 : checked 12 8078 = true := by decide +kernel
theorem v16158 : checked 13 16158 = true := by decide +kernel
theorem v32318 : checked 14 32318 = true := by decide +kernel
theorem v64638 : checked 15 64638 = true := by decide +kernel
theorem v129278 : checked 16 129278 = true := by decide +kernel
theorem v258558 : checked 17 258558 = true := by decide +kernel
theorem v517118 : checked 18 517118 = true := by decide +kernel
theorem v517119 : checked 18 517119 = true := by decide +kernel
theorem v258559 : checked 17 258559 = true := join 17 258559 (by decide +kernel) v517118 v517119
theorem v129279 : checked 16 129279 = true := join 16 129279 (by decide +kernel) v258558 v258559
theorem v64639 : checked 15 64639 = true := join 15 64639 (by decide +kernel) v129278 v129279
theorem v32319 : checked 14 32319 = true := join 14 32319 (by decide +kernel) v64638 v64639
theorem v16159 : checked 13 16159 = true := join 13 16159 (by decide +kernel) v32318 v32319
theorem v8079 : checked 12 8079 = true := join 12 8079 (by decide +kernel) v16158 v16159
theorem v4039 : checked 11 4039 = true := join 11 4039 (by decide +kernel) v8078 v8079
theorem v2019 : checked 10 2019 = true := join 10 2019 (by decide +kernel) v4038 v4039
theorem v1009 : checked 9 1009 = true := join 9 1009 (by decide +kernel) v2018 v2019
theorem v504 : checked 8 504 = true := join 8 504 (by decide +kernel) v1008 v1009
theorem v2020 : checked 10 2020 = true := by decide +kernel
theorem v4042 : checked 11 4042 = true := by decide +kernel
theorem v8086 : checked 12 8086 = true := by decide +kernel
theorem v16174 : checked 13 16174 = true := by decide +kernel
theorem v32350 : checked 14 32350 = true := by decide +kernel
theorem v64702 : checked 15 64702 = true := by decide +kernel
theorem v129406 : checked 16 129406 = true := by decide +kernel
theorem v258814 : checked 17 258814 = true := by decide +kernel
theorem v517630 : checked 18 517630 = true := by decide +kernel
theorem v517631 : checked 18 517631 = true := by decide +kernel
theorem v258815 : checked 17 258815 = true := join 17 258815 (by decide +kernel) v517630 v517631
theorem v129407 : checked 16 129407 = true := join 16 129407 (by decide +kernel) v258814 v258815
theorem v64703 : checked 15 64703 = true := join 15 64703 (by decide +kernel) v129406 v129407
theorem v32351 : checked 14 32351 = true := join 14 32351 (by decide +kernel) v64702 v64703
theorem v16175 : checked 13 16175 = true := join 13 16175 (by decide +kernel) v32350 v32351
theorem v8087 : checked 12 8087 = true := join 12 8087 (by decide +kernel) v16174 v16175
theorem v4043 : checked 11 4043 = true := join 11 4043 (by decide +kernel) v8086 v8087
theorem v2021 : checked 10 2021 = true := join 10 2021 (by decide +kernel) v4042 v4043
theorem v1010 : checked 9 1010 = true := join 9 1010 (by decide +kernel) v2020 v2021
theorem v4044 : checked 11 4044 = true := by decide +kernel
theorem v8090 : checked 12 8090 = true := by decide +kernel
theorem v16182 : checked 13 16182 = true := by decide +kernel
theorem v32366 : checked 14 32366 = true := by decide +kernel
theorem v64734 : checked 15 64734 = true := by decide +kernel
theorem v129470 : checked 16 129470 = true := by decide +kernel
theorem v258942 : checked 17 258942 = true := by decide +kernel
theorem v258943 : checked 17 258943 = true := by decide +kernel
theorem v129471 : checked 16 129471 = true := join 16 129471 (by decide +kernel) v258942 v258943
theorem v64735 : checked 15 64735 = true := join 15 64735 (by decide +kernel) v129470 v129471
theorem v32367 : checked 14 32367 = true := join 14 32367 (by decide +kernel) v64734 v64735
theorem v16183 : checked 13 16183 = true := join 13 16183 (by decide +kernel) v32366 v32367
theorem v8091 : checked 12 8091 = true := join 12 8091 (by decide +kernel) v16182 v16183
theorem v4045 : checked 11 4045 = true := join 11 4045 (by decide +kernel) v8090 v8091
theorem v2022 : checked 10 2022 = true := join 10 2022 (by decide +kernel) v4044 v4045
theorem v8092 : checked 12 8092 = true := by decide +kernel
theorem v16186 : checked 13 16186 = true := by decide +kernel
theorem v32374 : checked 14 32374 = true := by decide +kernel
theorem v64750 : checked 15 64750 = true := by decide +kernel
theorem v129502 : checked 16 129502 = true := by decide +kernel
theorem v259006 : checked 17 259006 = true := by decide +kernel
theorem v259007 : checked 17 259007 = true := by decide +kernel
theorem v129503 : checked 16 129503 = true := join 16 129503 (by decide +kernel) v259006 v259007
theorem v64751 : checked 15 64751 = true := join 15 64751 (by decide +kernel) v129502 v129503
theorem v32375 : checked 14 32375 = true := join 14 32375 (by decide +kernel) v64750 v64751
theorem v16187 : checked 13 16187 = true := join 13 16187 (by decide +kernel) v32374 v32375
theorem v8093 : checked 12 8093 = true := join 12 8093 (by decide +kernel) v16186 v16187
theorem v4046 : checked 11 4046 = true := join 11 4046 (by decide +kernel) v8092 v8093
theorem v16188 : checked 13 16188 = true := by decide +kernel
theorem v32378 : checked 14 32378 = true := by decide +kernel
theorem v64758 : checked 15 64758 = true := by decide +kernel
theorem v129518 : checked 16 129518 = true := by decide +kernel
theorem v129519 : checked 16 129519 = true := by decide +kernel
theorem v64759 : checked 15 64759 = true := join 15 64759 (by decide +kernel) v129518 v129519
theorem v32379 : checked 14 32379 = true := join 14 32379 (by decide +kernel) v64758 v64759
theorem v16189 : checked 13 16189 = true := join 13 16189 (by decide +kernel) v32378 v32379
theorem v8094 : checked 12 8094 = true := join 12 8094 (by decide +kernel) v16188 v16189
theorem v32380 : checked 14 32380 = true := by decide +kernel
theorem v64762 : checked 15 64762 = true := by decide +kernel
theorem v129526 : checked 16 129526 = true := by decide +kernel
theorem v129527 : checked 16 129527 = true := by decide +kernel
theorem v64763 : checked 15 64763 = true := join 15 64763 (by decide +kernel) v129526 v129527
theorem v32381 : checked 14 32381 = true := join 14 32381 (by decide +kernel) v64762 v64763
theorem v16190 : checked 13 16190 = true := join 13 16190 (by decide +kernel) v32380 v32381
theorem v64764 : checked 15 64764 = true := by decide +kernel
theorem v129530 : checked 16 129530 = true := by decide +kernel
theorem v259062 : checked 17 259062 = true := by decide +kernel
theorem v259063 : checked 17 259063 = true := by decide +kernel
theorem v129531 : checked 16 129531 = true := join 16 129531 (by decide +kernel) v259062 v259063
theorem v64765 : checked 15 64765 = true := join 15 64765 (by decide +kernel) v129530 v129531
theorem v32382 : checked 14 32382 = true := join 14 32382 (by decide +kernel) v64764 v64765
theorem v129532 : checked 16 129532 = true := by decide +kernel
theorem v259066 : checked 17 259066 = true := by decide +kernel
theorem v259067 : checked 17 259067 = true := by decide +kernel
theorem v129533 : checked 16 129533 = true := join 16 129533 (by decide +kernel) v259066 v259067
theorem v64766 : checked 15 64766 = true := join 15 64766 (by decide +kernel) v129532 v129533
theorem v129534 : checked 16 129534 = true := by decide +kernel
theorem v518140 : checked 18 518140 = true := by decide +kernel
theorem v1036282 : checked 19 1036282 = true := by decide +kernel
theorem v2072566 : checked 20 2072566 = true := by decide +kernel
theorem v4145134 : checked 21 4145134 = true := by decide +kernel
theorem v8290270 : checked 22 8290270 = true := by decide +kernel
theorem v16580542 : checked 23 16580542 = true := by decide +kernel
theorem v33161086 : checked 24 33161086 = true := by decide +kernel
theorem v33161087 : checked 24 33161087 = true := by decide +kernel
theorem v16580543 : checked 23 16580543 = true := join 23 16580543 (by decide +kernel) v33161086 v33161087
theorem v8290271 : checked 22 8290271 = true := join 22 8290271 (by decide +kernel) v16580542 v16580543
theorem v4145135 : checked 21 4145135 = true := join 21 4145135 (by decide +kernel) v8290270 v8290271
theorem v2072567 : checked 20 2072567 = true := join 20 2072567 (by decide +kernel) v4145134 v4145135
theorem v1036283 : checked 19 1036283 = true := join 19 1036283 (by decide +kernel) v2072566 v2072567
theorem v518141 : checked 18 518141 = true := join 18 518141 (by decide +kernel) v1036282 v1036283
theorem v259070 : checked 17 259070 = true := join 17 259070 (by decide +kernel) v518140 v518141
theorem v518142 : checked 18 518142 = true := by decide +kernel
theorem v1036286 : checked 19 1036286 = true := by decide +kernel
theorem v2072574 : checked 20 2072574 = true := by decide +kernel
theorem v4145150 : checked 21 4145150 = true := by decide +kernel
theorem v8290302 : checked 22 8290302 = true := by decide +kernel
theorem v16580606 : checked 23 16580606 = true := by decide +kernel
theorem v33161214 : checked 24 33161214 = true := by decide +kernel
theorem v66322430 : checked 25 66322430 = true := by decide +kernel
theorem v132644862 : checked 26 132644862 = true := by decide +kernel
theorem v265289726 : checked 27 265289726 = true := by decide +kernel
theorem v530579454 : checked 28 530579454 = true := by decide +kernel
theorem v1061158910 : checked 29 1061158910 = true := by decide +kernel
theorem v2122317822 : checked 30 2122317822 = true := by decide +kernel
theorem v4244635646 : checked 31 4244635646 = true := by decide +kernel
theorem v8489271294 : checked 32 8489271294 = true := by decide +kernel
theorem v16978542590 : checked 33 16978542590 = true := by decide +kernel
theorem v33957085182 : checked 34 33957085182 = true := by decide +kernel
theorem v67914170366 : checked 35 67914170366 = true := by decide +kernel
theorem v135828340734 : checked 36 135828340734 = true := by decide +kernel
theorem v271656681470 : checked 37 271656681470 = true := by decide +kernel
theorem v543313362942 : checked 38 543313362942 = true := by decide +kernel
theorem v1086626725886 : checked 39 1086626725886 = true := by decide +kernel
theorem v2173253451774 : checked 40 2173253451774 = true := by decide +kernel
theorem v4346506903550 : checked 41 4346506903550 = true := by decide +kernel
theorem v8693013807102 : checked 42 8693013807102 = true := by decide +kernel
theorem v17386027614206 : checked 43 17386027614206 = true := by decide +kernel
theorem v34772055228414 : checked 44 34772055228414 = true := by decide +kernel
theorem v34772055228415 : checked 44 34772055228415 = true := by decide +kernel
theorem v17386027614207 : checked 43 17386027614207 = true := join 43 17386027614207 (by decide +kernel) v34772055228414 v34772055228415
theorem v8693013807103 : checked 42 8693013807103 = true := join 42 8693013807103 (by decide +kernel) v17386027614206 v17386027614207
theorem v4346506903551 : checked 41 4346506903551 = true := join 41 4346506903551 (by decide +kernel) v8693013807102 v8693013807103
theorem v2173253451775 : checked 40 2173253451775 = true := join 40 2173253451775 (by decide +kernel) v4346506903550 v4346506903551
theorem v1086626725887 : checked 39 1086626725887 = true := join 39 1086626725887 (by decide +kernel) v2173253451774 v2173253451775
theorem v543313362943 : checked 38 543313362943 = true := join 38 543313362943 (by decide +kernel) v1086626725886 v1086626725887
theorem v271656681471 : checked 37 271656681471 = true := join 37 271656681471 (by decide +kernel) v543313362942 v543313362943
theorem v135828340735 : checked 36 135828340735 = true := join 36 135828340735 (by decide +kernel) v271656681470 v271656681471
theorem v67914170367 : checked 35 67914170367 = true := join 35 67914170367 (by decide +kernel) v135828340734 v135828340735
theorem v33957085183 : checked 34 33957085183 = true := join 34 33957085183 (by decide +kernel) v67914170366 v67914170367
theorem v16978542591 : checked 33 16978542591 = true := join 33 16978542591 (by decide +kernel) v33957085182 v33957085183
theorem v8489271295 : checked 32 8489271295 = true := join 32 8489271295 (by decide +kernel) v16978542590 v16978542591
theorem v4244635647 : checked 31 4244635647 = true := join 31 4244635647 (by decide +kernel) v8489271294 v8489271295
theorem v2122317823 : checked 30 2122317823 = true := join 30 2122317823 (by decide +kernel) v4244635646 v4244635647
theorem v1061158911 : checked 29 1061158911 = true := join 29 1061158911 (by decide +kernel) v2122317822 v2122317823
theorem v530579455 : checked 28 530579455 = true := join 28 530579455 (by decide +kernel) v1061158910 v1061158911
theorem v265289727 : checked 27 265289727 = true := join 27 265289727 (by decide +kernel) v530579454 v530579455
theorem v132644863 : checked 26 132644863 = true := join 26 132644863 (by decide +kernel) v265289726 v265289727
theorem v66322431 : checked 25 66322431 = true := join 25 66322431 (by decide +kernel) v132644862 v132644863
theorem v33161215 : checked 24 33161215 = true := join 24 33161215 (by decide +kernel) v66322430 v66322431
theorem v16580607 : checked 23 16580607 = true := join 23 16580607 (by decide +kernel) v33161214 v33161215
theorem v8290303 : checked 22 8290303 = true := join 22 8290303 (by decide +kernel) v16580606 v16580607
theorem v4145151 : checked 21 4145151 = true := join 21 4145151 (by decide +kernel) v8290302 v8290303
theorem v2072575 : checked 20 2072575 = true := join 20 2072575 (by decide +kernel) v4145150 v4145151
theorem v1036287 : checked 19 1036287 = true := join 19 1036287 (by decide +kernel) v2072574 v2072575
theorem v518143 : checked 18 518143 = true := join 18 518143 (by decide +kernel) v1036286 v1036287
theorem v259071 : checked 17 259071 = true := join 17 259071 (by decide +kernel) v518142 v518143
theorem v129535 : checked 16 129535 = true := join 16 129535 (by decide +kernel) v259070 v259071
theorem v64767 : checked 15 64767 = true := join 15 64767 (by decide +kernel) v129534 v129535
theorem v32383 : checked 14 32383 = true := join 14 32383 (by decide +kernel) v64766 v64767
theorem v16191 : checked 13 16191 = true := join 13 16191 (by decide +kernel) v32382 v32383
theorem v8095 : checked 12 8095 = true := join 12 8095 (by decide +kernel) v16190 v16191
theorem v4047 : checked 11 4047 = true := join 11 4047 (by decide +kernel) v8094 v8095
theorem v2023 : checked 10 2023 = true := join 10 2023 (by decide +kernel) v4046 v4047
theorem v1011 : checked 9 1011 = true := join 9 1011 (by decide +kernel) v2022 v2023
theorem v505 : checked 8 505 = true := join 8 505 (by decide +kernel) v1010 v1011
theorem v252 : checked 7 252 = true := join 7 252 (by decide +kernel) v504 v505

end Erdos789
