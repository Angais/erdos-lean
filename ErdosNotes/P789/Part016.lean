import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v12276 : checked 13 12276 = true := by decide +kernel
theorem v24554 : checked 14 24554 = true := by decide +kernel
theorem v49110 : checked 15 49110 = true := by decide +kernel
theorem v98222 : checked 16 98222 = true := by decide +kernel
theorem v196446 : checked 17 196446 = true := by decide +kernel
theorem v392894 : checked 18 392894 = true := by decide +kernel
theorem v785790 : checked 19 785790 = true := by decide +kernel
theorem v1571582 : checked 20 1571582 = true := by decide +kernel
theorem v3143166 : checked 21 3143166 = true := by decide +kernel
theorem v6286334 : checked 22 6286334 = true := by decide +kernel
theorem v12572670 : checked 23 12572670 = true := by decide +kernel
theorem v25145342 : checked 24 25145342 = true := by decide +kernel
theorem v50290686 : checked 25 50290686 = true := by decide +kernel
theorem v100581374 : checked 26 100581374 = true := by decide +kernel
theorem v201162750 : checked 27 201162750 = true := by decide +kernel
theorem v402325502 : checked 28 402325502 = true := by decide +kernel
theorem v804651006 : checked 29 804651006 = true := by decide +kernel
theorem v1609302014 : checked 30 1609302014 = true := by decide +kernel
theorem v3218604030 : checked 31 3218604030 = true := by decide +kernel
theorem v3218604031 : checked 31 3218604031 = true := by decide +kernel
theorem v1609302015 : checked 30 1609302015 = true := join 30 1609302015 (by decide +kernel) v3218604030 v3218604031
theorem v804651007 : checked 29 804651007 = true := join 29 804651007 (by decide +kernel) v1609302014 v1609302015
theorem v402325503 : checked 28 402325503 = true := join 28 402325503 (by decide +kernel) v804651006 v804651007
theorem v201162751 : checked 27 201162751 = true := join 27 201162751 (by decide +kernel) v402325502 v402325503
theorem v100581375 : checked 26 100581375 = true := join 26 100581375 (by decide +kernel) v201162750 v201162751
theorem v50290687 : checked 25 50290687 = true := join 25 50290687 (by decide +kernel) v100581374 v100581375
theorem v25145343 : checked 24 25145343 = true := join 24 25145343 (by decide +kernel) v50290686 v50290687
theorem v12572671 : checked 23 12572671 = true := join 23 12572671 (by decide +kernel) v25145342 v25145343
theorem v6286335 : checked 22 6286335 = true := join 22 6286335 (by decide +kernel) v12572670 v12572671
theorem v3143167 : checked 21 3143167 = true := join 21 3143167 (by decide +kernel) v6286334 v6286335
theorem v1571583 : checked 20 1571583 = true := join 20 1571583 (by decide +kernel) v3143166 v3143167
theorem v785791 : checked 19 785791 = true := join 19 785791 (by decide +kernel) v1571582 v1571583
theorem v392895 : checked 18 392895 = true := join 18 392895 (by decide +kernel) v785790 v785791
theorem v196447 : checked 17 196447 = true := join 17 196447 (by decide +kernel) v392894 v392895
theorem v98223 : checked 16 98223 = true := join 16 98223 (by decide +kernel) v196446 v196447
theorem v49111 : checked 15 49111 = true := join 15 49111 (by decide +kernel) v98222 v98223
theorem v24555 : checked 14 24555 = true := join 14 24555 (by decide +kernel) v49110 v49111
theorem v12277 : checked 13 12277 = true := join 13 12277 (by decide +kernel) v24554 v24555
theorem v6138 : checked 12 6138 = true := join 12 6138 (by decide +kernel) v12276 v12277
theorem v24556 : checked 14 24556 = true := by decide +kernel
theorem v49114 : checked 15 49114 = true := by decide +kernel
theorem v98230 : checked 16 98230 = true := by decide +kernel
theorem v196462 : checked 17 196462 = true := by decide +kernel
theorem v392926 : checked 18 392926 = true := by decide +kernel
theorem v785854 : checked 19 785854 = true := by decide +kernel
theorem v1571710 : checked 20 1571710 = true := by decide +kernel
theorem v3143422 : checked 21 3143422 = true := by decide +kernel
theorem v6286846 : checked 22 6286846 = true := by decide +kernel
theorem v12573694 : checked 23 12573694 = true := by decide +kernel
theorem v25147390 : checked 24 25147390 = true := by decide +kernel
theorem v50294782 : checked 25 50294782 = true := by decide +kernel
theorem v100589566 : checked 26 100589566 = true := by decide +kernel
theorem v201179134 : checked 27 201179134 = true := by decide +kernel
theorem v402358270 : checked 28 402358270 = true := by decide +kernel
theorem v804716542 : checked 29 804716542 = true := by decide +kernel
theorem v1609433086 : checked 30 1609433086 = true := by decide +kernel
theorem v3218866174 : checked 31 3218866174 = true := by decide +kernel
theorem v3218866175 : checked 31 3218866175 = true := by decide +kernel
theorem v1609433087 : checked 30 1609433087 = true := join 30 1609433087 (by decide +kernel) v3218866174 v3218866175
theorem v804716543 : checked 29 804716543 = true := join 29 804716543 (by decide +kernel) v1609433086 v1609433087
theorem v402358271 : checked 28 402358271 = true := join 28 402358271 (by decide +kernel) v804716542 v804716543
theorem v201179135 : checked 27 201179135 = true := join 27 201179135 (by decide +kernel) v402358270 v402358271
theorem v100589567 : checked 26 100589567 = true := join 26 100589567 (by decide +kernel) v201179134 v201179135
theorem v50294783 : checked 25 50294783 = true := join 25 50294783 (by decide +kernel) v100589566 v100589567
theorem v25147391 : checked 24 25147391 = true := join 24 25147391 (by decide +kernel) v50294782 v50294783
theorem v12573695 : checked 23 12573695 = true := join 23 12573695 (by decide +kernel) v25147390 v25147391
theorem v6286847 : checked 22 6286847 = true := join 22 6286847 (by decide +kernel) v12573694 v12573695
theorem v3143423 : checked 21 3143423 = true := join 21 3143423 (by decide +kernel) v6286846 v6286847
theorem v1571711 : checked 20 1571711 = true := join 20 1571711 (by decide +kernel) v3143422 v3143423
theorem v785855 : checked 19 785855 = true := join 19 785855 (by decide +kernel) v1571710 v1571711
theorem v392927 : checked 18 392927 = true := join 18 392927 (by decide +kernel) v785854 v785855
theorem v196463 : checked 17 196463 = true := join 17 196463 (by decide +kernel) v392926 v392927
theorem v98231 : checked 16 98231 = true := join 16 98231 (by decide +kernel) v196462 v196463
theorem v49115 : checked 15 49115 = true := join 15 49115 (by decide +kernel) v98230 v98231
theorem v24557 : checked 14 24557 = true := join 14 24557 (by decide +kernel) v49114 v49115
theorem v12278 : checked 13 12278 = true := join 13 12278 (by decide +kernel) v24556 v24557
theorem v49116 : checked 15 49116 = true := by decide +kernel
theorem v98234 : checked 16 98234 = true := by decide +kernel
theorem v196470 : checked 17 196470 = true := by decide +kernel
theorem v392942 : checked 18 392942 = true := by decide +kernel
theorem v785886 : checked 19 785886 = true := by decide +kernel
theorem v1571774 : checked 20 1571774 = true := by decide +kernel
theorem v3143550 : checked 21 3143550 = true := by decide +kernel
theorem v6287102 : checked 22 6287102 = true := by decide +kernel
theorem v12574206 : checked 23 12574206 = true := by decide +kernel
theorem v25148414 : checked 24 25148414 = true := by decide +kernel
theorem v50296830 : checked 25 50296830 = true := by decide +kernel
theorem v100593662 : checked 26 100593662 = true := by decide +kernel
theorem v201187326 : checked 27 201187326 = true := by decide +kernel
theorem v402374654 : checked 28 402374654 = true := by decide +kernel
theorem v804749310 : checked 29 804749310 = true := by decide +kernel
theorem v1609498622 : checked 30 1609498622 = true := by decide +kernel
theorem v3218997246 : checked 31 3218997246 = true := by decide +kernel
theorem v3218997247 : checked 31 3218997247 = true := by decide +kernel
theorem v1609498623 : checked 30 1609498623 = true := join 30 1609498623 (by decide +kernel) v3218997246 v3218997247
theorem v804749311 : checked 29 804749311 = true := join 29 804749311 (by decide +kernel) v1609498622 v1609498623
theorem v402374655 : checked 28 402374655 = true := join 28 402374655 (by decide +kernel) v804749310 v804749311
theorem v201187327 : checked 27 201187327 = true := join 27 201187327 (by decide +kernel) v402374654 v402374655
theorem v100593663 : checked 26 100593663 = true := join 26 100593663 (by decide +kernel) v201187326 v201187327
theorem v50296831 : checked 25 50296831 = true := join 25 50296831 (by decide +kernel) v100593662 v100593663
theorem v25148415 : checked 24 25148415 = true := join 24 25148415 (by decide +kernel) v50296830 v50296831
theorem v12574207 : checked 23 12574207 = true := join 23 12574207 (by decide +kernel) v25148414 v25148415
theorem v6287103 : checked 22 6287103 = true := join 22 6287103 (by decide +kernel) v12574206 v12574207
theorem v3143551 : checked 21 3143551 = true := join 21 3143551 (by decide +kernel) v6287102 v6287103
theorem v1571775 : checked 20 1571775 = true := join 20 1571775 (by decide +kernel) v3143550 v3143551
theorem v785887 : checked 19 785887 = true := join 19 785887 (by decide +kernel) v1571774 v1571775
theorem v392943 : checked 18 392943 = true := join 18 392943 (by decide +kernel) v785886 v785887
theorem v196471 : checked 17 196471 = true := join 17 196471 (by decide +kernel) v392942 v392943
theorem v98235 : checked 16 98235 = true := join 16 98235 (by decide +kernel) v196470 v196471
theorem v49117 : checked 15 49117 = true := join 15 49117 (by decide +kernel) v98234 v98235
theorem v24558 : checked 14 24558 = true := join 14 24558 (by decide +kernel) v49116 v49117
theorem v98236 : checked 16 98236 = true := by decide +kernel
theorem v196474 : checked 17 196474 = true := by decide +kernel
theorem v392950 : checked 18 392950 = true := by decide +kernel
theorem v785902 : checked 19 785902 = true := by decide +kernel
theorem v1571806 : checked 20 1571806 = true := by decide +kernel
theorem v3143614 : checked 21 3143614 = true := by decide +kernel
theorem v6287230 : checked 22 6287230 = true := by decide +kernel
theorem v12574462 : checked 23 12574462 = true := by decide +kernel
theorem v25148926 : checked 24 25148926 = true := by decide +kernel
theorem v50297854 : checked 25 50297854 = true := by decide +kernel
theorem v100595710 : checked 26 100595710 = true := by decide +kernel
theorem v201191422 : checked 27 201191422 = true := by decide +kernel
theorem v402382846 : checked 28 402382846 = true := by decide +kernel
theorem v804765694 : checked 29 804765694 = true := by decide +kernel
theorem v1609531390 : checked 30 1609531390 = true := by decide +kernel
theorem v3219062782 : checked 31 3219062782 = true := by decide +kernel
theorem v3219062783 : checked 31 3219062783 = true := by decide +kernel
theorem v1609531391 : checked 30 1609531391 = true := join 30 1609531391 (by decide +kernel) v3219062782 v3219062783
theorem v804765695 : checked 29 804765695 = true := join 29 804765695 (by decide +kernel) v1609531390 v1609531391
theorem v402382847 : checked 28 402382847 = true := join 28 402382847 (by decide +kernel) v804765694 v804765695
theorem v201191423 : checked 27 201191423 = true := join 27 201191423 (by decide +kernel) v402382846 v402382847
theorem v100595711 : checked 26 100595711 = true := join 26 100595711 (by decide +kernel) v201191422 v201191423
theorem v50297855 : checked 25 50297855 = true := join 25 50297855 (by decide +kernel) v100595710 v100595711
theorem v25148927 : checked 24 25148927 = true := join 24 25148927 (by decide +kernel) v50297854 v50297855
theorem v12574463 : checked 23 12574463 = true := join 23 12574463 (by decide +kernel) v25148926 v25148927
theorem v6287231 : checked 22 6287231 = true := join 22 6287231 (by decide +kernel) v12574462 v12574463
theorem v3143615 : checked 21 3143615 = true := join 21 3143615 (by decide +kernel) v6287230 v6287231
theorem v1571807 : checked 20 1571807 = true := join 20 1571807 (by decide +kernel) v3143614 v3143615
theorem v785903 : checked 19 785903 = true := join 19 785903 (by decide +kernel) v1571806 v1571807
theorem v392951 : checked 18 392951 = true := join 18 392951 (by decide +kernel) v785902 v785903
theorem v196475 : checked 17 196475 = true := join 17 196475 (by decide +kernel) v392950 v392951
theorem v98237 : checked 16 98237 = true := join 16 98237 (by decide +kernel) v196474 v196475
theorem v49118 : checked 15 49118 = true := join 15 49118 (by decide +kernel) v98236 v98237
theorem v196476 : checked 17 196476 = true := by decide +kernel
theorem v392954 : checked 18 392954 = true := by decide +kernel
theorem v785910 : checked 19 785910 = true := by decide +kernel
theorem v1571822 : checked 20 1571822 = true := by decide +kernel
theorem v3143646 : checked 21 3143646 = true := by decide +kernel
theorem v6287294 : checked 22 6287294 = true := by decide +kernel
theorem v12574590 : checked 23 12574590 = true := by decide +kernel
theorem v25149182 : checked 24 25149182 = true := by decide +kernel
theorem v50298366 : checked 25 50298366 = true := by decide +kernel
theorem v100596734 : checked 26 100596734 = true := by decide +kernel
theorem v201193470 : checked 27 201193470 = true := by decide +kernel
theorem v402386942 : checked 28 402386942 = true := by decide +kernel
theorem v804773886 : checked 29 804773886 = true := by decide +kernel
theorem v1609547774 : checked 30 1609547774 = true := by decide +kernel
theorem v3219095550 : checked 31 3219095550 = true := by decide +kernel
theorem v3219095551 : checked 31 3219095551 = true := by decide +kernel
theorem v1609547775 : checked 30 1609547775 = true := join 30 1609547775 (by decide +kernel) v3219095550 v3219095551
theorem v804773887 : checked 29 804773887 = true := join 29 804773887 (by decide +kernel) v1609547774 v1609547775
theorem v402386943 : checked 28 402386943 = true := join 28 402386943 (by decide +kernel) v804773886 v804773887
theorem v201193471 : checked 27 201193471 = true := join 27 201193471 (by decide +kernel) v402386942 v402386943
theorem v100596735 : checked 26 100596735 = true := join 26 100596735 (by decide +kernel) v201193470 v201193471
theorem v50298367 : checked 25 50298367 = true := join 25 50298367 (by decide +kernel) v100596734 v100596735
theorem v25149183 : checked 24 25149183 = true := join 24 25149183 (by decide +kernel) v50298366 v50298367
theorem v12574591 : checked 23 12574591 = true := join 23 12574591 (by decide +kernel) v25149182 v25149183
theorem v6287295 : checked 22 6287295 = true := join 22 6287295 (by decide +kernel) v12574590 v12574591
theorem v3143647 : checked 21 3143647 = true := join 21 3143647 (by decide +kernel) v6287294 v6287295
theorem v1571823 : checked 20 1571823 = true := join 20 1571823 (by decide +kernel) v3143646 v3143647
theorem v785911 : checked 19 785911 = true := join 19 785911 (by decide +kernel) v1571822 v1571823
theorem v392955 : checked 18 392955 = true := join 18 392955 (by decide +kernel) v785910 v785911
theorem v196477 : checked 17 196477 = true := join 17 196477 (by decide +kernel) v392954 v392955
theorem v98238 : checked 16 98238 = true := join 16 98238 (by decide +kernel) v196476 v196477
theorem v392956 : checked 18 392956 = true := by decide +kernel
theorem v785914 : checked 19 785914 = true := by decide +kernel
theorem v1571830 : checked 20 1571830 = true := by decide +kernel
theorem v3143662 : checked 21 3143662 = true := by decide +kernel
theorem v6287326 : checked 22 6287326 = true := by decide +kernel
theorem v12574654 : checked 23 12574654 = true := by decide +kernel
theorem v25149310 : checked 24 25149310 = true := by decide +kernel
theorem v50298622 : checked 25 50298622 = true := by decide +kernel
theorem v100597246 : checked 26 100597246 = true := by decide +kernel
theorem v201194494 : checked 27 201194494 = true := by decide +kernel
theorem v402388990 : checked 28 402388990 = true := by decide +kernel
theorem v804777982 : checked 29 804777982 = true := by decide +kernel
theorem v1609555966 : checked 30 1609555966 = true := by decide +kernel
theorem v3219111934 : checked 31 3219111934 = true := by decide +kernel
theorem v3219111935 : checked 31 3219111935 = true := by decide +kernel
theorem v1609555967 : checked 30 1609555967 = true := join 30 1609555967 (by decide +kernel) v3219111934 v3219111935
theorem v804777983 : checked 29 804777983 = true := join 29 804777983 (by decide +kernel) v1609555966 v1609555967
theorem v402388991 : checked 28 402388991 = true := join 28 402388991 (by decide +kernel) v804777982 v804777983
theorem v201194495 : checked 27 201194495 = true := join 27 201194495 (by decide +kernel) v402388990 v402388991
theorem v100597247 : checked 26 100597247 = true := join 26 100597247 (by decide +kernel) v201194494 v201194495
theorem v50298623 : checked 25 50298623 = true := join 25 50298623 (by decide +kernel) v100597246 v100597247
theorem v25149311 : checked 24 25149311 = true := join 24 25149311 (by decide +kernel) v50298622 v50298623
theorem v12574655 : checked 23 12574655 = true := join 23 12574655 (by decide +kernel) v25149310 v25149311
theorem v6287327 : checked 22 6287327 = true := join 22 6287327 (by decide +kernel) v12574654 v12574655
theorem v3143663 : checked 21 3143663 = true := join 21 3143663 (by decide +kernel) v6287326 v6287327
theorem v1571831 : checked 20 1571831 = true := join 20 1571831 (by decide +kernel) v3143662 v3143663
theorem v785915 : checked 19 785915 = true := join 19 785915 (by decide +kernel) v1571830 v1571831
theorem v392957 : checked 18 392957 = true := join 18 392957 (by decide +kernel) v785914 v785915
theorem v196478 : checked 17 196478 = true := join 17 196478 (by decide +kernel) v392956 v392957

end Erdos789
