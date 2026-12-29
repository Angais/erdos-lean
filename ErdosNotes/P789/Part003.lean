import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v84 : checked 6 84 = true := by decide +kernel
theorem v170 : checked 7 170 = true := by decide +kernel
theorem v342 : checked 8 342 = true := by decide +kernel
theorem v686 : checked 9 686 = true := by decide +kernel
theorem v1374 : checked 10 1374 = true := by decide +kernel
theorem v2750 : checked 11 2750 = true := by decide +kernel
theorem v5502 : checked 12 5502 = true := by decide +kernel
theorem v11006 : checked 13 11006 = true := by decide +kernel
theorem v22014 : checked 14 22014 = true := by decide +kernel
theorem v44030 : checked 15 44030 = true := by decide +kernel
theorem v88062 : checked 16 88062 = true := by decide +kernel
theorem v176126 : checked 17 176126 = true := by decide +kernel
theorem v352254 : checked 18 352254 = true := by decide +kernel
theorem v704510 : checked 19 704510 = true := by decide +kernel
theorem v1409022 : checked 20 1409022 = true := by decide +kernel
theorem v2818046 : checked 21 2818046 = true := by decide +kernel
theorem v5636094 : checked 22 5636094 = true := by decide +kernel
theorem v11272190 : checked 23 11272190 = true := by decide +kernel
theorem v22544382 : checked 24 22544382 = true := by decide +kernel
theorem v45088766 : checked 25 45088766 = true := by decide +kernel
theorem v90177534 : checked 26 90177534 = true := by decide +kernel
theorem v180355070 : checked 27 180355070 = true := by decide +kernel
theorem v360710142 : checked 28 360710142 = true := by decide +kernel
theorem v721420286 : checked 29 721420286 = true := by decide +kernel
theorem v721420287 : checked 29 721420287 = true := by decide +kernel
theorem v360710143 : checked 28 360710143 = true := join 28 360710143 (by decide +kernel) v721420286 v721420287
theorem v180355071 : checked 27 180355071 = true := join 27 180355071 (by decide +kernel) v360710142 v360710143
theorem v90177535 : checked 26 90177535 = true := join 26 90177535 (by decide +kernel) v180355070 v180355071
theorem v45088767 : checked 25 45088767 = true := join 25 45088767 (by decide +kernel) v90177534 v90177535
theorem v22544383 : checked 24 22544383 = true := join 24 22544383 (by decide +kernel) v45088766 v45088767
theorem v11272191 : checked 23 11272191 = true := join 23 11272191 (by decide +kernel) v22544382 v22544383
theorem v5636095 : checked 22 5636095 = true := join 22 5636095 (by decide +kernel) v11272190 v11272191
theorem v2818047 : checked 21 2818047 = true := join 21 2818047 (by decide +kernel) v5636094 v5636095
theorem v1409023 : checked 20 1409023 = true := join 20 1409023 (by decide +kernel) v2818046 v2818047
theorem v704511 : checked 19 704511 = true := join 19 704511 (by decide +kernel) v1409022 v1409023
theorem v352255 : checked 18 352255 = true := join 18 352255 (by decide +kernel) v704510 v704511
theorem v176127 : checked 17 176127 = true := join 17 176127 (by decide +kernel) v352254 v352255
theorem v88063 : checked 16 88063 = true := join 16 88063 (by decide +kernel) v176126 v176127
theorem v44031 : checked 15 44031 = true := join 15 44031 (by decide +kernel) v88062 v88063
theorem v22015 : checked 14 22015 = true := join 14 22015 (by decide +kernel) v44030 v44031
theorem v11007 : checked 13 11007 = true := join 13 11007 (by decide +kernel) v22014 v22015
theorem v5503 : checked 12 5503 = true := join 12 5503 (by decide +kernel) v11006 v11007
theorem v2751 : checked 11 2751 = true := join 11 2751 (by decide +kernel) v5502 v5503
theorem v1375 : checked 10 1375 = true := join 10 1375 (by decide +kernel) v2750 v2751
theorem v687 : checked 9 687 = true := join 9 687 (by decide +kernel) v1374 v1375
theorem v343 : checked 8 343 = true := join 8 343 (by decide +kernel) v686 v687
theorem v171 : checked 7 171 = true := join 7 171 (by decide +kernel) v342 v343
theorem v85 : checked 6 85 = true := join 6 85 (by decide +kernel) v170 v171
theorem v42 : checked 5 42 = true := join 5 42 (by decide +kernel) v84 v85
theorem v172 : checked 7 172 = true := by decide +kernel
theorem v346 : checked 8 346 = true := by decide +kernel
theorem v694 : checked 9 694 = true := by decide +kernel
theorem v2780 : checked 11 2780 = true := by decide +kernel
theorem v5562 : checked 12 5562 = true := by decide +kernel
theorem v11126 : checked 13 11126 = true := by decide +kernel
theorem v22254 : checked 14 22254 = true := by decide +kernel
theorem v22255 : checked 14 22255 = true := by decide +kernel
theorem v11127 : checked 13 11127 = true := join 13 11127 (by decide +kernel) v22254 v22255
theorem v5563 : checked 12 5563 = true := join 12 5563 (by decide +kernel) v11126 v11127
theorem v2781 : checked 11 2781 = true := join 11 2781 (by decide +kernel) v5562 v5563
theorem v1390 : checked 10 1390 = true := join 10 1390 (by decide +kernel) v2780 v2781
theorem v2782 : checked 11 2782 = true := by decide +kernel
theorem v5566 : checked 12 5566 = true := by decide +kernel
theorem v11134 : checked 13 11134 = true := by decide +kernel
theorem v22270 : checked 14 22270 = true := by decide +kernel
theorem v44542 : checked 15 44542 = true := by decide +kernel
theorem v89086 : checked 16 89086 = true := by decide +kernel
theorem v178174 : checked 17 178174 = true := by decide +kernel
theorem v356350 : checked 18 356350 = true := by decide +kernel
theorem v712702 : checked 19 712702 = true := by decide +kernel
theorem v1425406 : checked 20 1425406 = true := by decide +kernel
theorem v2850814 : checked 21 2850814 = true := by decide +kernel
theorem v5701630 : checked 22 5701630 = true := by decide +kernel
theorem v11403262 : checked 23 11403262 = true := by decide +kernel
theorem v22806526 : checked 24 22806526 = true := by decide +kernel
theorem v45613054 : checked 25 45613054 = true := by decide +kernel
theorem v91226110 : checked 26 91226110 = true := by decide +kernel
theorem v182452222 : checked 27 182452222 = true := by decide +kernel
theorem v182452223 : checked 27 182452223 = true := by decide +kernel
theorem v91226111 : checked 26 91226111 = true := join 26 91226111 (by decide +kernel) v182452222 v182452223
theorem v45613055 : checked 25 45613055 = true := join 25 45613055 (by decide +kernel) v91226110 v91226111
theorem v22806527 : checked 24 22806527 = true := join 24 22806527 (by decide +kernel) v45613054 v45613055
theorem v11403263 : checked 23 11403263 = true := join 23 11403263 (by decide +kernel) v22806526 v22806527
theorem v5701631 : checked 22 5701631 = true := join 22 5701631 (by decide +kernel) v11403262 v11403263
theorem v2850815 : checked 21 2850815 = true := join 21 2850815 (by decide +kernel) v5701630 v5701631
theorem v1425407 : checked 20 1425407 = true := join 20 1425407 (by decide +kernel) v2850814 v2850815
theorem v712703 : checked 19 712703 = true := join 19 712703 (by decide +kernel) v1425406 v1425407
theorem v356351 : checked 18 356351 = true := join 18 356351 (by decide +kernel) v712702 v712703
theorem v178175 : checked 17 178175 = true := join 17 178175 (by decide +kernel) v356350 v356351
theorem v89087 : checked 16 89087 = true := join 16 89087 (by decide +kernel) v178174 v178175
theorem v44543 : checked 15 44543 = true := join 15 44543 (by decide +kernel) v89086 v89087
theorem v22271 : checked 14 22271 = true := join 14 22271 (by decide +kernel) v44542 v44543
theorem v11135 : checked 13 11135 = true := join 13 11135 (by decide +kernel) v22270 v22271
theorem v5567 : checked 12 5567 = true := join 12 5567 (by decide +kernel) v11134 v11135
theorem v2783 : checked 11 2783 = true := join 11 2783 (by decide +kernel) v5566 v5567
theorem v1391 : checked 10 1391 = true := join 10 1391 (by decide +kernel) v2782 v2783
theorem v695 : checked 9 695 = true := join 9 695 (by decide +kernel) v1390 v1391
theorem v347 : checked 8 347 = true := join 8 347 (by decide +kernel) v694 v695
theorem v173 : checked 7 173 = true := join 7 173 (by decide +kernel) v346 v347
theorem v86 : checked 6 86 = true := join 6 86 (by decide +kernel) v172 v173
theorem v348 : checked 8 348 = true := by decide +kernel
theorem v698 : checked 9 698 = true := by decide +kernel
theorem v1398 : checked 10 1398 = true := by decide +kernel
theorem v2798 : checked 11 2798 = true := by decide +kernel
theorem v5598 : checked 12 5598 = true := by decide +kernel
theorem v11198 : checked 13 11198 = true := by decide +kernel
theorem v22398 : checked 14 22398 = true := by decide +kernel
theorem v44798 : checked 15 44798 = true := by decide +kernel
theorem v89598 : checked 16 89598 = true := by decide +kernel
theorem v179198 : checked 17 179198 = true := by decide +kernel
theorem v358398 : checked 18 358398 = true := by decide +kernel
theorem v716798 : checked 19 716798 = true := by decide +kernel
theorem v1433598 : checked 20 1433598 = true := by decide +kernel
theorem v2867198 : checked 21 2867198 = true := by decide +kernel
theorem v5734398 : checked 22 5734398 = true := by decide +kernel
theorem v11468798 : checked 23 11468798 = true := by decide +kernel
theorem v22937598 : checked 24 22937598 = true := by decide +kernel
theorem v45875198 : checked 25 45875198 = true := by decide +kernel
theorem v91750398 : checked 26 91750398 = true := by decide +kernel
theorem v183500798 : checked 27 183500798 = true := by decide +kernel
theorem v367001598 : checked 28 367001598 = true := by decide +kernel
theorem v734003198 : checked 29 734003198 = true := by decide +kernel
theorem v1468006398 : checked 30 1468006398 = true := by decide +kernel
theorem v2936012798 : checked 31 2936012798 = true := by decide +kernel
theorem v5872025598 : checked 32 5872025598 = true := by decide +kernel
theorem v5872025599 : checked 32 5872025599 = true := by decide +kernel
theorem v2936012799 : checked 31 2936012799 = true := join 31 2936012799 (by decide +kernel) v5872025598 v5872025599
theorem v1468006399 : checked 30 1468006399 = true := join 30 1468006399 (by decide +kernel) v2936012798 v2936012799
theorem v734003199 : checked 29 734003199 = true := join 29 734003199 (by decide +kernel) v1468006398 v1468006399
theorem v367001599 : checked 28 367001599 = true := join 28 367001599 (by decide +kernel) v734003198 v734003199
theorem v183500799 : checked 27 183500799 = true := join 27 183500799 (by decide +kernel) v367001598 v367001599
theorem v91750399 : checked 26 91750399 = true := join 26 91750399 (by decide +kernel) v183500798 v183500799
theorem v45875199 : checked 25 45875199 = true := join 25 45875199 (by decide +kernel) v91750398 v91750399
theorem v22937599 : checked 24 22937599 = true := join 24 22937599 (by decide +kernel) v45875198 v45875199
theorem v11468799 : checked 23 11468799 = true := join 23 11468799 (by decide +kernel) v22937598 v22937599
theorem v5734399 : checked 22 5734399 = true := join 22 5734399 (by decide +kernel) v11468798 v11468799
theorem v2867199 : checked 21 2867199 = true := join 21 2867199 (by decide +kernel) v5734398 v5734399
theorem v1433599 : checked 20 1433599 = true := join 20 1433599 (by decide +kernel) v2867198 v2867199
theorem v716799 : checked 19 716799 = true := join 19 716799 (by decide +kernel) v1433598 v1433599
theorem v358399 : checked 18 358399 = true := join 18 358399 (by decide +kernel) v716798 v716799
theorem v179199 : checked 17 179199 = true := join 17 179199 (by decide +kernel) v358398 v358399
theorem v89599 : checked 16 89599 = true := join 16 89599 (by decide +kernel) v179198 v179199
theorem v44799 : checked 15 44799 = true := join 15 44799 (by decide +kernel) v89598 v89599
theorem v22399 : checked 14 22399 = true := join 14 22399 (by decide +kernel) v44798 v44799
theorem v11199 : checked 13 11199 = true := join 13 11199 (by decide +kernel) v22398 v22399
theorem v5599 : checked 12 5599 = true := join 12 5599 (by decide +kernel) v11198 v11199
theorem v2799 : checked 11 2799 = true := join 11 2799 (by decide +kernel) v5598 v5599
theorem v1399 : checked 10 1399 = true := join 10 1399 (by decide +kernel) v2798 v2799
theorem v699 : checked 9 699 = true := join 9 699 (by decide +kernel) v1398 v1399
theorem v349 : checked 8 349 = true := join 8 349 (by decide +kernel) v698 v699
theorem v174 : checked 7 174 = true := join 7 174 (by decide +kernel) v348 v349
theorem v700 : checked 9 700 = true := by decide +kernel
theorem v1402 : checked 10 1402 = true := by decide +kernel
theorem v2806 : checked 11 2806 = true := by decide +kernel
theorem v5614 : checked 12 5614 = true := by decide +kernel
theorem v11230 : checked 13 11230 = true := by decide +kernel
theorem v22462 : checked 14 22462 = true := by decide +kernel
theorem v44926 : checked 15 44926 = true := by decide +kernel
theorem v89854 : checked 16 89854 = true := by decide +kernel
theorem v179710 : checked 17 179710 = true := by decide +kernel
theorem v359422 : checked 18 359422 = true := by decide +kernel
theorem v718846 : checked 19 718846 = true := by decide +kernel
theorem v1437694 : checked 20 1437694 = true := by decide +kernel
theorem v2875390 : checked 21 2875390 = true := by decide +kernel
theorem v5750782 : checked 22 5750782 = true := by decide +kernel
theorem v11501566 : checked 23 11501566 = true := by decide +kernel
theorem v23003134 : checked 24 23003134 = true := by decide +kernel
theorem v46006270 : checked 25 46006270 = true := by decide +kernel
theorem v92012542 : checked 26 92012542 = true := by decide +kernel
theorem v184025086 : checked 27 184025086 = true := by decide +kernel
theorem v184025087 : checked 27 184025087 = true := by decide +kernel
theorem v92012543 : checked 26 92012543 = true := join 26 92012543 (by decide +kernel) v184025086 v184025087
theorem v46006271 : checked 25 46006271 = true := join 25 46006271 (by decide +kernel) v92012542 v92012543
theorem v23003135 : checked 24 23003135 = true := join 24 23003135 (by decide +kernel) v46006270 v46006271
theorem v11501567 : checked 23 11501567 = true := join 23 11501567 (by decide +kernel) v23003134 v23003135
theorem v5750783 : checked 22 5750783 = true := join 22 5750783 (by decide +kernel) v11501566 v11501567
theorem v2875391 : checked 21 2875391 = true := join 21 2875391 (by decide +kernel) v5750782 v5750783
theorem v1437695 : checked 20 1437695 = true := join 20 1437695 (by decide +kernel) v2875390 v2875391
theorem v718847 : checked 19 718847 = true := join 19 718847 (by decide +kernel) v1437694 v1437695
theorem v359423 : checked 18 359423 = true := join 18 359423 (by decide +kernel) v718846 v718847
theorem v179711 : checked 17 179711 = true := join 17 179711 (by decide +kernel) v359422 v359423
theorem v89855 : checked 16 89855 = true := join 16 89855 (by decide +kernel) v179710 v179711
theorem v44927 : checked 15 44927 = true := join 15 44927 (by decide +kernel) v89854 v89855
theorem v22463 : checked 14 22463 = true := join 14 22463 (by decide +kernel) v44926 v44927
theorem v11231 : checked 13 11231 = true := join 13 11231 (by decide +kernel) v22462 v22463
theorem v5615 : checked 12 5615 = true := join 12 5615 (by decide +kernel) v11230 v11231
theorem v2807 : checked 11 2807 = true := join 11 2807 (by decide +kernel) v5614 v5615
theorem v1403 : checked 10 1403 = true := join 10 1403 (by decide +kernel) v2806 v2807
theorem v701 : checked 9 701 = true := join 9 701 (by decide +kernel) v1402 v1403
theorem v350 : checked 8 350 = true := join 8 350 (by decide +kernel) v700 v701
theorem v1404 : checked 10 1404 = true := by decide +kernel
theorem v2810 : checked 11 2810 = true := by decide +kernel
theorem v5622 : checked 12 5622 = true := by decide +kernel
theorem v11246 : checked 13 11246 = true := by decide +kernel
theorem v22494 : checked 14 22494 = true := by decide +kernel
theorem v44990 : checked 15 44990 = true := by decide +kernel
theorem v89982 : checked 16 89982 = true := by decide +kernel
theorem v179966 : checked 17 179966 = true := by decide +kernel
theorem v359934 : checked 18 359934 = true := by decide +kernel
theorem v719870 : checked 19 719870 = true := by decide +kernel
theorem v1439742 : checked 20 1439742 = true := by decide +kernel
theorem v2879486 : checked 21 2879486 = true := by decide +kernel
theorem v5758974 : checked 22 5758974 = true := by decide +kernel
theorem v11517950 : checked 23 11517950 = true := by decide +kernel
theorem v23035902 : checked 24 23035902 = true := by decide +kernel
theorem v46071806 : checked 25 46071806 = true := by decide +kernel
theorem v92143614 : checked 26 92143614 = true := by decide +kernel
theorem v184287230 : checked 27 184287230 = true := by decide +kernel
theorem v368574462 : checked 28 368574462 = true := by decide +kernel
theorem v737148926 : checked 29 737148926 = true := by decide +kernel
theorem v1474297854 : checked 30 1474297854 = true := by decide +kernel
theorem v1474297855 : checked 30 1474297855 = true := by decide +kernel
theorem v737148927 : checked 29 737148927 = true := join 29 737148927 (by decide +kernel) v1474297854 v1474297855
theorem v368574463 : checked 28 368574463 = true := join 28 368574463 (by decide +kernel) v737148926 v737148927
theorem v184287231 : checked 27 184287231 = true := join 27 184287231 (by decide +kernel) v368574462 v368574463
theorem v92143615 : checked 26 92143615 = true := join 26 92143615 (by decide +kernel) v184287230 v184287231
theorem v46071807 : checked 25 46071807 = true := join 25 46071807 (by decide +kernel) v92143614 v92143615
theorem v23035903 : checked 24 23035903 = true := join 24 23035903 (by decide +kernel) v46071806 v46071807
theorem v11517951 : checked 23 11517951 = true := join 23 11517951 (by decide +kernel) v23035902 v23035903
theorem v5758975 : checked 22 5758975 = true := join 22 5758975 (by decide +kernel) v11517950 v11517951
theorem v2879487 : checked 21 2879487 = true := join 21 2879487 (by decide +kernel) v5758974 v5758975
theorem v1439743 : checked 20 1439743 = true := join 20 1439743 (by decide +kernel) v2879486 v2879487
theorem v719871 : checked 19 719871 = true := join 19 719871 (by decide +kernel) v1439742 v1439743
theorem v359935 : checked 18 359935 = true := join 18 359935 (by decide +kernel) v719870 v719871
theorem v179967 : checked 17 179967 = true := join 17 179967 (by decide +kernel) v359934 v359935
theorem v89983 : checked 16 89983 = true := join 16 89983 (by decide +kernel) v179966 v179967
theorem v44991 : checked 15 44991 = true := join 15 44991 (by decide +kernel) v89982 v89983
theorem v22495 : checked 14 22495 = true := join 14 22495 (by decide +kernel) v44990 v44991
theorem v11247 : checked 13 11247 = true := join 13 11247 (by decide +kernel) v22494 v22495
theorem v5623 : checked 12 5623 = true := join 12 5623 (by decide +kernel) v11246 v11247
theorem v2811 : checked 11 2811 = true := join 11 2811 (by decide +kernel) v5622 v5623
theorem v1405 : checked 10 1405 = true := join 10 1405 (by decide +kernel) v2810 v2811
theorem v702 : checked 9 702 = true := join 9 702 (by decide +kernel) v1404 v1405
theorem v2812 : checked 11 2812 = true := by decide +kernel
theorem v5626 : checked 12 5626 = true := by decide +kernel
theorem v11254 : checked 13 11254 = true := by decide +kernel
theorem v22510 : checked 14 22510 = true := by decide +kernel
theorem v45022 : checked 15 45022 = true := by decide +kernel
theorem v90046 : checked 16 90046 = true := by decide +kernel
theorem v180094 : checked 17 180094 = true := by decide +kernel
theorem v360190 : checked 18 360190 = true := by decide +kernel
theorem v720382 : checked 19 720382 = true := by decide +kernel
theorem v1440766 : checked 20 1440766 = true := by decide +kernel
theorem v2881534 : checked 21 2881534 = true := by decide +kernel
theorem v5763070 : checked 22 5763070 = true := by decide +kernel
theorem v11526142 : checked 23 11526142 = true := by decide +kernel
theorem v23052286 : checked 24 23052286 = true := by decide +kernel
theorem v46104574 : checked 25 46104574 = true := by decide +kernel
theorem v92209150 : checked 26 92209150 = true := by decide +kernel
theorem v184418302 : checked 27 184418302 = true := by decide +kernel
theorem v368836606 : checked 28 368836606 = true := by decide +kernel
theorem v737673214 : checked 29 737673214 = true := by decide +kernel
theorem v1475346430 : checked 30 1475346430 = true := by decide +kernel
theorem v2950692862 : checked 31 2950692862 = true := by decide +kernel
theorem v5901385726 : checked 32 5901385726 = true := by decide +kernel
theorem v5901385727 : checked 32 5901385727 = true := by decide +kernel
theorem v2950692863 : checked 31 2950692863 = true := join 31 2950692863 (by decide +kernel) v5901385726 v5901385727
theorem v1475346431 : checked 30 1475346431 = true := join 30 1475346431 (by decide +kernel) v2950692862 v2950692863
theorem v737673215 : checked 29 737673215 = true := join 29 737673215 (by decide +kernel) v1475346430 v1475346431
theorem v368836607 : checked 28 368836607 = true := join 28 368836607 (by decide +kernel) v737673214 v737673215
theorem v184418303 : checked 27 184418303 = true := join 27 184418303 (by decide +kernel) v368836606 v368836607
theorem v92209151 : checked 26 92209151 = true := join 26 92209151 (by decide +kernel) v184418302 v184418303
theorem v46104575 : checked 25 46104575 = true := join 25 46104575 (by decide +kernel) v92209150 v92209151
theorem v23052287 : checked 24 23052287 = true := join 24 23052287 (by decide +kernel) v46104574 v46104575
theorem v11526143 : checked 23 11526143 = true := join 23 11526143 (by decide +kernel) v23052286 v23052287
theorem v5763071 : checked 22 5763071 = true := join 22 5763071 (by decide +kernel) v11526142 v11526143
theorem v2881535 : checked 21 2881535 = true := join 21 2881535 (by decide +kernel) v5763070 v5763071
theorem v1440767 : checked 20 1440767 = true := join 20 1440767 (by decide +kernel) v2881534 v2881535
theorem v720383 : checked 19 720383 = true := join 19 720383 (by decide +kernel) v1440766 v1440767
theorem v360191 : checked 18 360191 = true := join 18 360191 (by decide +kernel) v720382 v720383
theorem v180095 : checked 17 180095 = true := join 17 180095 (by decide +kernel) v360190 v360191
theorem v90047 : checked 16 90047 = true := join 16 90047 (by decide +kernel) v180094 v180095
theorem v45023 : checked 15 45023 = true := join 15 45023 (by decide +kernel) v90046 v90047
theorem v22511 : checked 14 22511 = true := join 14 22511 (by decide +kernel) v45022 v45023
theorem v11255 : checked 13 11255 = true := join 13 11255 (by decide +kernel) v22510 v22511
theorem v5627 : checked 12 5627 = true := join 12 5627 (by decide +kernel) v11254 v11255
theorem v2813 : checked 11 2813 = true := join 11 2813 (by decide +kernel) v5626 v5627
theorem v1406 : checked 10 1406 = true := join 10 1406 (by decide +kernel) v2812 v2813
theorem v5628 : checked 12 5628 = true := by decide +kernel
theorem v11258 : checked 13 11258 = true := by decide +kernel
theorem v22518 : checked 14 22518 = true := by decide +kernel
theorem v45038 : checked 15 45038 = true := by decide +kernel
theorem v90078 : checked 16 90078 = true := by decide +kernel
theorem v180158 : checked 17 180158 = true := by decide +kernel
theorem v360318 : checked 18 360318 = true := by decide +kernel
theorem v720638 : checked 19 720638 = true := by decide +kernel
theorem v1441278 : checked 20 1441278 = true := by decide +kernel
theorem v2882558 : checked 21 2882558 = true := by decide +kernel
theorem v5765118 : checked 22 5765118 = true := by decide +kernel
theorem v11530238 : checked 23 11530238 = true := by decide +kernel
theorem v23060478 : checked 24 23060478 = true := by decide +kernel
theorem v46120958 : checked 25 46120958 = true := by decide +kernel
theorem v92241918 : checked 26 92241918 = true := by decide +kernel
theorem v184483838 : checked 27 184483838 = true := by decide +kernel
theorem v368967678 : checked 28 368967678 = true := by decide +kernel
theorem v737935358 : checked 29 737935358 = true := by decide +kernel
theorem v1475870718 : checked 30 1475870718 = true := by decide +kernel
theorem v2951741438 : checked 31 2951741438 = true := by decide +kernel
theorem v2951741439 : checked 31 2951741439 = true := by decide +kernel
theorem v1475870719 : checked 30 1475870719 = true := join 30 1475870719 (by decide +kernel) v2951741438 v2951741439
theorem v737935359 : checked 29 737935359 = true := join 29 737935359 (by decide +kernel) v1475870718 v1475870719
theorem v368967679 : checked 28 368967679 = true := join 28 368967679 (by decide +kernel) v737935358 v737935359
theorem v184483839 : checked 27 184483839 = true := join 27 184483839 (by decide +kernel) v368967678 v368967679
theorem v92241919 : checked 26 92241919 = true := join 26 92241919 (by decide +kernel) v184483838 v184483839
theorem v46120959 : checked 25 46120959 = true := join 25 46120959 (by decide +kernel) v92241918 v92241919
theorem v23060479 : checked 24 23060479 = true := join 24 23060479 (by decide +kernel) v46120958 v46120959
theorem v11530239 : checked 23 11530239 = true := join 23 11530239 (by decide +kernel) v23060478 v23060479
theorem v5765119 : checked 22 5765119 = true := join 22 5765119 (by decide +kernel) v11530238 v11530239
theorem v2882559 : checked 21 2882559 = true := join 21 2882559 (by decide +kernel) v5765118 v5765119
theorem v1441279 : checked 20 1441279 = true := join 20 1441279 (by decide +kernel) v2882558 v2882559
theorem v720639 : checked 19 720639 = true := join 19 720639 (by decide +kernel) v1441278 v1441279
theorem v360319 : checked 18 360319 = true := join 18 360319 (by decide +kernel) v720638 v720639
theorem v180159 : checked 17 180159 = true := join 17 180159 (by decide +kernel) v360318 v360319
theorem v90079 : checked 16 90079 = true := join 16 90079 (by decide +kernel) v180158 v180159
theorem v45039 : checked 15 45039 = true := join 15 45039 (by decide +kernel) v90078 v90079
theorem v22519 : checked 14 22519 = true := join 14 22519 (by decide +kernel) v45038 v45039
theorem v11259 : checked 13 11259 = true := join 13 11259 (by decide +kernel) v22518 v22519
theorem v5629 : checked 12 5629 = true := join 12 5629 (by decide +kernel) v11258 v11259
theorem v2814 : checked 11 2814 = true := join 11 2814 (by decide +kernel) v5628 v5629
theorem v11260 : checked 13 11260 = true := by decide +kernel
theorem v22522 : checked 14 22522 = true := by decide +kernel
theorem v45046 : checked 15 45046 = true := by decide +kernel
theorem v90094 : checked 16 90094 = true := by decide +kernel
theorem v180190 : checked 17 180190 = true := by decide +kernel
theorem v360382 : checked 18 360382 = true := by decide +kernel
theorem v720766 : checked 19 720766 = true := by decide +kernel
theorem v1441534 : checked 20 1441534 = true := by decide +kernel
theorem v2883070 : checked 21 2883070 = true := by decide +kernel
theorem v5766142 : checked 22 5766142 = true := by decide +kernel
theorem v11532286 : checked 23 11532286 = true := by decide +kernel
theorem v23064574 : checked 24 23064574 = true := by decide +kernel
theorem v46129150 : checked 25 46129150 = true := by decide +kernel
theorem v92258302 : checked 26 92258302 = true := by decide +kernel
theorem v184516606 : checked 27 184516606 = true := by decide +kernel
theorem v184516607 : checked 27 184516607 = true := by decide +kernel
theorem v92258303 : checked 26 92258303 = true := join 26 92258303 (by decide +kernel) v184516606 v184516607
theorem v46129151 : checked 25 46129151 = true := join 25 46129151 (by decide +kernel) v92258302 v92258303
theorem v23064575 : checked 24 23064575 = true := join 24 23064575 (by decide +kernel) v46129150 v46129151
theorem v11532287 : checked 23 11532287 = true := join 23 11532287 (by decide +kernel) v23064574 v23064575
theorem v5766143 : checked 22 5766143 = true := join 22 5766143 (by decide +kernel) v11532286 v11532287
theorem v2883071 : checked 21 2883071 = true := join 21 2883071 (by decide +kernel) v5766142 v5766143
theorem v1441535 : checked 20 1441535 = true := join 20 1441535 (by decide +kernel) v2883070 v2883071
theorem v720767 : checked 19 720767 = true := join 19 720767 (by decide +kernel) v1441534 v1441535
theorem v360383 : checked 18 360383 = true := join 18 360383 (by decide +kernel) v720766 v720767
theorem v180191 : checked 17 180191 = true := join 17 180191 (by decide +kernel) v360382 v360383
theorem v90095 : checked 16 90095 = true := join 16 90095 (by decide +kernel) v180190 v180191
theorem v45047 : checked 15 45047 = true := join 15 45047 (by decide +kernel) v90094 v90095
theorem v22523 : checked 14 22523 = true := join 14 22523 (by decide +kernel) v45046 v45047
theorem v11261 : checked 13 11261 = true := join 13 11261 (by decide +kernel) v22522 v22523
theorem v5630 : checked 12 5630 = true := join 12 5630 (by decide +kernel) v11260 v11261

end Erdos789
