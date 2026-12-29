import ErdosNotes.P789.Middle.Core

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789.Middle

theorem v3068 : checked 11 3068 = true := by decide +kernel
theorem v6138 : checked 12 6138 = true := by decide +kernel
theorem v12278 : checked 13 12278 = true := by decide +kernel
theorem v24558 : checked 14 24558 = true := by decide +kernel
theorem v49118 : checked 15 49118 = true := by decide +kernel
theorem v98238 : checked 16 98238 = true := by decide +kernel
theorem v196478 : checked 17 196478 = true := by decide +kernel
theorem v392958 : checked 18 392958 = true := by decide +kernel
theorem v785918 : checked 19 785918 = true := by decide +kernel
theorem v1571838 : checked 20 1571838 = true := by decide +kernel
theorem v3143678 : checked 21 3143678 = true := by decide +kernel
theorem v6287358 : checked 22 6287358 = true := by decide +kernel
theorem v12574718 : checked 23 12574718 = true := by decide +kernel
theorem v25149438 : checked 24 25149438 = true := by decide +kernel
theorem v50298878 : checked 25 50298878 = true := by decide +kernel
theorem v50298879 : checked 25 50298879 = true := by decide +kernel
theorem v25149439 : checked 24 25149439 = true := join 24 25149439 (by decide +kernel) v50298878 v50298879
theorem v12574719 : checked 23 12574719 = true := join 23 12574719 (by decide +kernel) v25149438 v25149439
theorem v6287359 : checked 22 6287359 = true := join 22 6287359 (by decide +kernel) v12574718 v12574719
theorem v3143679 : checked 21 3143679 = true := join 21 3143679 (by decide +kernel) v6287358 v6287359
theorem v1571839 : checked 20 1571839 = true := join 20 1571839 (by decide +kernel) v3143678 v3143679
theorem v785919 : checked 19 785919 = true := join 19 785919 (by decide +kernel) v1571838 v1571839
theorem v392959 : checked 18 392959 = true := join 18 392959 (by decide +kernel) v785918 v785919
theorem v196479 : checked 17 196479 = true := join 17 196479 (by decide +kernel) v392958 v392959
theorem v98239 : checked 16 98239 = true := join 16 98239 (by decide +kernel) v196478 v196479
theorem v49119 : checked 15 49119 = true := join 15 49119 (by decide +kernel) v98238 v98239
theorem v24559 : checked 14 24559 = true := join 14 24559 (by decide +kernel) v49118 v49119
theorem v12279 : checked 13 12279 = true := join 13 12279 (by decide +kernel) v24558 v24559
theorem v6139 : checked 12 6139 = true := join 12 6139 (by decide +kernel) v12278 v12279
theorem v3069 : checked 11 3069 = true := join 11 3069 (by decide +kernel) v6138 v6139
theorem v1534 : checked 10 1534 = true := join 10 1534 (by decide +kernel) v3068 v3069
theorem v6140 : checked 12 6140 = true := by decide +kernel
theorem v12282 : checked 13 12282 = true := by decide +kernel
theorem v24566 : checked 14 24566 = true := by decide +kernel
theorem v49134 : checked 15 49134 = true := by decide +kernel
theorem v98270 : checked 16 98270 = true := by decide +kernel
theorem v196542 : checked 17 196542 = true := by decide +kernel
theorem v393086 : checked 18 393086 = true := by decide +kernel
theorem v786174 : checked 19 786174 = true := by decide +kernel
theorem v1572350 : checked 20 1572350 = true := by decide +kernel
theorem v3144702 : checked 21 3144702 = true := by decide +kernel
theorem v6289406 : checked 22 6289406 = true := by decide +kernel
theorem v12578814 : checked 23 12578814 = true := by decide +kernel
theorem v25157630 : checked 24 25157630 = true := by decide +kernel
theorem v50315262 : checked 25 50315262 = true := by decide +kernel
theorem v100630526 : checked 26 100630526 = true := by decide +kernel
theorem v100630527 : checked 26 100630527 = true := by decide +kernel
theorem v50315263 : checked 25 50315263 = true := join 25 50315263 (by decide +kernel) v100630526 v100630527
theorem v25157631 : checked 24 25157631 = true := join 24 25157631 (by decide +kernel) v50315262 v50315263
theorem v12578815 : checked 23 12578815 = true := join 23 12578815 (by decide +kernel) v25157630 v25157631
theorem v6289407 : checked 22 6289407 = true := join 22 6289407 (by decide +kernel) v12578814 v12578815
theorem v3144703 : checked 21 3144703 = true := join 21 3144703 (by decide +kernel) v6289406 v6289407
theorem v1572351 : checked 20 1572351 = true := join 20 1572351 (by decide +kernel) v3144702 v3144703
theorem v786175 : checked 19 786175 = true := join 19 786175 (by decide +kernel) v1572350 v1572351
theorem v393087 : checked 18 393087 = true := join 18 393087 (by decide +kernel) v786174 v786175
theorem v196543 : checked 17 196543 = true := join 17 196543 (by decide +kernel) v393086 v393087
theorem v98271 : checked 16 98271 = true := join 16 98271 (by decide +kernel) v196542 v196543
theorem v49135 : checked 15 49135 = true := join 15 49135 (by decide +kernel) v98270 v98271
theorem v24567 : checked 14 24567 = true := join 14 24567 (by decide +kernel) v49134 v49135
theorem v12283 : checked 13 12283 = true := join 13 12283 (by decide +kernel) v24566 v24567
theorem v6141 : checked 12 6141 = true := join 12 6141 (by decide +kernel) v12282 v12283
theorem v3070 : checked 11 3070 = true := join 11 3070 (by decide +kernel) v6140 v6141
theorem v12284 : checked 13 12284 = true := by decide +kernel
theorem v24570 : checked 14 24570 = true := by decide +kernel
theorem v49142 : checked 15 49142 = true := by decide +kernel
theorem v98286 : checked 16 98286 = true := by decide +kernel
theorem v196574 : checked 17 196574 = true := by decide +kernel
theorem v393150 : checked 18 393150 = true := by decide +kernel
theorem v786302 : checked 19 786302 = true := by decide +kernel
theorem v1572606 : checked 20 1572606 = true := by decide +kernel
theorem v3145214 : checked 21 3145214 = true := by decide +kernel
theorem v6290430 : checked 22 6290430 = true := by decide +kernel
theorem v12580862 : checked 23 12580862 = true := by decide +kernel
theorem v25161726 : checked 24 25161726 = true := by decide +kernel
theorem v50323454 : checked 25 50323454 = true := by decide +kernel
theorem v100646910 : checked 26 100646910 = true := by decide +kernel
theorem v100646911 : checked 26 100646911 = true := by decide +kernel
theorem v50323455 : checked 25 50323455 = true := join 25 50323455 (by decide +kernel) v100646910 v100646911
theorem v25161727 : checked 24 25161727 = true := join 24 25161727 (by decide +kernel) v50323454 v50323455
theorem v12580863 : checked 23 12580863 = true := join 23 12580863 (by decide +kernel) v25161726 v25161727
theorem v6290431 : checked 22 6290431 = true := join 22 6290431 (by decide +kernel) v12580862 v12580863
theorem v3145215 : checked 21 3145215 = true := join 21 3145215 (by decide +kernel) v6290430 v6290431
theorem v1572607 : checked 20 1572607 = true := join 20 1572607 (by decide +kernel) v3145214 v3145215
theorem v786303 : checked 19 786303 = true := join 19 786303 (by decide +kernel) v1572606 v1572607
theorem v393151 : checked 18 393151 = true := join 18 393151 (by decide +kernel) v786302 v786303
theorem v196575 : checked 17 196575 = true := join 17 196575 (by decide +kernel) v393150 v393151
theorem v98287 : checked 16 98287 = true := join 16 98287 (by decide +kernel) v196574 v196575
theorem v49143 : checked 15 49143 = true := join 15 49143 (by decide +kernel) v98286 v98287
theorem v24571 : checked 14 24571 = true := join 14 24571 (by decide +kernel) v49142 v49143
theorem v12285 : checked 13 12285 = true := join 13 12285 (by decide +kernel) v24570 v24571
theorem v6142 : checked 12 6142 = true := join 12 6142 (by decide +kernel) v12284 v12285
theorem v24572 : checked 14 24572 = true := by decide +kernel
theorem v49146 : checked 15 49146 = true := by decide +kernel
theorem v98294 : checked 16 98294 = true := by decide +kernel
theorem v196590 : checked 17 196590 = true := by decide +kernel
theorem v393182 : checked 18 393182 = true := by decide +kernel
theorem v786366 : checked 19 786366 = true := by decide +kernel
theorem v1572734 : checked 20 1572734 = true := by decide +kernel
theorem v3145470 : checked 21 3145470 = true := by decide +kernel
theorem v6290942 : checked 22 6290942 = true := by decide +kernel
theorem v12581886 : checked 23 12581886 = true := by decide +kernel
theorem v25163774 : checked 24 25163774 = true := by decide +kernel
theorem v50327550 : checked 25 50327550 = true := by decide +kernel
theorem v50327551 : checked 25 50327551 = true := by decide +kernel
theorem v25163775 : checked 24 25163775 = true := join 24 25163775 (by decide +kernel) v50327550 v50327551
theorem v12581887 : checked 23 12581887 = true := join 23 12581887 (by decide +kernel) v25163774 v25163775
theorem v6290943 : checked 22 6290943 = true := join 22 6290943 (by decide +kernel) v12581886 v12581887
theorem v3145471 : checked 21 3145471 = true := join 21 3145471 (by decide +kernel) v6290942 v6290943
theorem v1572735 : checked 20 1572735 = true := join 20 1572735 (by decide +kernel) v3145470 v3145471
theorem v786367 : checked 19 786367 = true := join 19 786367 (by decide +kernel) v1572734 v1572735
theorem v393183 : checked 18 393183 = true := join 18 393183 (by decide +kernel) v786366 v786367
theorem v196591 : checked 17 196591 = true := join 17 196591 (by decide +kernel) v393182 v393183
theorem v98295 : checked 16 98295 = true := join 16 98295 (by decide +kernel) v196590 v196591
theorem v49147 : checked 15 49147 = true := join 15 49147 (by decide +kernel) v98294 v98295
theorem v24573 : checked 14 24573 = true := join 14 24573 (by decide +kernel) v49146 v49147
theorem v12286 : checked 13 12286 = true := join 13 12286 (by decide +kernel) v24572 v24573
theorem v49148 : checked 15 49148 = true := by decide +kernel
theorem v98298 : checked 16 98298 = true := by decide +kernel
theorem v196598 : checked 17 196598 = true := by decide +kernel
theorem v393198 : checked 18 393198 = true := by decide +kernel
theorem v786398 : checked 19 786398 = true := by decide +kernel
theorem v1572798 : checked 20 1572798 = true := by decide +kernel
theorem v3145598 : checked 21 3145598 = true := by decide +kernel
theorem v6291198 : checked 22 6291198 = true := by decide +kernel
theorem v12582398 : checked 23 12582398 = true := by decide +kernel
theorem v12582399 : checked 23 12582399 = true := by decide +kernel
theorem v6291199 : checked 22 6291199 = true := join 22 6291199 (by decide +kernel) v12582398 v12582399
theorem v3145599 : checked 21 3145599 = true := join 21 3145599 (by decide +kernel) v6291198 v6291199
theorem v1572799 : checked 20 1572799 = true := join 20 1572799 (by decide +kernel) v3145598 v3145599
theorem v786399 : checked 19 786399 = true := join 19 786399 (by decide +kernel) v1572798 v1572799
theorem v393199 : checked 18 393199 = true := join 18 393199 (by decide +kernel) v786398 v786399
theorem v196599 : checked 17 196599 = true := join 17 196599 (by decide +kernel) v393198 v393199
theorem v98299 : checked 16 98299 = true := join 16 98299 (by decide +kernel) v196598 v196599
theorem v49149 : checked 15 49149 = true := join 15 49149 (by decide +kernel) v98298 v98299
theorem v24574 : checked 14 24574 = true := join 14 24574 (by decide +kernel) v49148 v49149
theorem v98300 : checked 16 98300 = true := by decide +kernel
theorem v196602 : checked 17 196602 = true := by decide +kernel
theorem v393206 : checked 18 393206 = true := by decide +kernel
theorem v786414 : checked 19 786414 = true := by decide +kernel
theorem v1572830 : checked 20 1572830 = true := by decide +kernel
theorem v3145662 : checked 21 3145662 = true := by decide +kernel
theorem v6291326 : checked 22 6291326 = true := by decide +kernel
theorem v12582654 : checked 23 12582654 = true := by decide +kernel
theorem v25165310 : checked 24 25165310 = true := by decide +kernel
theorem v50330622 : checked 25 50330622 = true := by decide +kernel
theorem v50330623 : checked 25 50330623 = true := by decide +kernel
theorem v25165311 : checked 24 25165311 = true := join 24 25165311 (by decide +kernel) v50330622 v50330623
theorem v12582655 : checked 23 12582655 = true := join 23 12582655 (by decide +kernel) v25165310 v25165311
theorem v6291327 : checked 22 6291327 = true := join 22 6291327 (by decide +kernel) v12582654 v12582655
theorem v3145663 : checked 21 3145663 = true := join 21 3145663 (by decide +kernel) v6291326 v6291327
theorem v1572831 : checked 20 1572831 = true := join 20 1572831 (by decide +kernel) v3145662 v3145663
theorem v786415 : checked 19 786415 = true := join 19 786415 (by decide +kernel) v1572830 v1572831
theorem v393207 : checked 18 393207 = true := join 18 393207 (by decide +kernel) v786414 v786415
theorem v196603 : checked 17 196603 = true := join 17 196603 (by decide +kernel) v393206 v393207
theorem v98301 : checked 16 98301 = true := join 16 98301 (by decide +kernel) v196602 v196603
theorem v49150 : checked 15 49150 = true := join 15 49150 (by decide +kernel) v98300 v98301
theorem v196604 : checked 17 196604 = true := by decide +kernel
theorem v393210 : checked 18 393210 = true := by decide +kernel
theorem v786422 : checked 19 786422 = true := by decide +kernel
theorem v1572846 : checked 20 1572846 = true := by decide +kernel
theorem v3145694 : checked 21 3145694 = true := by decide +kernel
theorem v6291390 : checked 22 6291390 = true := by decide +kernel
theorem v6291391 : checked 22 6291391 = true := by decide +kernel
theorem v3145695 : checked 21 3145695 = true := join 21 3145695 (by decide +kernel) v6291390 v6291391
theorem v1572847 : checked 20 1572847 = true := join 20 1572847 (by decide +kernel) v3145694 v3145695
theorem v786423 : checked 19 786423 = true := join 19 786423 (by decide +kernel) v1572846 v1572847
theorem v393211 : checked 18 393211 = true := join 18 393211 (by decide +kernel) v786422 v786423
theorem v196605 : checked 17 196605 = true := join 17 196605 (by decide +kernel) v393210 v393211
theorem v98302 : checked 16 98302 = true := join 16 98302 (by decide +kernel) v196604 v196605
theorem v393212 : checked 18 393212 = true := by decide +kernel
theorem v786426 : checked 19 786426 = true := by decide +kernel
theorem v1572854 : checked 20 1572854 = true := by decide +kernel
theorem v3145710 : checked 21 3145710 = true := by decide +kernel
theorem v6291422 : checked 22 6291422 = true := by decide +kernel
theorem v6291423 : checked 22 6291423 = true := by decide +kernel
theorem v3145711 : checked 21 3145711 = true := join 21 3145711 (by decide +kernel) v6291422 v6291423
theorem v1572855 : checked 20 1572855 = true := join 20 1572855 (by decide +kernel) v3145710 v3145711
theorem v786427 : checked 19 786427 = true := join 19 786427 (by decide +kernel) v1572854 v1572855
theorem v393213 : checked 18 393213 = true := join 18 393213 (by decide +kernel) v786426 v786427
theorem v196606 : checked 17 196606 = true := join 17 196606 (by decide +kernel) v393212 v393213
theorem v786428 : checked 19 786428 = true := by decide +kernel
theorem v1572858 : checked 20 1572858 = true := by decide +kernel
theorem v3145718 : checked 21 3145718 = true := by decide +kernel
theorem v6291438 : checked 22 6291438 = true := by decide +kernel
theorem v6291439 : checked 22 6291439 = true := by decide +kernel
theorem v3145719 : checked 21 3145719 = true := join 21 3145719 (by decide +kernel) v6291438 v6291439
theorem v1572859 : checked 20 1572859 = true := join 20 1572859 (by decide +kernel) v3145718 v3145719
theorem v786429 : checked 19 786429 = true := join 19 786429 (by decide +kernel) v1572858 v1572859
theorem v393214 : checked 18 393214 = true := join 18 393214 (by decide +kernel) v786428 v786429
theorem v1572860 : checked 20 1572860 = true := by decide +kernel
theorem v3145722 : checked 21 3145722 = true := by decide +kernel
theorem v6291446 : checked 22 6291446 = true := by decide +kernel
theorem v12582894 : checked 23 12582894 = true := by decide +kernel
theorem v12582895 : checked 23 12582895 = true := by decide +kernel
theorem v6291447 : checked 22 6291447 = true := join 22 6291447 (by decide +kernel) v12582894 v12582895
theorem v3145723 : checked 21 3145723 = true := join 21 3145723 (by decide +kernel) v6291446 v6291447
theorem v1572861 : checked 20 1572861 = true := join 20 1572861 (by decide +kernel) v3145722 v3145723
theorem v786430 : checked 19 786430 = true := join 19 786430 (by decide +kernel) v1572860 v1572861
theorem v3145724 : checked 21 3145724 = true := by decide +kernel
theorem v6291450 : checked 22 6291450 = true := by decide +kernel
theorem v12582902 : checked 23 12582902 = true := by decide +kernel
theorem v12582903 : checked 23 12582903 = true := by decide +kernel
theorem v6291451 : checked 22 6291451 = true := join 22 6291451 (by decide +kernel) v12582902 v12582903
theorem v3145725 : checked 21 3145725 = true := join 21 3145725 (by decide +kernel) v6291450 v6291451
theorem v1572862 : checked 20 1572862 = true := join 20 1572862 (by decide +kernel) v3145724 v3145725
theorem v6291452 : checked 22 6291452 = true := by decide +kernel
theorem v12582906 : checked 23 12582906 = true := by decide +kernel
theorem v12582907 : checked 23 12582907 = true := by decide +kernel
theorem v6291453 : checked 22 6291453 = true := join 22 6291453 (by decide +kernel) v12582906 v12582907
theorem v3145726 : checked 21 3145726 = true := join 21 3145726 (by decide +kernel) v6291452 v6291453
theorem v12582908 : checked 23 12582908 = true := by decide +kernel
theorem v12582909 : checked 23 12582909 = true := by decide +kernel
theorem v6291454 : checked 22 6291454 = true := join 22 6291454 (by decide +kernel) v12582908 v12582909
theorem v12582910 : checked 23 12582910 = true := by decide +kernel
theorem v25165822 : checked 24 25165822 = true := by decide +kernel
theorem v50331646 : checked 25 50331646 = true := by decide +kernel
theorem v100663294 : checked 26 100663294 = true := by decide +kernel
theorem v201326590 : checked 27 201326590 = true := by decide +kernel
theorem v402653182 : checked 28 402653182 = true := by decide +kernel
theorem v805306366 : checked 29 805306366 = true := by decide +kernel
theorem v1610612734 : checked 30 1610612734 = true := by decide +kernel
theorem v3221225470 : checked 31 3221225470 = true := by decide +kernel
theorem v6442450942 : checked 32 6442450942 = true := by decide +kernel
theorem v12884901886 : checked 33 12884901886 = true := by decide +kernel
theorem v25769803774 : checked 34 25769803774 = true := by decide +kernel
theorem v51539607550 : checked 35 51539607550 = true := by decide +kernel
theorem v51539607551 : checked 35 51539607551 = true := by decide +kernel
theorem v25769803775 : checked 34 25769803775 = true := join 34 25769803775 (by decide +kernel) v51539607550 v51539607551
theorem v12884901887 : checked 33 12884901887 = true := join 33 12884901887 (by decide +kernel) v25769803774 v25769803775
theorem v6442450943 : checked 32 6442450943 = true := join 32 6442450943 (by decide +kernel) v12884901886 v12884901887
theorem v3221225471 : checked 31 3221225471 = true := join 31 3221225471 (by decide +kernel) v6442450942 v6442450943
theorem v1610612735 : checked 30 1610612735 = true := join 30 1610612735 (by decide +kernel) v3221225470 v3221225471
theorem v805306367 : checked 29 805306367 = true := join 29 805306367 (by decide +kernel) v1610612734 v1610612735
theorem v402653183 : checked 28 402653183 = true := join 28 402653183 (by decide +kernel) v805306366 v805306367
theorem v201326591 : checked 27 201326591 = true := join 27 201326591 (by decide +kernel) v402653182 v402653183
theorem v100663295 : checked 26 100663295 = true := join 26 100663295 (by decide +kernel) v201326590 v201326591
theorem v50331647 : checked 25 50331647 = true := join 25 50331647 (by decide +kernel) v100663294 v100663295
theorem v25165823 : checked 24 25165823 = true := join 24 25165823 (by decide +kernel) v50331646 v50331647
theorem v12582911 : checked 23 12582911 = true := join 23 12582911 (by decide +kernel) v25165822 v25165823
theorem v6291455 : checked 22 6291455 = true := join 22 6291455 (by decide +kernel) v12582910 v12582911
theorem v3145727 : checked 21 3145727 = true := join 21 3145727 (by decide +kernel) v6291454 v6291455
theorem v1572863 : checked 20 1572863 = true := join 20 1572863 (by decide +kernel) v3145726 v3145727
theorem v786431 : checked 19 786431 = true := join 19 786431 (by decide +kernel) v1572862 v1572863
theorem v393215 : checked 18 393215 = true := join 18 393215 (by decide +kernel) v786430 v786431
theorem v196607 : checked 17 196607 = true := join 17 196607 (by decide +kernel) v393214 v393215
theorem v98303 : checked 16 98303 = true := join 16 98303 (by decide +kernel) v196606 v196607
theorem v49151 : checked 15 49151 = true := join 15 49151 (by decide +kernel) v98302 v98303
theorem v24575 : checked 14 24575 = true := join 14 24575 (by decide +kernel) v49150 v49151
theorem v12287 : checked 13 12287 = true := join 13 12287 (by decide +kernel) v24574 v24575
theorem v6143 : checked 12 6143 = true := join 12 6143 (by decide +kernel) v12286 v12287
theorem v3071 : checked 11 3071 = true := join 11 3071 (by decide +kernel) v6142 v6143
theorem v1535 : checked 10 1535 = true := join 10 1535 (by decide +kernel) v3070 v3071
theorem v767 : checked 9 767 = true := join 9 767 (by decide +kernel) v1534 v1535
theorem v24 : checked 4 24 = true := by decide +kernel
theorem v50 : checked 5 50 = true := by decide +kernel
theorem v102 : checked 6 102 = true := by decide +kernel
theorem v206 : checked 7 206 = true := by decide +kernel
theorem v414 : checked 8 414 = true := by decide +kernel
theorem v830 : checked 9 830 = true := by decide +kernel
theorem v1662 : checked 10 1662 = true := by decide +kernel
theorem v3326 : checked 11 3326 = true := by decide +kernel
theorem v6654 : checked 12 6654 = true := by decide +kernel
theorem v13310 : checked 13 13310 = true := by decide +kernel
theorem v26622 : checked 14 26622 = true := by decide +kernel
theorem v53246 : checked 15 53246 = true := by decide +kernel
theorem v106494 : checked 16 106494 = true := by decide +kernel
theorem v212990 : checked 17 212990 = true := by decide +kernel
theorem v425982 : checked 18 425982 = true := by decide +kernel
theorem v851966 : checked 19 851966 = true := by decide +kernel
theorem v1703934 : checked 20 1703934 = true := by decide +kernel
theorem v3407870 : checked 21 3407870 = true := by decide +kernel
theorem v6815742 : checked 22 6815742 = true := by decide +kernel
theorem v13631486 : checked 23 13631486 = true := by decide +kernel
theorem v27262974 : checked 24 27262974 = true := by decide +kernel
theorem v54525950 : checked 25 54525950 = true := by decide +kernel
theorem v109051902 : checked 26 109051902 = true := by decide +kernel
theorem v109051903 : checked 26 109051903 = true := by decide +kernel
theorem v54525951 : checked 25 54525951 = true := join 25 54525951 (by decide +kernel) v109051902 v109051903
theorem v27262975 : checked 24 27262975 = true := join 24 27262975 (by decide +kernel) v54525950 v54525951
theorem v13631487 : checked 23 13631487 = true := join 23 13631487 (by decide +kernel) v27262974 v27262975
theorem v6815743 : checked 22 6815743 = true := join 22 6815743 (by decide +kernel) v13631486 v13631487
theorem v3407871 : checked 21 3407871 = true := join 21 3407871 (by decide +kernel) v6815742 v6815743
theorem v1703935 : checked 20 1703935 = true := join 20 1703935 (by decide +kernel) v3407870 v3407871
theorem v851967 : checked 19 851967 = true := join 19 851967 (by decide +kernel) v1703934 v1703935
theorem v425983 : checked 18 425983 = true := join 18 425983 (by decide +kernel) v851966 v851967
theorem v212991 : checked 17 212991 = true := join 17 212991 (by decide +kernel) v425982 v425983
theorem v106495 : checked 16 106495 = true := join 16 106495 (by decide +kernel) v212990 v212991
theorem v53247 : checked 15 53247 = true := join 15 53247 (by decide +kernel) v106494 v106495
theorem v26623 : checked 14 26623 = true := join 14 26623 (by decide +kernel) v53246 v53247
theorem v13311 : checked 13 13311 = true := join 13 13311 (by decide +kernel) v26622 v26623
theorem v6655 : checked 12 6655 = true := join 12 6655 (by decide +kernel) v13310 v13311
theorem v3327 : checked 11 3327 = true := join 11 3327 (by decide +kernel) v6654 v6655
theorem v1663 : checked 10 1663 = true := join 10 1663 (by decide +kernel) v3326 v3327
theorem v831 : checked 9 831 = true := join 9 831 (by decide +kernel) v1662 v1663
theorem v415 : checked 8 415 = true := join 8 415 (by decide +kernel) v830 v831
theorem v207 : checked 7 207 = true := join 7 207 (by decide +kernel) v414 v415
theorem v103 : checked 6 103 = true := join 6 103 (by decide +kernel) v206 v207
theorem v51 : checked 5 51 = true := join 5 51 (by decide +kernel) v102 v103
theorem v25 : checked 4 25 = true := join 4 25 (by decide +kernel) v50 v51
theorem v12 : checked 3 12 = true := join 3 12 (by decide +kernel) v24 v25

end Erdos789.Middle
