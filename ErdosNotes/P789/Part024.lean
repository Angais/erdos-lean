import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v786424 : checked 19 786424 = true := by decide +kernel
theorem v1572850 : checked 20 1572850 = true := by decide +kernel
theorem v3145702 : checked 21 3145702 = true := by decide +kernel
theorem v6291406 : checked 22 6291406 = true := by decide +kernel
theorem v12582814 : checked 23 12582814 = true := by decide +kernel
theorem v25165630 : checked 24 25165630 = true := by decide +kernel
theorem v50331262 : checked 25 50331262 = true := by decide +kernel
theorem v100662526 : checked 26 100662526 = true := by decide +kernel
theorem v100662527 : checked 26 100662527 = true := by decide +kernel
theorem v50331263 : checked 25 50331263 = true := join 25 50331263 (by decide +kernel) v100662526 v100662527
theorem v25165631 : checked 24 25165631 = true := join 24 25165631 (by decide +kernel) v50331262 v50331263
theorem v12582815 : checked 23 12582815 = true := join 23 12582815 (by decide +kernel) v25165630 v25165631
theorem v6291407 : checked 22 6291407 = true := join 22 6291407 (by decide +kernel) v12582814 v12582815
theorem v3145703 : checked 21 3145703 = true := join 21 3145703 (by decide +kernel) v6291406 v6291407
theorem v1572851 : checked 20 1572851 = true := join 20 1572851 (by decide +kernel) v3145702 v3145703
theorem v786425 : checked 19 786425 = true := join 19 786425 (by decide +kernel) v1572850 v1572851
theorem v393212 : checked 18 393212 = true := join 18 393212 (by decide +kernel) v786424 v786425
theorem v1572852 : checked 20 1572852 = true := by decide +kernel
theorem v3145706 : checked 21 3145706 = true := by decide +kernel
theorem v6291414 : checked 22 6291414 = true := by decide +kernel
theorem v12582830 : checked 23 12582830 = true := by decide +kernel
theorem v25165662 : checked 24 25165662 = true := by decide +kernel
theorem v50331326 : checked 25 50331326 = true := by decide +kernel
theorem v100662654 : checked 26 100662654 = true := by decide +kernel
theorem v201325310 : checked 27 201325310 = true := by decide +kernel
theorem v402650622 : checked 28 402650622 = true := by decide +kernel
theorem v805301246 : checked 29 805301246 = true := by decide +kernel
theorem v805301247 : checked 29 805301247 = true := by decide +kernel
theorem v402650623 : checked 28 402650623 = true := join 28 402650623 (by decide +kernel) v805301246 v805301247
theorem v201325311 : checked 27 201325311 = true := join 27 201325311 (by decide +kernel) v402650622 v402650623
theorem v100662655 : checked 26 100662655 = true := join 26 100662655 (by decide +kernel) v201325310 v201325311
theorem v50331327 : checked 25 50331327 = true := join 25 50331327 (by decide +kernel) v100662654 v100662655
theorem v25165663 : checked 24 25165663 = true := join 24 25165663 (by decide +kernel) v50331326 v50331327
theorem v12582831 : checked 23 12582831 = true := join 23 12582831 (by decide +kernel) v25165662 v25165663
theorem v6291415 : checked 22 6291415 = true := join 22 6291415 (by decide +kernel) v12582830 v12582831
theorem v3145707 : checked 21 3145707 = true := join 21 3145707 (by decide +kernel) v6291414 v6291415
theorem v1572853 : checked 20 1572853 = true := join 20 1572853 (by decide +kernel) v3145706 v3145707
theorem v786426 : checked 19 786426 = true := join 19 786426 (by decide +kernel) v1572852 v1572853
theorem v3145708 : checked 21 3145708 = true := by decide +kernel
theorem v6291418 : checked 22 6291418 = true := by decide +kernel
theorem v12582838 : checked 23 12582838 = true := by decide +kernel
theorem v25165678 : checked 24 25165678 = true := by decide +kernel
theorem v50331358 : checked 25 50331358 = true := by decide +kernel
theorem v100662718 : checked 26 100662718 = true := by decide +kernel
theorem v100662719 : checked 26 100662719 = true := by decide +kernel
theorem v50331359 : checked 25 50331359 = true := join 25 50331359 (by decide +kernel) v100662718 v100662719
theorem v25165679 : checked 24 25165679 = true := join 24 25165679 (by decide +kernel) v50331358 v50331359
theorem v12582839 : checked 23 12582839 = true := join 23 12582839 (by decide +kernel) v25165678 v25165679
theorem v6291419 : checked 22 6291419 = true := join 22 6291419 (by decide +kernel) v12582838 v12582839
theorem v3145709 : checked 21 3145709 = true := join 21 3145709 (by decide +kernel) v6291418 v6291419
theorem v1572854 : checked 20 1572854 = true := join 20 1572854 (by decide +kernel) v3145708 v3145709
theorem v6291420 : checked 22 6291420 = true := by decide +kernel
theorem v12582842 : checked 23 12582842 = true := by decide +kernel
theorem v25165686 : checked 24 25165686 = true := by decide +kernel
theorem v50331374 : checked 25 50331374 = true := by decide +kernel
theorem v100662750 : checked 26 100662750 = true := by decide +kernel
theorem v201325502 : checked 27 201325502 = true := by decide +kernel
theorem v201325503 : checked 27 201325503 = true := by decide +kernel
theorem v100662751 : checked 26 100662751 = true := join 26 100662751 (by decide +kernel) v201325502 v201325503
theorem v50331375 : checked 25 50331375 = true := join 25 50331375 (by decide +kernel) v100662750 v100662751
theorem v25165687 : checked 24 25165687 = true := join 24 25165687 (by decide +kernel) v50331374 v50331375
theorem v12582843 : checked 23 12582843 = true := join 23 12582843 (by decide +kernel) v25165686 v25165687
theorem v6291421 : checked 22 6291421 = true := join 22 6291421 (by decide +kernel) v12582842 v12582843
theorem v3145710 : checked 21 3145710 = true := join 21 3145710 (by decide +kernel) v6291420 v6291421
theorem v12582844 : checked 23 12582844 = true := by decide +kernel
theorem v25165690 : checked 24 25165690 = true := by decide +kernel
theorem v50331382 : checked 25 50331382 = true := by decide +kernel
theorem v100662766 : checked 26 100662766 = true := by decide +kernel
theorem v201325534 : checked 27 201325534 = true := by decide +kernel
theorem v201325535 : checked 27 201325535 = true := by decide +kernel
theorem v100662767 : checked 26 100662767 = true := join 26 100662767 (by decide +kernel) v201325534 v201325535
theorem v50331383 : checked 25 50331383 = true := join 25 50331383 (by decide +kernel) v100662766 v100662767
theorem v25165691 : checked 24 25165691 = true := join 24 25165691 (by decide +kernel) v50331382 v50331383
theorem v12582845 : checked 23 12582845 = true := join 23 12582845 (by decide +kernel) v25165690 v25165691
theorem v6291422 : checked 22 6291422 = true := join 22 6291422 (by decide +kernel) v12582844 v12582845
theorem v25165692 : checked 24 25165692 = true := by decide +kernel
theorem v50331386 : checked 25 50331386 = true := by decide +kernel
theorem v100662774 : checked 26 100662774 = true := by decide +kernel
theorem v201325550 : checked 27 201325550 = true := by decide +kernel
theorem v402651102 : checked 28 402651102 = true := by decide +kernel
theorem v805302206 : checked 29 805302206 = true := by decide +kernel
theorem v1610604414 : checked 30 1610604414 = true := by decide +kernel
theorem v1610604415 : checked 30 1610604415 = true := by decide +kernel
theorem v805302207 : checked 29 805302207 = true := join 29 805302207 (by decide +kernel) v1610604414 v1610604415
theorem v402651103 : checked 28 402651103 = true := join 28 402651103 (by decide +kernel) v805302206 v805302207
theorem v201325551 : checked 27 201325551 = true := join 27 201325551 (by decide +kernel) v402651102 v402651103
theorem v100662775 : checked 26 100662775 = true := join 26 100662775 (by decide +kernel) v201325550 v201325551
theorem v50331387 : checked 25 50331387 = true := join 25 50331387 (by decide +kernel) v100662774 v100662775
theorem v25165693 : checked 24 25165693 = true := join 24 25165693 (by decide +kernel) v50331386 v50331387
theorem v12582846 : checked 23 12582846 = true := join 23 12582846 (by decide +kernel) v25165692 v25165693
theorem v50331388 : checked 25 50331388 = true := by decide +kernel
theorem v100662778 : checked 26 100662778 = true := by decide +kernel
theorem v201325558 : checked 27 201325558 = true := by decide +kernel
theorem v201325559 : checked 27 201325559 = true := by decide +kernel
theorem v100662779 : checked 26 100662779 = true := join 26 100662779 (by decide +kernel) v201325558 v201325559
theorem v50331389 : checked 25 50331389 = true := join 25 50331389 (by decide +kernel) v100662778 v100662779
theorem v25165694 : checked 24 25165694 = true := join 24 25165694 (by decide +kernel) v50331388 v50331389
theorem v100662780 : checked 26 100662780 = true := by decide +kernel
theorem v201325562 : checked 27 201325562 = true := by decide +kernel
theorem v201325563 : checked 27 201325563 = true := by decide +kernel
theorem v100662781 : checked 26 100662781 = true := join 26 100662781 (by decide +kernel) v201325562 v201325563
theorem v50331390 : checked 25 50331390 = true := join 25 50331390 (by decide +kernel) v100662780 v100662781
theorem v100662782 : checked 26 100662782 = true := by decide +kernel
theorem v402651132 : checked 28 402651132 = true := by decide +kernel
theorem v402651133 : checked 28 402651133 = true := by decide +kernel
theorem v201325566 : checked 27 201325566 = true := join 27 201325566 (by decide +kernel) v402651132 v402651133
theorem v805302268 : checked 29 805302268 = true := by decide +kernel
theorem v805302269 : checked 29 805302269 = true := by decide +kernel
theorem v402651134 : checked 28 402651134 = true := join 28 402651134 (by decide +kernel) v805302268 v805302269
theorem v805302270 : checked 29 805302270 = true := by decide +kernel
theorem v1610604542 : checked 30 1610604542 = true := by decide +kernel
theorem v3221209086 : checked 31 3221209086 = true := by decide +kernel
theorem v6442418174 : checked 32 6442418174 = true := by decide +kernel
theorem v12884836350 : checked 33 12884836350 = true := by decide +kernel
theorem v25769672702 : checked 34 25769672702 = true := by decide +kernel
theorem v51539345406 : checked 35 51539345406 = true := by decide +kernel
theorem v103078690814 : checked 36 103078690814 = true := by decide +kernel
theorem v206157381630 : checked 37 206157381630 = true := by decide +kernel
theorem v412314763262 : checked 38 412314763262 = true := by decide +kernel
theorem v824629526526 : checked 39 824629526526 = true := by decide +kernel
theorem v1649259053054 : checked 40 1649259053054 = true := by decide +kernel
theorem v3298518106110 : checked 41 3298518106110 = true := by decide +kernel
theorem v6597036212222 : checked 42 6597036212222 = true := by decide +kernel
theorem v13194072424446 : checked 43 13194072424446 = true := by decide +kernel
theorem v26388144848894 : checked 44 26388144848894 = true := by decide +kernel
theorem v52776289697790 : checked 45 52776289697790 = true := by decide +kernel
theorem v105552579395582 : checked 46 105552579395582 = true := by decide +kernel
theorem v211105158791166 : checked 47 211105158791166 = true := by decide +kernel
theorem v211105158791167 : checked 47 211105158791167 = true := by decide +kernel
theorem v105552579395583 : checked 46 105552579395583 = true := join 46 105552579395583 (by decide +kernel) v211105158791166 v211105158791167
theorem v52776289697791 : checked 45 52776289697791 = true := join 45 52776289697791 (by decide +kernel) v105552579395582 v105552579395583
theorem v26388144848895 : checked 44 26388144848895 = true := join 44 26388144848895 (by decide +kernel) v52776289697790 v52776289697791
theorem v13194072424447 : checked 43 13194072424447 = true := join 43 13194072424447 (by decide +kernel) v26388144848894 v26388144848895
theorem v6597036212223 : checked 42 6597036212223 = true := join 42 6597036212223 (by decide +kernel) v13194072424446 v13194072424447
theorem v3298518106111 : checked 41 3298518106111 = true := join 41 3298518106111 (by decide +kernel) v6597036212222 v6597036212223
theorem v1649259053055 : checked 40 1649259053055 = true := join 40 1649259053055 (by decide +kernel) v3298518106110 v3298518106111
theorem v824629526527 : checked 39 824629526527 = true := join 39 824629526527 (by decide +kernel) v1649259053054 v1649259053055
theorem v412314763263 : checked 38 412314763263 = true := join 38 412314763263 (by decide +kernel) v824629526526 v824629526527
theorem v206157381631 : checked 37 206157381631 = true := join 37 206157381631 (by decide +kernel) v412314763262 v412314763263
theorem v103078690815 : checked 36 103078690815 = true := join 36 103078690815 (by decide +kernel) v206157381630 v206157381631
theorem v51539345407 : checked 35 51539345407 = true := join 35 51539345407 (by decide +kernel) v103078690814 v103078690815
theorem v25769672703 : checked 34 25769672703 = true := join 34 25769672703 (by decide +kernel) v51539345406 v51539345407
theorem v12884836351 : checked 33 12884836351 = true := join 33 12884836351 (by decide +kernel) v25769672702 v25769672703
theorem v6442418175 : checked 32 6442418175 = true := join 32 6442418175 (by decide +kernel) v12884836350 v12884836351
theorem v3221209087 : checked 31 3221209087 = true := join 31 3221209087 (by decide +kernel) v6442418174 v6442418175
theorem v1610604543 : checked 30 1610604543 = true := join 30 1610604543 (by decide +kernel) v3221209086 v3221209087
theorem v805302271 : checked 29 805302271 = true := join 29 805302271 (by decide +kernel) v1610604542 v1610604543
theorem v402651135 : checked 28 402651135 = true := join 28 402651135 (by decide +kernel) v805302270 v805302271
theorem v201325567 : checked 27 201325567 = true := join 27 201325567 (by decide +kernel) v402651134 v402651135
theorem v100662783 : checked 26 100662783 = true := join 26 100662783 (by decide +kernel) v201325566 v201325567
theorem v50331391 : checked 25 50331391 = true := join 25 50331391 (by decide +kernel) v100662782 v100662783
theorem v25165695 : checked 24 25165695 = true := join 24 25165695 (by decide +kernel) v50331390 v50331391
theorem v12582847 : checked 23 12582847 = true := join 23 12582847 (by decide +kernel) v25165694 v25165695
theorem v6291423 : checked 22 6291423 = true := join 22 6291423 (by decide +kernel) v12582846 v12582847
theorem v3145711 : checked 21 3145711 = true := join 21 3145711 (by decide +kernel) v6291422 v6291423
theorem v1572855 : checked 20 1572855 = true := join 20 1572855 (by decide +kernel) v3145710 v3145711
theorem v786427 : checked 19 786427 = true := join 19 786427 (by decide +kernel) v1572854 v1572855
theorem v393213 : checked 18 393213 = true := join 18 393213 (by decide +kernel) v786426 v786427
theorem v196606 : checked 17 196606 = true := join 17 196606 (by decide +kernel) v393212 v393213
theorem v1572856 : checked 20 1572856 = true := by decide +kernel
theorem v3145714 : checked 21 3145714 = true := by decide +kernel
theorem v6291430 : checked 22 6291430 = true := by decide +kernel
theorem v12582862 : checked 23 12582862 = true := by decide +kernel
theorem v25165726 : checked 24 25165726 = true := by decide +kernel
theorem v25165727 : checked 24 25165727 = true := by decide +kernel
theorem v12582863 : checked 23 12582863 = true := join 23 12582863 (by decide +kernel) v25165726 v25165727
theorem v6291431 : checked 22 6291431 = true := join 22 6291431 (by decide +kernel) v12582862 v12582863
theorem v3145715 : checked 21 3145715 = true := join 21 3145715 (by decide +kernel) v6291430 v6291431
theorem v1572857 : checked 20 1572857 = true := join 20 1572857 (by decide +kernel) v3145714 v3145715
theorem v786428 : checked 19 786428 = true := join 19 786428 (by decide +kernel) v1572856 v1572857
theorem v3145716 : checked 21 3145716 = true := by decide +kernel
theorem v6291434 : checked 22 6291434 = true := by decide +kernel
theorem v12582870 : checked 23 12582870 = true := by decide +kernel
theorem v25165742 : checked 24 25165742 = true := by decide +kernel
theorem v25165743 : checked 24 25165743 = true := by decide +kernel
theorem v12582871 : checked 23 12582871 = true := join 23 12582871 (by decide +kernel) v25165742 v25165743
theorem v6291435 : checked 22 6291435 = true := join 22 6291435 (by decide +kernel) v12582870 v12582871
theorem v3145717 : checked 21 3145717 = true := join 21 3145717 (by decide +kernel) v6291434 v6291435
theorem v1572858 : checked 20 1572858 = true := join 20 1572858 (by decide +kernel) v3145716 v3145717
theorem v6291436 : checked 22 6291436 = true := by decide +kernel
theorem v12582874 : checked 23 12582874 = true := by decide +kernel
theorem v12582875 : checked 23 12582875 = true := by decide +kernel
theorem v6291437 : checked 22 6291437 = true := join 22 6291437 (by decide +kernel) v12582874 v12582875
theorem v3145718 : checked 21 3145718 = true := join 21 3145718 (by decide +kernel) v6291436 v6291437
theorem v12582876 : checked 23 12582876 = true := by decide +kernel
theorem v25165754 : checked 24 25165754 = true := by decide +kernel
theorem v50331510 : checked 25 50331510 = true := by decide +kernel
theorem v100663022 : checked 26 100663022 = true := by decide +kernel
theorem v100663023 : checked 26 100663023 = true := by decide +kernel
theorem v50331511 : checked 25 50331511 = true := join 25 50331511 (by decide +kernel) v100663022 v100663023
theorem v25165755 : checked 24 25165755 = true := join 24 25165755 (by decide +kernel) v50331510 v50331511
theorem v12582877 : checked 23 12582877 = true := join 23 12582877 (by decide +kernel) v25165754 v25165755
theorem v6291438 : checked 22 6291438 = true := join 22 6291438 (by decide +kernel) v12582876 v12582877
theorem v25165756 : checked 24 25165756 = true := by decide +kernel
theorem v50331514 : checked 25 50331514 = true := by decide +kernel
theorem v50331515 : checked 25 50331515 = true := by decide +kernel
theorem v25165757 : checked 24 25165757 = true := join 24 25165757 (by decide +kernel) v50331514 v50331515
theorem v12582878 : checked 23 12582878 = true := join 23 12582878 (by decide +kernel) v25165756 v25165757
theorem v25165758 : checked 24 25165758 = true := by decide +kernel
theorem v50331518 : checked 25 50331518 = true := by decide +kernel
theorem v100663038 : checked 26 100663038 = true := by decide +kernel
theorem v201326078 : checked 27 201326078 = true := by decide +kernel
theorem v402652158 : checked 28 402652158 = true := by decide +kernel
theorem v805304318 : checked 29 805304318 = true := by decide +kernel
theorem v1610608638 : checked 30 1610608638 = true := by decide +kernel
theorem v3221217278 : checked 31 3221217278 = true := by decide +kernel
theorem v6442434558 : checked 32 6442434558 = true := by decide +kernel
theorem v12884869118 : checked 33 12884869118 = true := by decide +kernel
theorem v25769738238 : checked 34 25769738238 = true := by decide +kernel
theorem v51539476478 : checked 35 51539476478 = true := by decide +kernel
theorem v103078952958 : checked 36 103078952958 = true := by decide +kernel
theorem v206157905918 : checked 37 206157905918 = true := by decide +kernel
theorem v412315811838 : checked 38 412315811838 = true := by decide +kernel
theorem v824631623678 : checked 39 824631623678 = true := by decide +kernel
theorem v1649263247358 : checked 40 1649263247358 = true := by decide +kernel
theorem v3298526494718 : checked 41 3298526494718 = true := by decide +kernel
theorem v6597052989438 : checked 42 6597052989438 = true := by decide +kernel
theorem v13194105978878 : checked 43 13194105978878 = true := by decide +kernel
theorem v26388211957758 : checked 44 26388211957758 = true := by decide +kernel
theorem v52776423915518 : checked 45 52776423915518 = true := by decide +kernel
theorem v52776423915519 : checked 45 52776423915519 = true := by decide +kernel
theorem v26388211957759 : checked 44 26388211957759 = true := join 44 26388211957759 (by decide +kernel) v52776423915518 v52776423915519
theorem v13194105978879 : checked 43 13194105978879 = true := join 43 13194105978879 (by decide +kernel) v26388211957758 v26388211957759
theorem v6597052989439 : checked 42 6597052989439 = true := join 42 6597052989439 (by decide +kernel) v13194105978878 v13194105978879
theorem v3298526494719 : checked 41 3298526494719 = true := join 41 3298526494719 (by decide +kernel) v6597052989438 v6597052989439
theorem v1649263247359 : checked 40 1649263247359 = true := join 40 1649263247359 (by decide +kernel) v3298526494718 v3298526494719
theorem v824631623679 : checked 39 824631623679 = true := join 39 824631623679 (by decide +kernel) v1649263247358 v1649263247359
theorem v412315811839 : checked 38 412315811839 = true := join 38 412315811839 (by decide +kernel) v824631623678 v824631623679
theorem v206157905919 : checked 37 206157905919 = true := join 37 206157905919 (by decide +kernel) v412315811838 v412315811839
theorem v103078952959 : checked 36 103078952959 = true := join 36 103078952959 (by decide +kernel) v206157905918 v206157905919
theorem v51539476479 : checked 35 51539476479 = true := join 35 51539476479 (by decide +kernel) v103078952958 v103078952959
theorem v25769738239 : checked 34 25769738239 = true := join 34 25769738239 (by decide +kernel) v51539476478 v51539476479
theorem v12884869119 : checked 33 12884869119 = true := join 33 12884869119 (by decide +kernel) v25769738238 v25769738239
theorem v6442434559 : checked 32 6442434559 = true := join 32 6442434559 (by decide +kernel) v12884869118 v12884869119
theorem v3221217279 : checked 31 3221217279 = true := join 31 3221217279 (by decide +kernel) v6442434558 v6442434559
theorem v1610608639 : checked 30 1610608639 = true := join 30 1610608639 (by decide +kernel) v3221217278 v3221217279
theorem v805304319 : checked 29 805304319 = true := join 29 805304319 (by decide +kernel) v1610608638 v1610608639
theorem v402652159 : checked 28 402652159 = true := join 28 402652159 (by decide +kernel) v805304318 v805304319
theorem v201326079 : checked 27 201326079 = true := join 27 201326079 (by decide +kernel) v402652158 v402652159
theorem v100663039 : checked 26 100663039 = true := join 26 100663039 (by decide +kernel) v201326078 v201326079
theorem v50331519 : checked 25 50331519 = true := join 25 50331519 (by decide +kernel) v100663038 v100663039
theorem v25165759 : checked 24 25165759 = true := join 24 25165759 (by decide +kernel) v50331518 v50331519
theorem v12582879 : checked 23 12582879 = true := join 23 12582879 (by decide +kernel) v25165758 v25165759
theorem v6291439 : checked 22 6291439 = true := join 22 6291439 (by decide +kernel) v12582878 v12582879
theorem v3145719 : checked 21 3145719 = true := join 21 3145719 (by decide +kernel) v6291438 v6291439
theorem v1572859 : checked 20 1572859 = true := join 20 1572859 (by decide +kernel) v3145718 v3145719
theorem v786429 : checked 19 786429 = true := join 19 786429 (by decide +kernel) v1572858 v1572859
theorem v393214 : checked 18 393214 = true := join 18 393214 (by decide +kernel) v786428 v786429

end Erdos789
