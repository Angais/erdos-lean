import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v3956 : checked 11 3956 = true := by decide +kernel
theorem v7914 : checked 12 7914 = true := by decide +kernel
theorem v15830 : checked 13 15830 = true := by decide +kernel
theorem v31662 : checked 14 31662 = true := by decide +kernel
theorem v63326 : checked 15 63326 = true := by decide +kernel
theorem v126654 : checked 16 126654 = true := by decide +kernel
theorem v253310 : checked 17 253310 = true := by decide +kernel
theorem v506622 : checked 18 506622 = true := by decide +kernel
theorem v1013246 : checked 19 1013246 = true := by decide +kernel
theorem v2026494 : checked 20 2026494 = true := by decide +kernel
theorem v2026495 : checked 20 2026495 = true := by decide +kernel
theorem v1013247 : checked 19 1013247 = true := join 19 1013247 (by decide +kernel) v2026494 v2026495
theorem v506623 : checked 18 506623 = true := join 18 506623 (by decide +kernel) v1013246 v1013247
theorem v253311 : checked 17 253311 = true := join 17 253311 (by decide +kernel) v506622 v506623
theorem v126655 : checked 16 126655 = true := join 16 126655 (by decide +kernel) v253310 v253311
theorem v63327 : checked 15 63327 = true := join 15 63327 (by decide +kernel) v126654 v126655
theorem v31663 : checked 14 31663 = true := join 14 31663 (by decide +kernel) v63326 v63327
theorem v15831 : checked 13 15831 = true := join 13 15831 (by decide +kernel) v31662 v31663
theorem v7915 : checked 12 7915 = true := join 12 7915 (by decide +kernel) v15830 v15831
theorem v3957 : checked 11 3957 = true := join 11 3957 (by decide +kernel) v7914 v7915
theorem v1978 : checked 10 1978 = true := join 10 1978 (by decide +kernel) v3956 v3957
theorem v7916 : checked 12 7916 = true := by decide +kernel
theorem v15834 : checked 13 15834 = true := by decide +kernel
theorem v31670 : checked 14 31670 = true := by decide +kernel
theorem v63342 : checked 15 63342 = true := by decide +kernel
theorem v126686 : checked 16 126686 = true := by decide +kernel
theorem v253374 : checked 17 253374 = true := by decide +kernel
theorem v506750 : checked 18 506750 = true := by decide +kernel
theorem v1013502 : checked 19 1013502 = true := by decide +kernel
theorem v2027006 : checked 20 2027006 = true := by decide +kernel
theorem v4054014 : checked 21 4054014 = true := by decide +kernel
theorem v8108030 : checked 22 8108030 = true := by decide +kernel
theorem v16216062 : checked 23 16216062 = true := by decide +kernel
theorem v32432126 : checked 24 32432126 = true := by decide +kernel
theorem v64864254 : checked 25 64864254 = true := by decide +kernel
theorem v129728510 : checked 26 129728510 = true := by decide +kernel
theorem v129728511 : checked 26 129728511 = true := by decide +kernel
theorem v64864255 : checked 25 64864255 = true := join 25 64864255 (by decide +kernel) v129728510 v129728511
theorem v32432127 : checked 24 32432127 = true := join 24 32432127 (by decide +kernel) v64864254 v64864255
theorem v16216063 : checked 23 16216063 = true := join 23 16216063 (by decide +kernel) v32432126 v32432127
theorem v8108031 : checked 22 8108031 = true := join 22 8108031 (by decide +kernel) v16216062 v16216063
theorem v4054015 : checked 21 4054015 = true := join 21 4054015 (by decide +kernel) v8108030 v8108031
theorem v2027007 : checked 20 2027007 = true := join 20 2027007 (by decide +kernel) v4054014 v4054015
theorem v1013503 : checked 19 1013503 = true := join 19 1013503 (by decide +kernel) v2027006 v2027007
theorem v506751 : checked 18 506751 = true := join 18 506751 (by decide +kernel) v1013502 v1013503
theorem v253375 : checked 17 253375 = true := join 17 253375 (by decide +kernel) v506750 v506751
theorem v126687 : checked 16 126687 = true := join 16 126687 (by decide +kernel) v253374 v253375
theorem v63343 : checked 15 63343 = true := join 15 63343 (by decide +kernel) v126686 v126687
theorem v31671 : checked 14 31671 = true := join 14 31671 (by decide +kernel) v63342 v63343
theorem v15835 : checked 13 15835 = true := join 13 15835 (by decide +kernel) v31670 v31671
theorem v7917 : checked 12 7917 = true := join 12 7917 (by decide +kernel) v15834 v15835
theorem v3958 : checked 11 3958 = true := join 11 3958 (by decide +kernel) v7916 v7917
theorem v15836 : checked 13 15836 = true := by decide +kernel
theorem v31674 : checked 14 31674 = true := by decide +kernel
theorem v63350 : checked 15 63350 = true := by decide +kernel
theorem v126702 : checked 16 126702 = true := by decide +kernel
theorem v253406 : checked 17 253406 = true := by decide +kernel
theorem v506814 : checked 18 506814 = true := by decide +kernel
theorem v506815 : checked 18 506815 = true := by decide +kernel
theorem v253407 : checked 17 253407 = true := join 17 253407 (by decide +kernel) v506814 v506815
theorem v126703 : checked 16 126703 = true := join 16 126703 (by decide +kernel) v253406 v253407
theorem v63351 : checked 15 63351 = true := join 15 63351 (by decide +kernel) v126702 v126703
theorem v31675 : checked 14 31675 = true := join 14 31675 (by decide +kernel) v63350 v63351
theorem v15837 : checked 13 15837 = true := join 13 15837 (by decide +kernel) v31674 v31675
theorem v7918 : checked 12 7918 = true := join 12 7918 (by decide +kernel) v15836 v15837
theorem v31676 : checked 14 31676 = true := by decide +kernel
theorem v63354 : checked 15 63354 = true := by decide +kernel
theorem v126710 : checked 16 126710 = true := by decide +kernel
theorem v253422 : checked 17 253422 = true := by decide +kernel
theorem v506846 : checked 18 506846 = true := by decide +kernel
theorem v1013694 : checked 19 1013694 = true := by decide +kernel
theorem v2027390 : checked 20 2027390 = true := by decide +kernel
theorem v4054782 : checked 21 4054782 = true := by decide +kernel
theorem v8109566 : checked 22 8109566 = true := by decide +kernel
theorem v16219134 : checked 23 16219134 = true := by decide +kernel
theorem v32438270 : checked 24 32438270 = true := by decide +kernel
theorem v64876542 : checked 25 64876542 = true := by decide +kernel
theorem v129753086 : checked 26 129753086 = true := by decide +kernel
theorem v259506174 : checked 27 259506174 = true := by decide +kernel
theorem v519012350 : checked 28 519012350 = true := by decide +kernel
theorem v1038024702 : checked 29 1038024702 = true := by decide +kernel
theorem v2076049406 : checked 30 2076049406 = true := by decide +kernel
theorem v4152098814 : checked 31 4152098814 = true := by decide +kernel
theorem v4152098815 : checked 31 4152098815 = true := by decide +kernel
theorem v2076049407 : checked 30 2076049407 = true := join 30 2076049407 (by decide +kernel) v4152098814 v4152098815
theorem v1038024703 : checked 29 1038024703 = true := join 29 1038024703 (by decide +kernel) v2076049406 v2076049407
theorem v519012351 : checked 28 519012351 = true := join 28 519012351 (by decide +kernel) v1038024702 v1038024703
theorem v259506175 : checked 27 259506175 = true := join 27 259506175 (by decide +kernel) v519012350 v519012351
theorem v129753087 : checked 26 129753087 = true := join 26 129753087 (by decide +kernel) v259506174 v259506175
theorem v64876543 : checked 25 64876543 = true := join 25 64876543 (by decide +kernel) v129753086 v129753087
theorem v32438271 : checked 24 32438271 = true := join 24 32438271 (by decide +kernel) v64876542 v64876543
theorem v16219135 : checked 23 16219135 = true := join 23 16219135 (by decide +kernel) v32438270 v32438271
theorem v8109567 : checked 22 8109567 = true := join 22 8109567 (by decide +kernel) v16219134 v16219135
theorem v4054783 : checked 21 4054783 = true := join 21 4054783 (by decide +kernel) v8109566 v8109567
theorem v2027391 : checked 20 2027391 = true := join 20 2027391 (by decide +kernel) v4054782 v4054783
theorem v1013695 : checked 19 1013695 = true := join 19 1013695 (by decide +kernel) v2027390 v2027391
theorem v506847 : checked 18 506847 = true := join 18 506847 (by decide +kernel) v1013694 v1013695
theorem v253423 : checked 17 253423 = true := join 17 253423 (by decide +kernel) v506846 v506847
theorem v126711 : checked 16 126711 = true := join 16 126711 (by decide +kernel) v253422 v253423
theorem v63355 : checked 15 63355 = true := join 15 63355 (by decide +kernel) v126710 v126711
theorem v31677 : checked 14 31677 = true := join 14 31677 (by decide +kernel) v63354 v63355
theorem v15838 : checked 13 15838 = true := join 13 15838 (by decide +kernel) v31676 v31677
theorem v63356 : checked 15 63356 = true := by decide +kernel
theorem v126714 : checked 16 126714 = true := by decide +kernel
theorem v253430 : checked 17 253430 = true := by decide +kernel
theorem v506862 : checked 18 506862 = true := by decide +kernel
theorem v1013726 : checked 19 1013726 = true := by decide +kernel
theorem v2027454 : checked 20 2027454 = true := by decide +kernel
theorem v4054910 : checked 21 4054910 = true := by decide +kernel
theorem v8109822 : checked 22 8109822 = true := by decide +kernel
theorem v8109823 : checked 22 8109823 = true := by decide +kernel
theorem v4054911 : checked 21 4054911 = true := join 21 4054911 (by decide +kernel) v8109822 v8109823
theorem v2027455 : checked 20 2027455 = true := join 20 2027455 (by decide +kernel) v4054910 v4054911
theorem v1013727 : checked 19 1013727 = true := join 19 1013727 (by decide +kernel) v2027454 v2027455
theorem v506863 : checked 18 506863 = true := join 18 506863 (by decide +kernel) v1013726 v1013727
theorem v253431 : checked 17 253431 = true := join 17 253431 (by decide +kernel) v506862 v506863
theorem v126715 : checked 16 126715 = true := join 16 126715 (by decide +kernel) v253430 v253431
theorem v63357 : checked 15 63357 = true := join 15 63357 (by decide +kernel) v126714 v126715
theorem v31678 : checked 14 31678 = true := join 14 31678 (by decide +kernel) v63356 v63357
theorem v126716 : checked 16 126716 = true := by decide +kernel
theorem v253434 : checked 17 253434 = true := by decide +kernel
theorem v506870 : checked 18 506870 = true := by decide +kernel
theorem v1013742 : checked 19 1013742 = true := by decide +kernel
theorem v2027486 : checked 20 2027486 = true := by decide +kernel
theorem v4054974 : checked 21 4054974 = true := by decide +kernel
theorem v8109950 : checked 22 8109950 = true := by decide +kernel
theorem v16219902 : checked 23 16219902 = true := by decide +kernel
theorem v32439806 : checked 24 32439806 = true := by decide +kernel
theorem v64879614 : checked 25 64879614 = true := by decide +kernel
theorem v64879615 : checked 25 64879615 = true := by decide +kernel
theorem v32439807 : checked 24 32439807 = true := join 24 32439807 (by decide +kernel) v64879614 v64879615
theorem v16219903 : checked 23 16219903 = true := join 23 16219903 (by decide +kernel) v32439806 v32439807
theorem v8109951 : checked 22 8109951 = true := join 22 8109951 (by decide +kernel) v16219902 v16219903
theorem v4054975 : checked 21 4054975 = true := join 21 4054975 (by decide +kernel) v8109950 v8109951
theorem v2027487 : checked 20 2027487 = true := join 20 2027487 (by decide +kernel) v4054974 v4054975
theorem v1013743 : checked 19 1013743 = true := join 19 1013743 (by decide +kernel) v2027486 v2027487
theorem v506871 : checked 18 506871 = true := join 18 506871 (by decide +kernel) v1013742 v1013743
theorem v253435 : checked 17 253435 = true := join 17 253435 (by decide +kernel) v506870 v506871
theorem v126717 : checked 16 126717 = true := join 16 126717 (by decide +kernel) v253434 v253435
theorem v63358 : checked 15 63358 = true := join 15 63358 (by decide +kernel) v126716 v126717
theorem v253436 : checked 17 253436 = true := by decide +kernel
theorem v506874 : checked 18 506874 = true := by decide +kernel
theorem v1013750 : checked 19 1013750 = true := by decide +kernel
theorem v1013751 : checked 19 1013751 = true := by decide +kernel
theorem v506875 : checked 18 506875 = true := join 18 506875 (by decide +kernel) v1013750 v1013751
theorem v253437 : checked 17 253437 = true := join 17 253437 (by decide +kernel) v506874 v506875
theorem v126718 : checked 16 126718 = true := join 16 126718 (by decide +kernel) v253436 v253437
theorem v506876 : checked 18 506876 = true := by decide +kernel
theorem v1013754 : checked 19 1013754 = true := by decide +kernel
theorem v2027510 : checked 20 2027510 = true := by decide +kernel
theorem v4055022 : checked 21 4055022 = true := by decide +kernel
theorem v8110046 : checked 22 8110046 = true := by decide +kernel
theorem v16220094 : checked 23 16220094 = true := by decide +kernel
theorem v32440190 : checked 24 32440190 = true := by decide +kernel
theorem v32440191 : checked 24 32440191 = true := by decide +kernel
theorem v16220095 : checked 23 16220095 = true := join 23 16220095 (by decide +kernel) v32440190 v32440191
theorem v8110047 : checked 22 8110047 = true := join 22 8110047 (by decide +kernel) v16220094 v16220095
theorem v4055023 : checked 21 4055023 = true := join 21 4055023 (by decide +kernel) v8110046 v8110047
theorem v2027511 : checked 20 2027511 = true := join 20 2027511 (by decide +kernel) v4055022 v4055023
theorem v1013755 : checked 19 1013755 = true := join 19 1013755 (by decide +kernel) v2027510 v2027511
theorem v506877 : checked 18 506877 = true := join 18 506877 (by decide +kernel) v1013754 v1013755
theorem v253438 : checked 17 253438 = true := join 17 253438 (by decide +kernel) v506876 v506877
theorem v1013756 : checked 19 1013756 = true := by decide +kernel
theorem v2027514 : checked 20 2027514 = true := by decide +kernel
theorem v4055030 : checked 21 4055030 = true := by decide +kernel
theorem v8110062 : checked 22 8110062 = true := by decide +kernel
theorem v16220126 : checked 23 16220126 = true := by decide +kernel
theorem v16220127 : checked 23 16220127 = true := by decide +kernel
theorem v8110063 : checked 22 8110063 = true := join 22 8110063 (by decide +kernel) v16220126 v16220127
theorem v4055031 : checked 21 4055031 = true := join 21 4055031 (by decide +kernel) v8110062 v8110063
theorem v2027515 : checked 20 2027515 = true := join 20 2027515 (by decide +kernel) v4055030 v4055031
theorem v1013757 : checked 19 1013757 = true := join 19 1013757 (by decide +kernel) v2027514 v2027515
theorem v506878 : checked 18 506878 = true := join 18 506878 (by decide +kernel) v1013756 v1013757
theorem v2027516 : checked 20 2027516 = true := by decide +kernel
theorem v4055034 : checked 21 4055034 = true := by decide +kernel
theorem v8110070 : checked 22 8110070 = true := by decide +kernel
theorem v16220142 : checked 23 16220142 = true := by decide +kernel
theorem v32440286 : checked 24 32440286 = true := by decide +kernel
theorem v64880574 : checked 25 64880574 = true := by decide +kernel
theorem v129761150 : checked 26 129761150 = true := by decide +kernel
theorem v129761151 : checked 26 129761151 = true := by decide +kernel
theorem v64880575 : checked 25 64880575 = true := join 25 64880575 (by decide +kernel) v129761150 v129761151
theorem v32440287 : checked 24 32440287 = true := join 24 32440287 (by decide +kernel) v64880574 v64880575
theorem v16220143 : checked 23 16220143 = true := join 23 16220143 (by decide +kernel) v32440286 v32440287
theorem v8110071 : checked 22 8110071 = true := join 22 8110071 (by decide +kernel) v16220142 v16220143
theorem v4055035 : checked 21 4055035 = true := join 21 4055035 (by decide +kernel) v8110070 v8110071
theorem v2027517 : checked 20 2027517 = true := join 20 2027517 (by decide +kernel) v4055034 v4055035
theorem v1013758 : checked 19 1013758 = true := join 19 1013758 (by decide +kernel) v2027516 v2027517
theorem v2027518 : checked 20 2027518 = true := by decide +kernel
theorem v4055038 : checked 21 4055038 = true := by decide +kernel
theorem v8110078 : checked 22 8110078 = true := by decide +kernel
theorem v32440316 : checked 24 32440316 = true := by decide +kernel
theorem v32440317 : checked 24 32440317 = true := by decide +kernel
theorem v16220158 : checked 23 16220158 = true := join 23 16220158 (by decide +kernel) v32440316 v32440317
theorem v32440318 : checked 24 32440318 = true := by decide +kernel
theorem v64880638 : checked 25 64880638 = true := by decide +kernel
theorem v129761278 : checked 26 129761278 = true := by decide +kernel
theorem v259522558 : checked 27 259522558 = true := by decide +kernel
theorem v519045118 : checked 28 519045118 = true := by decide +kernel
theorem v1038090238 : checked 29 1038090238 = true := by decide +kernel
theorem v2076180478 : checked 30 2076180478 = true := by decide +kernel
theorem v4152360958 : checked 31 4152360958 = true := by decide +kernel
theorem v8304721918 : checked 32 8304721918 = true := by decide +kernel
theorem v16609443838 : checked 33 16609443838 = true := by decide +kernel
theorem v33218887678 : checked 34 33218887678 = true := by decide +kernel
theorem v66437775358 : checked 35 66437775358 = true := by decide +kernel
theorem v132875550718 : checked 36 132875550718 = true := by decide +kernel
theorem v265751101438 : checked 37 265751101438 = true := by decide +kernel
theorem v531502202878 : checked 38 531502202878 = true := by decide +kernel
theorem v1063004405758 : checked 39 1063004405758 = true := by decide +kernel
theorem v2126008811518 : checked 40 2126008811518 = true := by decide +kernel
theorem v4252017623038 : checked 41 4252017623038 = true := by decide +kernel
theorem v8504035246078 : checked 42 8504035246078 = true := by decide +kernel
theorem v17008070492158 : checked 43 17008070492158 = true := by decide +kernel
theorem v34016140984318 : checked 44 34016140984318 = true := by decide +kernel
theorem v68032281968638 : checked 45 68032281968638 = true := by decide +kernel
theorem v136064563937278 : checked 46 136064563937278 = true := by decide +kernel
theorem v136064563937279 : checked 46 136064563937279 = true := by decide +kernel
theorem v68032281968639 : checked 45 68032281968639 = true := join 45 68032281968639 (by decide +kernel) v136064563937278 v136064563937279
theorem v34016140984319 : checked 44 34016140984319 = true := join 44 34016140984319 (by decide +kernel) v68032281968638 v68032281968639
theorem v17008070492159 : checked 43 17008070492159 = true := join 43 17008070492159 (by decide +kernel) v34016140984318 v34016140984319
theorem v8504035246079 : checked 42 8504035246079 = true := join 42 8504035246079 (by decide +kernel) v17008070492158 v17008070492159
theorem v4252017623039 : checked 41 4252017623039 = true := join 41 4252017623039 (by decide +kernel) v8504035246078 v8504035246079
theorem v2126008811519 : checked 40 2126008811519 = true := join 40 2126008811519 (by decide +kernel) v4252017623038 v4252017623039
theorem v1063004405759 : checked 39 1063004405759 = true := join 39 1063004405759 (by decide +kernel) v2126008811518 v2126008811519
theorem v531502202879 : checked 38 531502202879 = true := join 38 531502202879 (by decide +kernel) v1063004405758 v1063004405759
theorem v265751101439 : checked 37 265751101439 = true := join 37 265751101439 (by decide +kernel) v531502202878 v531502202879
theorem v132875550719 : checked 36 132875550719 = true := join 36 132875550719 (by decide +kernel) v265751101438 v265751101439
theorem v66437775359 : checked 35 66437775359 = true := join 35 66437775359 (by decide +kernel) v132875550718 v132875550719
theorem v33218887679 : checked 34 33218887679 = true := join 34 33218887679 (by decide +kernel) v66437775358 v66437775359
theorem v16609443839 : checked 33 16609443839 = true := join 33 16609443839 (by decide +kernel) v33218887678 v33218887679
theorem v8304721919 : checked 32 8304721919 = true := join 32 8304721919 (by decide +kernel) v16609443838 v16609443839
theorem v4152360959 : checked 31 4152360959 = true := join 31 4152360959 (by decide +kernel) v8304721918 v8304721919
theorem v2076180479 : checked 30 2076180479 = true := join 30 2076180479 (by decide +kernel) v4152360958 v4152360959
theorem v1038090239 : checked 29 1038090239 = true := join 29 1038090239 (by decide +kernel) v2076180478 v2076180479
theorem v519045119 : checked 28 519045119 = true := join 28 519045119 (by decide +kernel) v1038090238 v1038090239
theorem v259522559 : checked 27 259522559 = true := join 27 259522559 (by decide +kernel) v519045118 v519045119
theorem v129761279 : checked 26 129761279 = true := join 26 129761279 (by decide +kernel) v259522558 v259522559
theorem v64880639 : checked 25 64880639 = true := join 25 64880639 (by decide +kernel) v129761278 v129761279
theorem v32440319 : checked 24 32440319 = true := join 24 32440319 (by decide +kernel) v64880638 v64880639
theorem v16220159 : checked 23 16220159 = true := join 23 16220159 (by decide +kernel) v32440318 v32440319
theorem v8110079 : checked 22 8110079 = true := join 22 8110079 (by decide +kernel) v16220158 v16220159
theorem v4055039 : checked 21 4055039 = true := join 21 4055039 (by decide +kernel) v8110078 v8110079
theorem v2027519 : checked 20 2027519 = true := join 20 2027519 (by decide +kernel) v4055038 v4055039
theorem v1013759 : checked 19 1013759 = true := join 19 1013759 (by decide +kernel) v2027518 v2027519
theorem v506879 : checked 18 506879 = true := join 18 506879 (by decide +kernel) v1013758 v1013759
theorem v253439 : checked 17 253439 = true := join 17 253439 (by decide +kernel) v506878 v506879
theorem v126719 : checked 16 126719 = true := join 16 126719 (by decide +kernel) v253438 v253439
theorem v63359 : checked 15 63359 = true := join 15 63359 (by decide +kernel) v126718 v126719
theorem v31679 : checked 14 31679 = true := join 14 31679 (by decide +kernel) v63358 v63359
theorem v15839 : checked 13 15839 = true := join 13 15839 (by decide +kernel) v31678 v31679
theorem v7919 : checked 12 7919 = true := join 12 7919 (by decide +kernel) v15838 v15839
theorem v3959 : checked 11 3959 = true := join 11 3959 (by decide +kernel) v7918 v7919
theorem v1979 : checked 10 1979 = true := join 10 1979 (by decide +kernel) v3958 v3959
theorem v989 : checked 9 989 = true := join 9 989 (by decide +kernel) v1978 v1979

end Erdos789
