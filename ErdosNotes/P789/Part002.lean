import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v81916 : checked 16 81916 = true := by decide +kernel
theorem v163834 : checked 17 163834 = true := by decide +kernel
theorem v327670 : checked 18 327670 = true := by decide +kernel
theorem v655342 : checked 19 655342 = true := by decide +kernel
theorem v1310686 : checked 20 1310686 = true := by decide +kernel
theorem v2621374 : checked 21 2621374 = true := by decide +kernel
theorem v5242750 : checked 22 5242750 = true := by decide +kernel
theorem v10485502 : checked 23 10485502 = true := by decide +kernel
theorem v20971006 : checked 24 20971006 = true := by decide +kernel
theorem v41942014 : checked 25 41942014 = true := by decide +kernel
theorem v83884030 : checked 26 83884030 = true := by decide +kernel
theorem v167768062 : checked 27 167768062 = true := by decide +kernel
theorem v335536126 : checked 28 335536126 = true := by decide +kernel
theorem v335536127 : checked 28 335536127 = true := by decide +kernel
theorem v167768063 : checked 27 167768063 = true := join 27 167768063 (by decide +kernel) v335536126 v335536127
theorem v83884031 : checked 26 83884031 = true := join 26 83884031 (by decide +kernel) v167768062 v167768063
theorem v41942015 : checked 25 41942015 = true := join 25 41942015 (by decide +kernel) v83884030 v83884031
theorem v20971007 : checked 24 20971007 = true := join 24 20971007 (by decide +kernel) v41942014 v41942015
theorem v10485503 : checked 23 10485503 = true := join 23 10485503 (by decide +kernel) v20971006 v20971007
theorem v5242751 : checked 22 5242751 = true := join 22 5242751 (by decide +kernel) v10485502 v10485503
theorem v2621375 : checked 21 2621375 = true := join 21 2621375 (by decide +kernel) v5242750 v5242751
theorem v1310687 : checked 20 1310687 = true := join 20 1310687 (by decide +kernel) v2621374 v2621375
theorem v655343 : checked 19 655343 = true := join 19 655343 (by decide +kernel) v1310686 v1310687
theorem v327671 : checked 18 327671 = true := join 18 327671 (by decide +kernel) v655342 v655343
theorem v163835 : checked 17 163835 = true := join 17 163835 (by decide +kernel) v327670 v327671
theorem v81917 : checked 16 81917 = true := join 16 81917 (by decide +kernel) v163834 v163835
theorem v40958 : checked 15 40958 = true := join 15 40958 (by decide +kernel) v81916 v81917
theorem v163836 : checked 17 163836 = true := by decide +kernel
theorem v327674 : checked 18 327674 = true := by decide +kernel
theorem v655350 : checked 19 655350 = true := by decide +kernel
theorem v1310702 : checked 20 1310702 = true := by decide +kernel
theorem v2621406 : checked 21 2621406 = true := by decide +kernel
theorem v5242814 : checked 22 5242814 = true := by decide +kernel
theorem v10485630 : checked 23 10485630 = true := by decide +kernel
theorem v20971262 : checked 24 20971262 = true := by decide +kernel
theorem v41942526 : checked 25 41942526 = true := by decide +kernel
theorem v83885054 : checked 26 83885054 = true := by decide +kernel
theorem v83885055 : checked 26 83885055 = true := by decide +kernel
theorem v41942527 : checked 25 41942527 = true := join 25 41942527 (by decide +kernel) v83885054 v83885055
theorem v20971263 : checked 24 20971263 = true := join 24 20971263 (by decide +kernel) v41942526 v41942527
theorem v10485631 : checked 23 10485631 = true := join 23 10485631 (by decide +kernel) v20971262 v20971263
theorem v5242815 : checked 22 5242815 = true := join 22 5242815 (by decide +kernel) v10485630 v10485631
theorem v2621407 : checked 21 2621407 = true := join 21 2621407 (by decide +kernel) v5242814 v5242815
theorem v1310703 : checked 20 1310703 = true := join 20 1310703 (by decide +kernel) v2621406 v2621407
theorem v655351 : checked 19 655351 = true := join 19 655351 (by decide +kernel) v1310702 v1310703
theorem v327675 : checked 18 327675 = true := join 18 327675 (by decide +kernel) v655350 v655351
theorem v163837 : checked 17 163837 = true := join 17 163837 (by decide +kernel) v327674 v327675
theorem v81918 : checked 16 81918 = true := join 16 81918 (by decide +kernel) v163836 v163837
theorem v327676 : checked 18 327676 = true := by decide +kernel
theorem v655354 : checked 19 655354 = true := by decide +kernel
theorem v1310710 : checked 20 1310710 = true := by decide +kernel
theorem v2621422 : checked 21 2621422 = true := by decide +kernel
theorem v5242846 : checked 22 5242846 = true := by decide +kernel
theorem v10485694 : checked 23 10485694 = true := by decide +kernel
theorem v20971390 : checked 24 20971390 = true := by decide +kernel
theorem v41942782 : checked 25 41942782 = true := by decide +kernel
theorem v83885566 : checked 26 83885566 = true := by decide +kernel
theorem v167771134 : checked 27 167771134 = true := by decide +kernel
theorem v335542270 : checked 28 335542270 = true := by decide +kernel
theorem v671084542 : checked 29 671084542 = true := by decide +kernel
theorem v671084543 : checked 29 671084543 = true := by decide +kernel
theorem v335542271 : checked 28 335542271 = true := join 28 335542271 (by decide +kernel) v671084542 v671084543
theorem v167771135 : checked 27 167771135 = true := join 27 167771135 (by decide +kernel) v335542270 v335542271
theorem v83885567 : checked 26 83885567 = true := join 26 83885567 (by decide +kernel) v167771134 v167771135
theorem v41942783 : checked 25 41942783 = true := join 25 41942783 (by decide +kernel) v83885566 v83885567
theorem v20971391 : checked 24 20971391 = true := join 24 20971391 (by decide +kernel) v41942782 v41942783
theorem v10485695 : checked 23 10485695 = true := join 23 10485695 (by decide +kernel) v20971390 v20971391
theorem v5242847 : checked 22 5242847 = true := join 22 5242847 (by decide +kernel) v10485694 v10485695
theorem v2621423 : checked 21 2621423 = true := join 21 2621423 (by decide +kernel) v5242846 v5242847
theorem v1310711 : checked 20 1310711 = true := join 20 1310711 (by decide +kernel) v2621422 v2621423
theorem v655355 : checked 19 655355 = true := join 19 655355 (by decide +kernel) v1310710 v1310711
theorem v327677 : checked 18 327677 = true := join 18 327677 (by decide +kernel) v655354 v655355
theorem v163838 : checked 17 163838 = true := join 17 163838 (by decide +kernel) v327676 v327677
theorem v655356 : checked 19 655356 = true := by decide +kernel
theorem v1310714 : checked 20 1310714 = true := by decide +kernel
theorem v2621430 : checked 21 2621430 = true := by decide +kernel
theorem v5242862 : checked 22 5242862 = true := by decide +kernel
theorem v10485726 : checked 23 10485726 = true := by decide +kernel
theorem v20971454 : checked 24 20971454 = true := by decide +kernel
theorem v20971455 : checked 24 20971455 = true := by decide +kernel
theorem v10485727 : checked 23 10485727 = true := join 23 10485727 (by decide +kernel) v20971454 v20971455
theorem v5242863 : checked 22 5242863 = true := join 22 5242863 (by decide +kernel) v10485726 v10485727
theorem v2621431 : checked 21 2621431 = true := join 21 2621431 (by decide +kernel) v5242862 v5242863
theorem v1310715 : checked 20 1310715 = true := join 20 1310715 (by decide +kernel) v2621430 v2621431
theorem v655357 : checked 19 655357 = true := join 19 655357 (by decide +kernel) v1310714 v1310715
theorem v327678 : checked 18 327678 = true := join 18 327678 (by decide +kernel) v655356 v655357
theorem v1310716 : checked 20 1310716 = true := by decide +kernel
theorem v2621434 : checked 21 2621434 = true := by decide +kernel
theorem v5242870 : checked 22 5242870 = true := by decide +kernel
theorem v10485742 : checked 23 10485742 = true := by decide +kernel
theorem v20971486 : checked 24 20971486 = true := by decide +kernel
theorem v41942974 : checked 25 41942974 = true := by decide +kernel
theorem v83885950 : checked 26 83885950 = true := by decide +kernel
theorem v83885951 : checked 26 83885951 = true := by decide +kernel
theorem v41942975 : checked 25 41942975 = true := join 25 41942975 (by decide +kernel) v83885950 v83885951
theorem v20971487 : checked 24 20971487 = true := join 24 20971487 (by decide +kernel) v41942974 v41942975
theorem v10485743 : checked 23 10485743 = true := join 23 10485743 (by decide +kernel) v20971486 v20971487
theorem v5242871 : checked 22 5242871 = true := join 22 5242871 (by decide +kernel) v10485742 v10485743
theorem v2621435 : checked 21 2621435 = true := join 21 2621435 (by decide +kernel) v5242870 v5242871
theorem v1310717 : checked 20 1310717 = true := join 20 1310717 (by decide +kernel) v2621434 v2621435
theorem v655358 : checked 19 655358 = true := join 19 655358 (by decide +kernel) v1310716 v1310717
theorem v2621436 : checked 21 2621436 = true := by decide +kernel
theorem v5242874 : checked 22 5242874 = true := by decide +kernel
theorem v10485750 : checked 23 10485750 = true := by decide +kernel
theorem v20971502 : checked 24 20971502 = true := by decide +kernel
theorem v41943006 : checked 25 41943006 = true := by decide +kernel
theorem v83886014 : checked 26 83886014 = true := by decide +kernel
theorem v167772030 : checked 27 167772030 = true := by decide +kernel
theorem v167772031 : checked 27 167772031 = true := by decide +kernel
theorem v83886015 : checked 26 83886015 = true := join 26 83886015 (by decide +kernel) v167772030 v167772031
theorem v41943007 : checked 25 41943007 = true := join 25 41943007 (by decide +kernel) v83886014 v83886015
theorem v20971503 : checked 24 20971503 = true := join 24 20971503 (by decide +kernel) v41943006 v41943007
theorem v10485751 : checked 23 10485751 = true := join 23 10485751 (by decide +kernel) v20971502 v20971503
theorem v5242875 : checked 22 5242875 = true := join 22 5242875 (by decide +kernel) v10485750 v10485751
theorem v2621437 : checked 21 2621437 = true := join 21 2621437 (by decide +kernel) v5242874 v5242875
theorem v1310718 : checked 20 1310718 = true := join 20 1310718 (by decide +kernel) v2621436 v2621437
theorem v5242876 : checked 22 5242876 = true := by decide +kernel
theorem v10485754 : checked 23 10485754 = true := by decide +kernel
theorem v20971510 : checked 24 20971510 = true := by decide +kernel
theorem v41943022 : checked 25 41943022 = true := by decide +kernel
theorem v41943023 : checked 25 41943023 = true := by decide +kernel
theorem v20971511 : checked 24 20971511 = true := join 24 20971511 (by decide +kernel) v41943022 v41943023
theorem v10485755 : checked 23 10485755 = true := join 23 10485755 (by decide +kernel) v20971510 v20971511
theorem v5242877 : checked 22 5242877 = true := join 22 5242877 (by decide +kernel) v10485754 v10485755
theorem v2621438 : checked 21 2621438 = true := join 21 2621438 (by decide +kernel) v5242876 v5242877
theorem v10485756 : checked 23 10485756 = true := by decide +kernel
theorem v20971514 : checked 24 20971514 = true := by decide +kernel
theorem v41943030 : checked 25 41943030 = true := by decide +kernel
theorem v83886062 : checked 26 83886062 = true := by decide +kernel
theorem v167772126 : checked 27 167772126 = true := by decide +kernel
theorem v335544254 : checked 28 335544254 = true := by decide +kernel
theorem v335544255 : checked 28 335544255 = true := by decide +kernel
theorem v167772127 : checked 27 167772127 = true := join 27 167772127 (by decide +kernel) v335544254 v335544255
theorem v83886063 : checked 26 83886063 = true := join 26 83886063 (by decide +kernel) v167772126 v167772127
theorem v41943031 : checked 25 41943031 = true := join 25 41943031 (by decide +kernel) v83886062 v83886063
theorem v20971515 : checked 24 20971515 = true := join 24 20971515 (by decide +kernel) v41943030 v41943031
theorem v10485757 : checked 23 10485757 = true := join 23 10485757 (by decide +kernel) v20971514 v20971515
theorem v5242878 : checked 22 5242878 = true := join 22 5242878 (by decide +kernel) v10485756 v10485757
theorem v20971516 : checked 24 20971516 = true := by decide +kernel
theorem v41943034 : checked 25 41943034 = true := by decide +kernel
theorem v83886070 : checked 26 83886070 = true := by decide +kernel
theorem v167772142 : checked 27 167772142 = true := by decide +kernel
theorem v335544286 : checked 28 335544286 = true := by decide +kernel
theorem v335544287 : checked 28 335544287 = true := by decide +kernel
theorem v167772143 : checked 27 167772143 = true := join 27 167772143 (by decide +kernel) v335544286 v335544287
theorem v83886071 : checked 26 83886071 = true := join 26 83886071 (by decide +kernel) v167772142 v167772143
theorem v41943035 : checked 25 41943035 = true := join 25 41943035 (by decide +kernel) v83886070 v83886071
theorem v20971517 : checked 24 20971517 = true := join 24 20971517 (by decide +kernel) v41943034 v41943035
theorem v10485758 : checked 23 10485758 = true := join 23 10485758 (by decide +kernel) v20971516 v20971517
theorem v41943036 : checked 25 41943036 = true := by decide +kernel
theorem v83886074 : checked 26 83886074 = true := by decide +kernel
theorem v167772150 : checked 27 167772150 = true := by decide +kernel
theorem v335544302 : checked 28 335544302 = true := by decide +kernel
theorem v671088606 : checked 29 671088606 = true := by decide +kernel
theorem v671088607 : checked 29 671088607 = true := by decide +kernel
theorem v335544303 : checked 28 335544303 = true := join 28 335544303 (by decide +kernel) v671088606 v671088607
theorem v167772151 : checked 27 167772151 = true := join 27 167772151 (by decide +kernel) v335544302 v335544303
theorem v83886075 : checked 26 83886075 = true := join 26 83886075 (by decide +kernel) v167772150 v167772151
theorem v41943037 : checked 25 41943037 = true := join 25 41943037 (by decide +kernel) v83886074 v83886075
theorem v20971518 : checked 24 20971518 = true := join 24 20971518 (by decide +kernel) v41943036 v41943037
theorem v83886076 : checked 26 83886076 = true := by decide +kernel
theorem v167772154 : checked 27 167772154 = true := by decide +kernel
theorem v167772155 : checked 27 167772155 = true := by decide +kernel
theorem v83886077 : checked 26 83886077 = true := join 26 83886077 (by decide +kernel) v167772154 v167772155
theorem v41943038 : checked 25 41943038 = true := join 25 41943038 (by decide +kernel) v83886076 v83886077
theorem v83886078 : checked 26 83886078 = true := by decide +kernel
theorem v167772158 : checked 27 167772158 = true := by decide +kernel
theorem v335544318 : checked 28 335544318 = true := by decide +kernel
theorem v671088638 : checked 29 671088638 = true := by decide +kernel
theorem v1342177278 : checked 30 1342177278 = true := by decide +kernel
theorem v2684354558 : checked 31 2684354558 = true := by decide +kernel
theorem v5368709118 : checked 32 5368709118 = true := by decide +kernel
theorem v10737418238 : checked 33 10737418238 = true := by decide +kernel
theorem v21474836478 : checked 34 21474836478 = true := by decide +kernel
theorem v42949672958 : checked 35 42949672958 = true := by decide +kernel
theorem v85899345918 : checked 36 85899345918 = true := by decide +kernel
theorem v171798691838 : checked 37 171798691838 = true := by decide +kernel
theorem v343597383678 : checked 38 343597383678 = true := by decide +kernel
theorem v687194767358 : checked 39 687194767358 = true := by decide +kernel
theorem v1374389534718 : checked 40 1374389534718 = true := by decide +kernel
theorem v2748779069438 : checked 41 2748779069438 = true := by decide +kernel
theorem v5497558138878 : checked 42 5497558138878 = true := by decide +kernel
theorem v10995116277758 : checked 43 10995116277758 = true := by decide +kernel
theorem v21990232555518 : checked 44 21990232555518 = true := by decide +kernel
theorem v43980465111038 : checked 45 43980465111038 = true := by decide +kernel
theorem v87960930222078 : checked 46 87960930222078 = true := by decide +kernel
theorem v175921860444158 : checked 47 175921860444158 = true := by decide +kernel
theorem v351843720888318 : checked 48 351843720888318 = true := by decide +kernel
theorem v351843720888319 : checked 48 351843720888319 = true := by decide +kernel
theorem v175921860444159 : checked 47 175921860444159 = true := join 47 175921860444159 (by decide +kernel) v351843720888318 v351843720888319
theorem v87960930222079 : checked 46 87960930222079 = true := join 46 87960930222079 (by decide +kernel) v175921860444158 v175921860444159
theorem v43980465111039 : checked 45 43980465111039 = true := join 45 43980465111039 (by decide +kernel) v87960930222078 v87960930222079
theorem v21990232555519 : checked 44 21990232555519 = true := join 44 21990232555519 (by decide +kernel) v43980465111038 v43980465111039
theorem v10995116277759 : checked 43 10995116277759 = true := join 43 10995116277759 (by decide +kernel) v21990232555518 v21990232555519
theorem v5497558138879 : checked 42 5497558138879 = true := join 42 5497558138879 (by decide +kernel) v10995116277758 v10995116277759
theorem v2748779069439 : checked 41 2748779069439 = true := join 41 2748779069439 (by decide +kernel) v5497558138878 v5497558138879
theorem v1374389534719 : checked 40 1374389534719 = true := join 40 1374389534719 (by decide +kernel) v2748779069438 v2748779069439
theorem v687194767359 : checked 39 687194767359 = true := join 39 687194767359 (by decide +kernel) v1374389534718 v1374389534719
theorem v343597383679 : checked 38 343597383679 = true := join 38 343597383679 (by decide +kernel) v687194767358 v687194767359
theorem v171798691839 : checked 37 171798691839 = true := join 37 171798691839 (by decide +kernel) v343597383678 v343597383679
theorem v85899345919 : checked 36 85899345919 = true := join 36 85899345919 (by decide +kernel) v171798691838 v171798691839
theorem v42949672959 : checked 35 42949672959 = true := join 35 42949672959 (by decide +kernel) v85899345918 v85899345919
theorem v21474836479 : checked 34 21474836479 = true := join 34 21474836479 (by decide +kernel) v42949672958 v42949672959
theorem v10737418239 : checked 33 10737418239 = true := join 33 10737418239 (by decide +kernel) v21474836478 v21474836479
theorem v5368709119 : checked 32 5368709119 = true := join 32 5368709119 (by decide +kernel) v10737418238 v10737418239
theorem v2684354559 : checked 31 2684354559 = true := join 31 2684354559 (by decide +kernel) v5368709118 v5368709119
theorem v1342177279 : checked 30 1342177279 = true := join 30 1342177279 (by decide +kernel) v2684354558 v2684354559
theorem v671088639 : checked 29 671088639 = true := join 29 671088639 (by decide +kernel) v1342177278 v1342177279
theorem v335544319 : checked 28 335544319 = true := join 28 335544319 (by decide +kernel) v671088638 v671088639
theorem v167772159 : checked 27 167772159 = true := join 27 167772159 (by decide +kernel) v335544318 v335544319
theorem v83886079 : checked 26 83886079 = true := join 26 83886079 (by decide +kernel) v167772158 v167772159
theorem v41943039 : checked 25 41943039 = true := join 25 41943039 (by decide +kernel) v83886078 v83886079
theorem v20971519 : checked 24 20971519 = true := join 24 20971519 (by decide +kernel) v41943038 v41943039
theorem v10485759 : checked 23 10485759 = true := join 23 10485759 (by decide +kernel) v20971518 v20971519
theorem v5242879 : checked 22 5242879 = true := join 22 5242879 (by decide +kernel) v10485758 v10485759
theorem v2621439 : checked 21 2621439 = true := join 21 2621439 (by decide +kernel) v5242878 v5242879
theorem v1310719 : checked 20 1310719 = true := join 20 1310719 (by decide +kernel) v2621438 v2621439
theorem v655359 : checked 19 655359 = true := join 19 655359 (by decide +kernel) v1310718 v1310719
theorem v327679 : checked 18 327679 = true := join 18 327679 (by decide +kernel) v655358 v655359
theorem v163839 : checked 17 163839 = true := join 17 163839 (by decide +kernel) v327678 v327679
theorem v81919 : checked 16 81919 = true := join 16 81919 (by decide +kernel) v163838 v163839
theorem v40959 : checked 15 40959 = true := join 15 40959 (by decide +kernel) v81918 v81919
theorem v20479 : checked 14 20479 = true := join 14 20479 (by decide +kernel) v40958 v40959
theorem v40 : checked 5 40 = true := by decide +kernel
theorem v82 : checked 6 82 = true := by decide +kernel
theorem v332 : checked 8 332 = true := by decide +kernel
theorem v666 : checked 9 666 = true := by decide +kernel
theorem v1334 : checked 10 1334 = true := by decide +kernel
theorem v2670 : checked 11 2670 = true := by decide +kernel
theorem v5342 : checked 12 5342 = true := by decide +kernel
theorem v5343 : checked 12 5343 = true := by decide +kernel
theorem v2671 : checked 11 2671 = true := join 11 2671 (by decide +kernel) v5342 v5343
theorem v1335 : checked 10 1335 = true := join 10 1335 (by decide +kernel) v2670 v2671
theorem v667 : checked 9 667 = true := join 9 667 (by decide +kernel) v1334 v1335
theorem v333 : checked 8 333 = true := join 8 333 (by decide +kernel) v666 v667
theorem v166 : checked 7 166 = true := join 7 166 (by decide +kernel) v332 v333
theorem v334 : checked 8 334 = true := by decide +kernel
theorem v670 : checked 9 670 = true := by decide +kernel
theorem v1342 : checked 10 1342 = true := by decide +kernel
theorem v2686 : checked 11 2686 = true := by decide +kernel
theorem v5374 : checked 12 5374 = true := by decide +kernel
theorem v10750 : checked 13 10750 = true := by decide +kernel
theorem v21502 : checked 14 21502 = true := by decide +kernel
theorem v43006 : checked 15 43006 = true := by decide +kernel
theorem v86014 : checked 16 86014 = true := by decide +kernel
theorem v172030 : checked 17 172030 = true := by decide +kernel
theorem v344062 : checked 18 344062 = true := by decide +kernel
theorem v688126 : checked 19 688126 = true := by decide +kernel
theorem v1376254 : checked 20 1376254 = true := by decide +kernel
theorem v2752510 : checked 21 2752510 = true := by decide +kernel
theorem v5505022 : checked 22 5505022 = true := by decide +kernel
theorem v11010046 : checked 23 11010046 = true := by decide +kernel
theorem v22020094 : checked 24 22020094 = true := by decide +kernel
theorem v44040190 : checked 25 44040190 = true := by decide +kernel
theorem v88080382 : checked 26 88080382 = true := by decide +kernel
theorem v176160766 : checked 27 176160766 = true := by decide +kernel
theorem v352321534 : checked 28 352321534 = true := by decide +kernel
theorem v704643070 : checked 29 704643070 = true := by decide +kernel
theorem v1409286142 : checked 30 1409286142 = true := by decide +kernel
theorem v2818572286 : checked 31 2818572286 = true := by decide +kernel
theorem v5637144574 : checked 32 5637144574 = true := by decide +kernel
theorem v5637144575 : checked 32 5637144575 = true := by decide +kernel
theorem v2818572287 : checked 31 2818572287 = true := join 31 2818572287 (by decide +kernel) v5637144574 v5637144575
theorem v1409286143 : checked 30 1409286143 = true := join 30 1409286143 (by decide +kernel) v2818572286 v2818572287
theorem v704643071 : checked 29 704643071 = true := join 29 704643071 (by decide +kernel) v1409286142 v1409286143
theorem v352321535 : checked 28 352321535 = true := join 28 352321535 (by decide +kernel) v704643070 v704643071
theorem v176160767 : checked 27 176160767 = true := join 27 176160767 (by decide +kernel) v352321534 v352321535
theorem v88080383 : checked 26 88080383 = true := join 26 88080383 (by decide +kernel) v176160766 v176160767
theorem v44040191 : checked 25 44040191 = true := join 25 44040191 (by decide +kernel) v88080382 v88080383
theorem v22020095 : checked 24 22020095 = true := join 24 22020095 (by decide +kernel) v44040190 v44040191
theorem v11010047 : checked 23 11010047 = true := join 23 11010047 (by decide +kernel) v22020094 v22020095
theorem v5505023 : checked 22 5505023 = true := join 22 5505023 (by decide +kernel) v11010046 v11010047
theorem v2752511 : checked 21 2752511 = true := join 21 2752511 (by decide +kernel) v5505022 v5505023
theorem v1376255 : checked 20 1376255 = true := join 20 1376255 (by decide +kernel) v2752510 v2752511
theorem v688127 : checked 19 688127 = true := join 19 688127 (by decide +kernel) v1376254 v1376255
theorem v344063 : checked 18 344063 = true := join 18 344063 (by decide +kernel) v688126 v688127
theorem v172031 : checked 17 172031 = true := join 17 172031 (by decide +kernel) v344062 v344063
theorem v86015 : checked 16 86015 = true := join 16 86015 (by decide +kernel) v172030 v172031
theorem v43007 : checked 15 43007 = true := join 15 43007 (by decide +kernel) v86014 v86015
theorem v21503 : checked 14 21503 = true := join 14 21503 (by decide +kernel) v43006 v43007
theorem v10751 : checked 13 10751 = true := join 13 10751 (by decide +kernel) v21502 v21503
theorem v5375 : checked 12 5375 = true := join 12 5375 (by decide +kernel) v10750 v10751
theorem v2687 : checked 11 2687 = true := join 11 2687 (by decide +kernel) v5374 v5375
theorem v1343 : checked 10 1343 = true := join 10 1343 (by decide +kernel) v2686 v2687
theorem v671 : checked 9 671 = true := join 9 671 (by decide +kernel) v1342 v1343
theorem v335 : checked 8 335 = true := join 8 335 (by decide +kernel) v670 v671
theorem v167 : checked 7 167 = true := join 7 167 (by decide +kernel) v334 v335
theorem v83 : checked 6 83 = true := join 6 83 (by decide +kernel) v166 v167
theorem v41 : checked 5 41 = true := join 5 41 (by decide +kernel) v82 v83
theorem v20 : checked 4 20 = true := join 4 20 (by decide +kernel) v40 v41

end Erdos789
