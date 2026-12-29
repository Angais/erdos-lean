import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v112 : checked 6 112 = true := by decide +kernel
theorem v226 : checked 7 226 = true := by decide +kernel
theorem v454 : checked 8 454 = true := by decide +kernel
theorem v910 : checked 9 910 = true := by decide +kernel
theorem v1822 : checked 10 1822 = true := by decide +kernel
theorem v3646 : checked 11 3646 = true := by decide +kernel
theorem v7294 : checked 12 7294 = true := by decide +kernel
theorem v14590 : checked 13 14590 = true := by decide +kernel
theorem v29182 : checked 14 29182 = true := by decide +kernel
theorem v58366 : checked 15 58366 = true := by decide +kernel
theorem v116734 : checked 16 116734 = true := by decide +kernel
theorem v233470 : checked 17 233470 = true := by decide +kernel
theorem v466942 : checked 18 466942 = true := by decide +kernel
theorem v933886 : checked 19 933886 = true := by decide +kernel
theorem v1867774 : checked 20 1867774 = true := by decide +kernel
theorem v3735550 : checked 21 3735550 = true := by decide +kernel
theorem v7471102 : checked 22 7471102 = true := by decide +kernel
theorem v14942206 : checked 23 14942206 = true := by decide +kernel
theorem v29884414 : checked 24 29884414 = true := by decide +kernel
theorem v59768830 : checked 25 59768830 = true := by decide +kernel
theorem v119537662 : checked 26 119537662 = true := by decide +kernel
theorem v239075326 : checked 27 239075326 = true := by decide +kernel
theorem v478150654 : checked 28 478150654 = true := by decide +kernel
theorem v478150655 : checked 28 478150655 = true := by decide +kernel
theorem v239075327 : checked 27 239075327 = true := join 27 239075327 (by decide +kernel) v478150654 v478150655
theorem v119537663 : checked 26 119537663 = true := join 26 119537663 (by decide +kernel) v239075326 v239075327
theorem v59768831 : checked 25 59768831 = true := join 25 59768831 (by decide +kernel) v119537662 v119537663
theorem v29884415 : checked 24 29884415 = true := join 24 29884415 (by decide +kernel) v59768830 v59768831
theorem v14942207 : checked 23 14942207 = true := join 23 14942207 (by decide +kernel) v29884414 v29884415
theorem v7471103 : checked 22 7471103 = true := join 22 7471103 (by decide +kernel) v14942206 v14942207
theorem v3735551 : checked 21 3735551 = true := join 21 3735551 (by decide +kernel) v7471102 v7471103
theorem v1867775 : checked 20 1867775 = true := join 20 1867775 (by decide +kernel) v3735550 v3735551
theorem v933887 : checked 19 933887 = true := join 19 933887 (by decide +kernel) v1867774 v1867775
theorem v466943 : checked 18 466943 = true := join 18 466943 (by decide +kernel) v933886 v933887
theorem v233471 : checked 17 233471 = true := join 17 233471 (by decide +kernel) v466942 v466943
theorem v116735 : checked 16 116735 = true := join 16 116735 (by decide +kernel) v233470 v233471
theorem v58367 : checked 15 58367 = true := join 15 58367 (by decide +kernel) v116734 v116735
theorem v29183 : checked 14 29183 = true := join 14 29183 (by decide +kernel) v58366 v58367
theorem v14591 : checked 13 14591 = true := join 13 14591 (by decide +kernel) v29182 v29183
theorem v7295 : checked 12 7295 = true := join 12 7295 (by decide +kernel) v14590 v14591
theorem v3647 : checked 11 3647 = true := join 11 3647 (by decide +kernel) v7294 v7295
theorem v1823 : checked 10 1823 = true := join 10 1823 (by decide +kernel) v3646 v3647
theorem v911 : checked 9 911 = true := join 9 911 (by decide +kernel) v1822 v1823
theorem v455 : checked 8 455 = true := join 8 455 (by decide +kernel) v910 v911
theorem v227 : checked 7 227 = true := join 7 227 (by decide +kernel) v454 v455
theorem v113 : checked 6 113 = true := join 6 113 (by decide +kernel) v226 v227
theorem v56 : checked 5 56 = true := join 5 56 (by decide +kernel) v112 v113
theorem v228 : checked 7 228 = true := by decide +kernel
theorem v458 : checked 8 458 = true := by decide +kernel
theorem v918 : checked 9 918 = true := by decide +kernel
theorem v1838 : checked 10 1838 = true := by decide +kernel
theorem v3678 : checked 11 3678 = true := by decide +kernel
theorem v7358 : checked 12 7358 = true := by decide +kernel
theorem v14718 : checked 13 14718 = true := by decide +kernel
theorem v29438 : checked 14 29438 = true := by decide +kernel
theorem v58878 : checked 15 58878 = true := by decide +kernel
theorem v117758 : checked 16 117758 = true := by decide +kernel
theorem v235518 : checked 17 235518 = true := by decide +kernel
theorem v471038 : checked 18 471038 = true := by decide +kernel
theorem v942078 : checked 19 942078 = true := by decide +kernel
theorem v1884158 : checked 20 1884158 = true := by decide +kernel
theorem v3768318 : checked 21 3768318 = true := by decide +kernel
theorem v7536638 : checked 22 7536638 = true := by decide +kernel
theorem v15073278 : checked 23 15073278 = true := by decide +kernel
theorem v30146558 : checked 24 30146558 = true := by decide +kernel
theorem v60293118 : checked 25 60293118 = true := by decide +kernel
theorem v60293119 : checked 25 60293119 = true := by decide +kernel
theorem v30146559 : checked 24 30146559 = true := join 24 30146559 (by decide +kernel) v60293118 v60293119
theorem v15073279 : checked 23 15073279 = true := join 23 15073279 (by decide +kernel) v30146558 v30146559
theorem v7536639 : checked 22 7536639 = true := join 22 7536639 (by decide +kernel) v15073278 v15073279
theorem v3768319 : checked 21 3768319 = true := join 21 3768319 (by decide +kernel) v7536638 v7536639
theorem v1884159 : checked 20 1884159 = true := join 20 1884159 (by decide +kernel) v3768318 v3768319
theorem v942079 : checked 19 942079 = true := join 19 942079 (by decide +kernel) v1884158 v1884159
theorem v471039 : checked 18 471039 = true := join 18 471039 (by decide +kernel) v942078 v942079
theorem v235519 : checked 17 235519 = true := join 17 235519 (by decide +kernel) v471038 v471039
theorem v117759 : checked 16 117759 = true := join 16 117759 (by decide +kernel) v235518 v235519
theorem v58879 : checked 15 58879 = true := join 15 58879 (by decide +kernel) v117758 v117759
theorem v29439 : checked 14 29439 = true := join 14 29439 (by decide +kernel) v58878 v58879
theorem v14719 : checked 13 14719 = true := join 13 14719 (by decide +kernel) v29438 v29439
theorem v7359 : checked 12 7359 = true := join 12 7359 (by decide +kernel) v14718 v14719
theorem v3679 : checked 11 3679 = true := join 11 3679 (by decide +kernel) v7358 v7359
theorem v1839 : checked 10 1839 = true := join 10 1839 (by decide +kernel) v3678 v3679
theorem v919 : checked 9 919 = true := join 9 919 (by decide +kernel) v1838 v1839
theorem v459 : checked 8 459 = true := join 8 459 (by decide +kernel) v918 v919
theorem v229 : checked 7 229 = true := join 7 229 (by decide +kernel) v458 v459
theorem v114 : checked 6 114 = true := join 6 114 (by decide +kernel) v228 v229
theorem v460 : checked 8 460 = true := by decide +kernel
theorem v922 : checked 9 922 = true := by decide +kernel
theorem v1846 : checked 10 1846 = true := by decide +kernel
theorem v3694 : checked 11 3694 = true := by decide +kernel
theorem v7390 : checked 12 7390 = true := by decide +kernel
theorem v14782 : checked 13 14782 = true := by decide +kernel
theorem v29566 : checked 14 29566 = true := by decide +kernel
theorem v59134 : checked 15 59134 = true := by decide +kernel
theorem v118270 : checked 16 118270 = true := by decide +kernel
theorem v236542 : checked 17 236542 = true := by decide +kernel
theorem v473086 : checked 18 473086 = true := by decide +kernel
theorem v946174 : checked 19 946174 = true := by decide +kernel
theorem v1892350 : checked 20 1892350 = true := by decide +kernel
theorem v3784702 : checked 21 3784702 = true := by decide +kernel
theorem v7569406 : checked 22 7569406 = true := by decide +kernel
theorem v15138814 : checked 23 15138814 = true := by decide +kernel
theorem v30277630 : checked 24 30277630 = true := by decide +kernel
theorem v60555262 : checked 25 60555262 = true := by decide +kernel
theorem v121110526 : checked 26 121110526 = true := by decide +kernel
theorem v242221054 : checked 27 242221054 = true := by decide +kernel
theorem v242221055 : checked 27 242221055 = true := by decide +kernel
theorem v121110527 : checked 26 121110527 = true := join 26 121110527 (by decide +kernel) v242221054 v242221055
theorem v60555263 : checked 25 60555263 = true := join 25 60555263 (by decide +kernel) v121110526 v121110527
theorem v30277631 : checked 24 30277631 = true := join 24 30277631 (by decide +kernel) v60555262 v60555263
theorem v15138815 : checked 23 15138815 = true := join 23 15138815 (by decide +kernel) v30277630 v30277631
theorem v7569407 : checked 22 7569407 = true := join 22 7569407 (by decide +kernel) v15138814 v15138815
theorem v3784703 : checked 21 3784703 = true := join 21 3784703 (by decide +kernel) v7569406 v7569407
theorem v1892351 : checked 20 1892351 = true := join 20 1892351 (by decide +kernel) v3784702 v3784703
theorem v946175 : checked 19 946175 = true := join 19 946175 (by decide +kernel) v1892350 v1892351
theorem v473087 : checked 18 473087 = true := join 18 473087 (by decide +kernel) v946174 v946175
theorem v236543 : checked 17 236543 = true := join 17 236543 (by decide +kernel) v473086 v473087
theorem v118271 : checked 16 118271 = true := join 16 118271 (by decide +kernel) v236542 v236543
theorem v59135 : checked 15 59135 = true := join 15 59135 (by decide +kernel) v118270 v118271
theorem v29567 : checked 14 29567 = true := join 14 29567 (by decide +kernel) v59134 v59135
theorem v14783 : checked 13 14783 = true := join 13 14783 (by decide +kernel) v29566 v29567
theorem v7391 : checked 12 7391 = true := join 12 7391 (by decide +kernel) v14782 v14783
theorem v3695 : checked 11 3695 = true := join 11 3695 (by decide +kernel) v7390 v7391
theorem v1847 : checked 10 1847 = true := join 10 1847 (by decide +kernel) v3694 v3695
theorem v923 : checked 9 923 = true := join 9 923 (by decide +kernel) v1846 v1847
theorem v461 : checked 8 461 = true := join 8 461 (by decide +kernel) v922 v923
theorem v230 : checked 7 230 = true := join 7 230 (by decide +kernel) v460 v461
theorem v924 : checked 9 924 = true := by decide +kernel
theorem v1850 : checked 10 1850 = true := by decide +kernel
theorem v3702 : checked 11 3702 = true := by decide +kernel
theorem v7406 : checked 12 7406 = true := by decide +kernel
theorem v14814 : checked 13 14814 = true := by decide +kernel
theorem v29630 : checked 14 29630 = true := by decide +kernel
theorem v59262 : checked 15 59262 = true := by decide +kernel
theorem v118526 : checked 16 118526 = true := by decide +kernel
theorem v237054 : checked 17 237054 = true := by decide +kernel
theorem v474110 : checked 18 474110 = true := by decide +kernel
theorem v948222 : checked 19 948222 = true := by decide +kernel
theorem v1896446 : checked 20 1896446 = true := by decide +kernel
theorem v3792894 : checked 21 3792894 = true := by decide +kernel
theorem v7585790 : checked 22 7585790 = true := by decide +kernel
theorem v15171582 : checked 23 15171582 = true := by decide +kernel
theorem v30343166 : checked 24 30343166 = true := by decide +kernel
theorem v60686334 : checked 25 60686334 = true := by decide +kernel
theorem v60686335 : checked 25 60686335 = true := by decide +kernel
theorem v30343167 : checked 24 30343167 = true := join 24 30343167 (by decide +kernel) v60686334 v60686335
theorem v15171583 : checked 23 15171583 = true := join 23 15171583 (by decide +kernel) v30343166 v30343167
theorem v7585791 : checked 22 7585791 = true := join 22 7585791 (by decide +kernel) v15171582 v15171583
theorem v3792895 : checked 21 3792895 = true := join 21 3792895 (by decide +kernel) v7585790 v7585791
theorem v1896447 : checked 20 1896447 = true := join 20 1896447 (by decide +kernel) v3792894 v3792895
theorem v948223 : checked 19 948223 = true := join 19 948223 (by decide +kernel) v1896446 v1896447
theorem v474111 : checked 18 474111 = true := join 18 474111 (by decide +kernel) v948222 v948223
theorem v237055 : checked 17 237055 = true := join 17 237055 (by decide +kernel) v474110 v474111
theorem v118527 : checked 16 118527 = true := join 16 118527 (by decide +kernel) v237054 v237055
theorem v59263 : checked 15 59263 = true := join 15 59263 (by decide +kernel) v118526 v118527
theorem v29631 : checked 14 29631 = true := join 14 29631 (by decide +kernel) v59262 v59263
theorem v14815 : checked 13 14815 = true := join 13 14815 (by decide +kernel) v29630 v29631
theorem v7407 : checked 12 7407 = true := join 12 7407 (by decide +kernel) v14814 v14815
theorem v3703 : checked 11 3703 = true := join 11 3703 (by decide +kernel) v7406 v7407
theorem v1851 : checked 10 1851 = true := join 10 1851 (by decide +kernel) v3702 v3703
theorem v925 : checked 9 925 = true := join 9 925 (by decide +kernel) v1850 v1851
theorem v462 : checked 8 462 = true := join 8 462 (by decide +kernel) v924 v925
theorem v1852 : checked 10 1852 = true := by decide +kernel
theorem v3706 : checked 11 3706 = true := by decide +kernel
theorem v7414 : checked 12 7414 = true := by decide +kernel
theorem v14830 : checked 13 14830 = true := by decide +kernel
theorem v29662 : checked 14 29662 = true := by decide +kernel
theorem v59326 : checked 15 59326 = true := by decide +kernel
theorem v118654 : checked 16 118654 = true := by decide +kernel
theorem v237310 : checked 17 237310 = true := by decide +kernel
theorem v474622 : checked 18 474622 = true := by decide +kernel
theorem v949246 : checked 19 949246 = true := by decide +kernel
theorem v1898494 : checked 20 1898494 = true := by decide +kernel
theorem v3796990 : checked 21 3796990 = true := by decide +kernel
theorem v7593982 : checked 22 7593982 = true := by decide +kernel
theorem v15187966 : checked 23 15187966 = true := by decide +kernel
theorem v30375934 : checked 24 30375934 = true := by decide +kernel
theorem v60751870 : checked 25 60751870 = true := by decide +kernel
theorem v60751871 : checked 25 60751871 = true := by decide +kernel
theorem v30375935 : checked 24 30375935 = true := join 24 30375935 (by decide +kernel) v60751870 v60751871
theorem v15187967 : checked 23 15187967 = true := join 23 15187967 (by decide +kernel) v30375934 v30375935
theorem v7593983 : checked 22 7593983 = true := join 22 7593983 (by decide +kernel) v15187966 v15187967
theorem v3796991 : checked 21 3796991 = true := join 21 3796991 (by decide +kernel) v7593982 v7593983
theorem v1898495 : checked 20 1898495 = true := join 20 1898495 (by decide +kernel) v3796990 v3796991
theorem v949247 : checked 19 949247 = true := join 19 949247 (by decide +kernel) v1898494 v1898495
theorem v474623 : checked 18 474623 = true := join 18 474623 (by decide +kernel) v949246 v949247
theorem v237311 : checked 17 237311 = true := join 17 237311 (by decide +kernel) v474622 v474623
theorem v118655 : checked 16 118655 = true := join 16 118655 (by decide +kernel) v237310 v237311
theorem v59327 : checked 15 59327 = true := join 15 59327 (by decide +kernel) v118654 v118655
theorem v29663 : checked 14 29663 = true := join 14 29663 (by decide +kernel) v59326 v59327
theorem v14831 : checked 13 14831 = true := join 13 14831 (by decide +kernel) v29662 v29663
theorem v7415 : checked 12 7415 = true := join 12 7415 (by decide +kernel) v14830 v14831
theorem v3707 : checked 11 3707 = true := join 11 3707 (by decide +kernel) v7414 v7415
theorem v1853 : checked 10 1853 = true := join 10 1853 (by decide +kernel) v3706 v3707
theorem v926 : checked 9 926 = true := join 9 926 (by decide +kernel) v1852 v1853
theorem v3708 : checked 11 3708 = true := by decide +kernel
theorem v7418 : checked 12 7418 = true := by decide +kernel
theorem v14838 : checked 13 14838 = true := by decide +kernel
theorem v29678 : checked 14 29678 = true := by decide +kernel
theorem v59358 : checked 15 59358 = true := by decide +kernel
theorem v118718 : checked 16 118718 = true := by decide +kernel
theorem v237438 : checked 17 237438 = true := by decide +kernel
theorem v474878 : checked 18 474878 = true := by decide +kernel
theorem v949758 : checked 19 949758 = true := by decide +kernel
theorem v1899518 : checked 20 1899518 = true := by decide +kernel
theorem v3799038 : checked 21 3799038 = true := by decide +kernel
theorem v7598078 : checked 22 7598078 = true := by decide +kernel
theorem v15196158 : checked 23 15196158 = true := by decide +kernel
theorem v30392318 : checked 24 30392318 = true := by decide +kernel
theorem v60784638 : checked 25 60784638 = true := by decide +kernel
theorem v121569278 : checked 26 121569278 = true := by decide +kernel
theorem v121569279 : checked 26 121569279 = true := by decide +kernel
theorem v60784639 : checked 25 60784639 = true := join 25 60784639 (by decide +kernel) v121569278 v121569279
theorem v30392319 : checked 24 30392319 = true := join 24 30392319 (by decide +kernel) v60784638 v60784639
theorem v15196159 : checked 23 15196159 = true := join 23 15196159 (by decide +kernel) v30392318 v30392319
theorem v7598079 : checked 22 7598079 = true := join 22 7598079 (by decide +kernel) v15196158 v15196159
theorem v3799039 : checked 21 3799039 = true := join 21 3799039 (by decide +kernel) v7598078 v7598079
theorem v1899519 : checked 20 1899519 = true := join 20 1899519 (by decide +kernel) v3799038 v3799039
theorem v949759 : checked 19 949759 = true := join 19 949759 (by decide +kernel) v1899518 v1899519
theorem v474879 : checked 18 474879 = true := join 18 474879 (by decide +kernel) v949758 v949759
theorem v237439 : checked 17 237439 = true := join 17 237439 (by decide +kernel) v474878 v474879
theorem v118719 : checked 16 118719 = true := join 16 118719 (by decide +kernel) v237438 v237439
theorem v59359 : checked 15 59359 = true := join 15 59359 (by decide +kernel) v118718 v118719
theorem v29679 : checked 14 29679 = true := join 14 29679 (by decide +kernel) v59358 v59359
theorem v14839 : checked 13 14839 = true := join 13 14839 (by decide +kernel) v29678 v29679
theorem v7419 : checked 12 7419 = true := join 12 7419 (by decide +kernel) v14838 v14839
theorem v3709 : checked 11 3709 = true := join 11 3709 (by decide +kernel) v7418 v7419
theorem v1854 : checked 10 1854 = true := join 10 1854 (by decide +kernel) v3708 v3709
theorem v7420 : checked 12 7420 = true := by decide +kernel
theorem v14842 : checked 13 14842 = true := by decide +kernel
theorem v29686 : checked 14 29686 = true := by decide +kernel
theorem v59374 : checked 15 59374 = true := by decide +kernel
theorem v118750 : checked 16 118750 = true := by decide +kernel
theorem v237502 : checked 17 237502 = true := by decide +kernel
theorem v475006 : checked 18 475006 = true := by decide +kernel
theorem v950014 : checked 19 950014 = true := by decide +kernel
theorem v1900030 : checked 20 1900030 = true := by decide +kernel
theorem v3800062 : checked 21 3800062 = true := by decide +kernel
theorem v7600126 : checked 22 7600126 = true := by decide +kernel
theorem v15200254 : checked 23 15200254 = true := by decide +kernel
theorem v30400510 : checked 24 30400510 = true := by decide +kernel
theorem v60801022 : checked 25 60801022 = true := by decide +kernel
theorem v121602046 : checked 26 121602046 = true := by decide +kernel
theorem v243204094 : checked 27 243204094 = true := by decide +kernel
theorem v243204095 : checked 27 243204095 = true := by decide +kernel
theorem v121602047 : checked 26 121602047 = true := join 26 121602047 (by decide +kernel) v243204094 v243204095
theorem v60801023 : checked 25 60801023 = true := join 25 60801023 (by decide +kernel) v121602046 v121602047
theorem v30400511 : checked 24 30400511 = true := join 24 30400511 (by decide +kernel) v60801022 v60801023
theorem v15200255 : checked 23 15200255 = true := join 23 15200255 (by decide +kernel) v30400510 v30400511
theorem v7600127 : checked 22 7600127 = true := join 22 7600127 (by decide +kernel) v15200254 v15200255
theorem v3800063 : checked 21 3800063 = true := join 21 3800063 (by decide +kernel) v7600126 v7600127
theorem v1900031 : checked 20 1900031 = true := join 20 1900031 (by decide +kernel) v3800062 v3800063
theorem v950015 : checked 19 950015 = true := join 19 950015 (by decide +kernel) v1900030 v1900031
theorem v475007 : checked 18 475007 = true := join 18 475007 (by decide +kernel) v950014 v950015
theorem v237503 : checked 17 237503 = true := join 17 237503 (by decide +kernel) v475006 v475007
theorem v118751 : checked 16 118751 = true := join 16 118751 (by decide +kernel) v237502 v237503
theorem v59375 : checked 15 59375 = true := join 15 59375 (by decide +kernel) v118750 v118751
theorem v29687 : checked 14 29687 = true := join 14 29687 (by decide +kernel) v59374 v59375
theorem v14843 : checked 13 14843 = true := join 13 14843 (by decide +kernel) v29686 v29687
theorem v7421 : checked 12 7421 = true := join 12 7421 (by decide +kernel) v14842 v14843
theorem v3710 : checked 11 3710 = true := join 11 3710 (by decide +kernel) v7420 v7421
theorem v14844 : checked 13 14844 = true := by decide +kernel
theorem v29690 : checked 14 29690 = true := by decide +kernel
theorem v59382 : checked 15 59382 = true := by decide +kernel
theorem v118766 : checked 16 118766 = true := by decide +kernel
theorem v237534 : checked 17 237534 = true := by decide +kernel
theorem v475070 : checked 18 475070 = true := by decide +kernel
theorem v950142 : checked 19 950142 = true := by decide +kernel
theorem v1900286 : checked 20 1900286 = true := by decide +kernel
theorem v3800574 : checked 21 3800574 = true := by decide +kernel
theorem v7601150 : checked 22 7601150 = true := by decide +kernel
theorem v15202302 : checked 23 15202302 = true := by decide +kernel
theorem v30404606 : checked 24 30404606 = true := by decide +kernel
theorem v30404607 : checked 24 30404607 = true := by decide +kernel
theorem v15202303 : checked 23 15202303 = true := join 23 15202303 (by decide +kernel) v30404606 v30404607
theorem v7601151 : checked 22 7601151 = true := join 22 7601151 (by decide +kernel) v15202302 v15202303
theorem v3800575 : checked 21 3800575 = true := join 21 3800575 (by decide +kernel) v7601150 v7601151
theorem v1900287 : checked 20 1900287 = true := join 20 1900287 (by decide +kernel) v3800574 v3800575
theorem v950143 : checked 19 950143 = true := join 19 950143 (by decide +kernel) v1900286 v1900287
theorem v475071 : checked 18 475071 = true := join 18 475071 (by decide +kernel) v950142 v950143
theorem v237535 : checked 17 237535 = true := join 17 237535 (by decide +kernel) v475070 v475071
theorem v118767 : checked 16 118767 = true := join 16 118767 (by decide +kernel) v237534 v237535
theorem v59383 : checked 15 59383 = true := join 15 59383 (by decide +kernel) v118766 v118767
theorem v29691 : checked 14 29691 = true := join 14 29691 (by decide +kernel) v59382 v59383
theorem v14845 : checked 13 14845 = true := join 13 14845 (by decide +kernel) v29690 v29691
theorem v7422 : checked 12 7422 = true := join 12 7422 (by decide +kernel) v14844 v14845

end Erdos789
