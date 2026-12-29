import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v3960 : checked 11 3960 = true := by decide +kernel
theorem v7922 : checked 12 7922 = true := by decide +kernel
theorem v15846 : checked 13 15846 = true := by decide +kernel
theorem v31694 : checked 14 31694 = true := by decide +kernel
theorem v63390 : checked 15 63390 = true := by decide +kernel
theorem v126782 : checked 16 126782 = true := by decide +kernel
theorem v253566 : checked 17 253566 = true := by decide +kernel
theorem v507134 : checked 18 507134 = true := by decide +kernel
theorem v1014270 : checked 19 1014270 = true := by decide +kernel
theorem v1014271 : checked 19 1014271 = true := by decide +kernel
theorem v507135 : checked 18 507135 = true := join 18 507135 (by decide +kernel) v1014270 v1014271
theorem v253567 : checked 17 253567 = true := join 17 253567 (by decide +kernel) v507134 v507135
theorem v126783 : checked 16 126783 = true := join 16 126783 (by decide +kernel) v253566 v253567
theorem v63391 : checked 15 63391 = true := join 15 63391 (by decide +kernel) v126782 v126783
theorem v31695 : checked 14 31695 = true := join 14 31695 (by decide +kernel) v63390 v63391
theorem v15847 : checked 13 15847 = true := join 13 15847 (by decide +kernel) v31694 v31695
theorem v7923 : checked 12 7923 = true := join 12 7923 (by decide +kernel) v15846 v15847
theorem v3961 : checked 11 3961 = true := join 11 3961 (by decide +kernel) v7922 v7923
theorem v1980 : checked 10 1980 = true := join 10 1980 (by decide +kernel) v3960 v3961
theorem v7924 : checked 12 7924 = true := by decide +kernel
theorem v15850 : checked 13 15850 = true := by decide +kernel
theorem v31702 : checked 14 31702 = true := by decide +kernel
theorem v63406 : checked 15 63406 = true := by decide +kernel
theorem v126814 : checked 16 126814 = true := by decide +kernel
theorem v253630 : checked 17 253630 = true := by decide +kernel
theorem v507262 : checked 18 507262 = true := by decide +kernel
theorem v1014526 : checked 19 1014526 = true := by decide +kernel
theorem v1014527 : checked 19 1014527 = true := by decide +kernel
theorem v507263 : checked 18 507263 = true := join 18 507263 (by decide +kernel) v1014526 v1014527
theorem v253631 : checked 17 253631 = true := join 17 253631 (by decide +kernel) v507262 v507263
theorem v126815 : checked 16 126815 = true := join 16 126815 (by decide +kernel) v253630 v253631
theorem v63407 : checked 15 63407 = true := join 15 63407 (by decide +kernel) v126814 v126815
theorem v31703 : checked 14 31703 = true := join 14 31703 (by decide +kernel) v63406 v63407
theorem v15851 : checked 13 15851 = true := join 13 15851 (by decide +kernel) v31702 v31703
theorem v7925 : checked 12 7925 = true := join 12 7925 (by decide +kernel) v15850 v15851
theorem v3962 : checked 11 3962 = true := join 11 3962 (by decide +kernel) v7924 v7925
theorem v15852 : checked 13 15852 = true := by decide +kernel
theorem v31706 : checked 14 31706 = true := by decide +kernel
theorem v31707 : checked 14 31707 = true := by decide +kernel
theorem v15853 : checked 13 15853 = true := join 13 15853 (by decide +kernel) v31706 v31707
theorem v7926 : checked 12 7926 = true := join 12 7926 (by decide +kernel) v15852 v15853
theorem v31708 : checked 14 31708 = true := by decide +kernel
theorem v63418 : checked 15 63418 = true := by decide +kernel
theorem v126838 : checked 16 126838 = true := by decide +kernel
theorem v126839 : checked 16 126839 = true := by decide +kernel
theorem v63419 : checked 15 63419 = true := join 15 63419 (by decide +kernel) v126838 v126839
theorem v31709 : checked 14 31709 = true := join 14 31709 (by decide +kernel) v63418 v63419
theorem v15854 : checked 13 15854 = true := join 13 15854 (by decide +kernel) v31708 v31709
theorem v63420 : checked 15 63420 = true := by decide +kernel
theorem v126842 : checked 16 126842 = true := by decide +kernel
theorem v253686 : checked 17 253686 = true := by decide +kernel
theorem v507374 : checked 18 507374 = true := by decide +kernel
theorem v1014750 : checked 19 1014750 = true := by decide +kernel
theorem v2029502 : checked 20 2029502 = true := by decide +kernel
theorem v4059006 : checked 21 4059006 = true := by decide +kernel
theorem v8118014 : checked 22 8118014 = true := by decide +kernel
theorem v16236030 : checked 23 16236030 = true := by decide +kernel
theorem v16236031 : checked 23 16236031 = true := by decide +kernel
theorem v8118015 : checked 22 8118015 = true := join 22 8118015 (by decide +kernel) v16236030 v16236031
theorem v4059007 : checked 21 4059007 = true := join 21 4059007 (by decide +kernel) v8118014 v8118015
theorem v2029503 : checked 20 2029503 = true := join 20 2029503 (by decide +kernel) v4059006 v4059007
theorem v1014751 : checked 19 1014751 = true := join 19 1014751 (by decide +kernel) v2029502 v2029503
theorem v507375 : checked 18 507375 = true := join 18 507375 (by decide +kernel) v1014750 v1014751
theorem v253687 : checked 17 253687 = true := join 17 253687 (by decide +kernel) v507374 v507375
theorem v126843 : checked 16 126843 = true := join 16 126843 (by decide +kernel) v253686 v253687
theorem v63421 : checked 15 63421 = true := join 15 63421 (by decide +kernel) v126842 v126843
theorem v31710 : checked 14 31710 = true := join 14 31710 (by decide +kernel) v63420 v63421
theorem v126844 : checked 16 126844 = true := by decide +kernel
theorem v253690 : checked 17 253690 = true := by decide +kernel
theorem v253691 : checked 17 253691 = true := by decide +kernel
theorem v126845 : checked 16 126845 = true := join 16 126845 (by decide +kernel) v253690 v253691
theorem v63422 : checked 15 63422 = true := join 15 63422 (by decide +kernel) v126844 v126845
theorem v253692 : checked 17 253692 = true := by decide +kernel
theorem v253693 : checked 17 253693 = true := by decide +kernel
theorem v126846 : checked 16 126846 = true := join 16 126846 (by decide +kernel) v253692 v253693
theorem v507388 : checked 18 507388 = true := by decide +kernel
theorem v1014778 : checked 19 1014778 = true := by decide +kernel
theorem v2029558 : checked 20 2029558 = true := by decide +kernel
theorem v2029559 : checked 20 2029559 = true := by decide +kernel
theorem v1014779 : checked 19 1014779 = true := join 19 1014779 (by decide +kernel) v2029558 v2029559
theorem v507389 : checked 18 507389 = true := join 18 507389 (by decide +kernel) v1014778 v1014779
theorem v253694 : checked 17 253694 = true := join 17 253694 (by decide +kernel) v507388 v507389
theorem v507390 : checked 18 507390 = true := by decide +kernel
theorem v1014782 : checked 19 1014782 = true := by decide +kernel
theorem v2029566 : checked 20 2029566 = true := by decide +kernel
theorem v4059134 : checked 21 4059134 = true := by decide +kernel
theorem v8118270 : checked 22 8118270 = true := by decide +kernel
theorem v16236542 : checked 23 16236542 = true := by decide +kernel
theorem v32473086 : checked 24 32473086 = true := by decide +kernel
theorem v64946174 : checked 25 64946174 = true := by decide +kernel
theorem v129892350 : checked 26 129892350 = true := by decide +kernel
theorem v259784702 : checked 27 259784702 = true := by decide +kernel
theorem v519569406 : checked 28 519569406 = true := by decide +kernel
theorem v1039138814 : checked 29 1039138814 = true := by decide +kernel
theorem v2078277630 : checked 30 2078277630 = true := by decide +kernel
theorem v4156555262 : checked 31 4156555262 = true := by decide +kernel
theorem v8313110526 : checked 32 8313110526 = true := by decide +kernel
theorem v16626221054 : checked 33 16626221054 = true := by decide +kernel
theorem v33252442110 : checked 34 33252442110 = true := by decide +kernel
theorem v66504884222 : checked 35 66504884222 = true := by decide +kernel
theorem v133009768446 : checked 36 133009768446 = true := by decide +kernel
theorem v266019536894 : checked 37 266019536894 = true := by decide +kernel
theorem v532039073790 : checked 38 532039073790 = true := by decide +kernel
theorem v1064078147582 : checked 39 1064078147582 = true := by decide +kernel
theorem v2128156295166 : checked 40 2128156295166 = true := by decide +kernel
theorem v4256312590334 : checked 41 4256312590334 = true := by decide +kernel
theorem v8512625180670 : checked 42 8512625180670 = true := by decide +kernel
theorem v17025250361342 : checked 43 17025250361342 = true := by decide +kernel
theorem v34050500722686 : checked 44 34050500722686 = true := by decide +kernel
theorem v68101001445374 : checked 45 68101001445374 = true := by decide +kernel
theorem v68101001445375 : checked 45 68101001445375 = true := by decide +kernel
theorem v34050500722687 : checked 44 34050500722687 = true := join 44 34050500722687 (by decide +kernel) v68101001445374 v68101001445375
theorem v17025250361343 : checked 43 17025250361343 = true := join 43 17025250361343 (by decide +kernel) v34050500722686 v34050500722687
theorem v8512625180671 : checked 42 8512625180671 = true := join 42 8512625180671 (by decide +kernel) v17025250361342 v17025250361343
theorem v4256312590335 : checked 41 4256312590335 = true := join 41 4256312590335 (by decide +kernel) v8512625180670 v8512625180671
theorem v2128156295167 : checked 40 2128156295167 = true := join 40 2128156295167 (by decide +kernel) v4256312590334 v4256312590335
theorem v1064078147583 : checked 39 1064078147583 = true := join 39 1064078147583 (by decide +kernel) v2128156295166 v2128156295167
theorem v532039073791 : checked 38 532039073791 = true := join 38 532039073791 (by decide +kernel) v1064078147582 v1064078147583
theorem v266019536895 : checked 37 266019536895 = true := join 37 266019536895 (by decide +kernel) v532039073790 v532039073791
theorem v133009768447 : checked 36 133009768447 = true := join 36 133009768447 (by decide +kernel) v266019536894 v266019536895
theorem v66504884223 : checked 35 66504884223 = true := join 35 66504884223 (by decide +kernel) v133009768446 v133009768447
theorem v33252442111 : checked 34 33252442111 = true := join 34 33252442111 (by decide +kernel) v66504884222 v66504884223
theorem v16626221055 : checked 33 16626221055 = true := join 33 16626221055 (by decide +kernel) v33252442110 v33252442111
theorem v8313110527 : checked 32 8313110527 = true := join 32 8313110527 (by decide +kernel) v16626221054 v16626221055
theorem v4156555263 : checked 31 4156555263 = true := join 31 4156555263 (by decide +kernel) v8313110526 v8313110527
theorem v2078277631 : checked 30 2078277631 = true := join 30 2078277631 (by decide +kernel) v4156555262 v4156555263
theorem v1039138815 : checked 29 1039138815 = true := join 29 1039138815 (by decide +kernel) v2078277630 v2078277631
theorem v519569407 : checked 28 519569407 = true := join 28 519569407 (by decide +kernel) v1039138814 v1039138815
theorem v259784703 : checked 27 259784703 = true := join 27 259784703 (by decide +kernel) v519569406 v519569407
theorem v129892351 : checked 26 129892351 = true := join 26 129892351 (by decide +kernel) v259784702 v259784703
theorem v64946175 : checked 25 64946175 = true := join 25 64946175 (by decide +kernel) v129892350 v129892351
theorem v32473087 : checked 24 32473087 = true := join 24 32473087 (by decide +kernel) v64946174 v64946175
theorem v16236543 : checked 23 16236543 = true := join 23 16236543 (by decide +kernel) v32473086 v32473087
theorem v8118271 : checked 22 8118271 = true := join 22 8118271 (by decide +kernel) v16236542 v16236543
theorem v4059135 : checked 21 4059135 = true := join 21 4059135 (by decide +kernel) v8118270 v8118271
theorem v2029567 : checked 20 2029567 = true := join 20 2029567 (by decide +kernel) v4059134 v4059135
theorem v1014783 : checked 19 1014783 = true := join 19 1014783 (by decide +kernel) v2029566 v2029567
theorem v507391 : checked 18 507391 = true := join 18 507391 (by decide +kernel) v1014782 v1014783
theorem v253695 : checked 17 253695 = true := join 17 253695 (by decide +kernel) v507390 v507391
theorem v126847 : checked 16 126847 = true := join 16 126847 (by decide +kernel) v253694 v253695
theorem v63423 : checked 15 63423 = true := join 15 63423 (by decide +kernel) v126846 v126847
theorem v31711 : checked 14 31711 = true := join 14 31711 (by decide +kernel) v63422 v63423
theorem v15855 : checked 13 15855 = true := join 13 15855 (by decide +kernel) v31710 v31711
theorem v7927 : checked 12 7927 = true := join 12 7927 (by decide +kernel) v15854 v15855
theorem v3963 : checked 11 3963 = true := join 11 3963 (by decide +kernel) v7926 v7927
theorem v1981 : checked 10 1981 = true := join 10 1981 (by decide +kernel) v3962 v3963
theorem v990 : checked 9 990 = true := join 9 990 (by decide +kernel) v1980 v1981

end Erdos789
