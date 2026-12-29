import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v31736 : checked 14 31736 = true := by decide +kernel
theorem v63474 : checked 15 63474 = true := by decide +kernel
theorem v126950 : checked 16 126950 = true := by decide +kernel
theorem v253902 : checked 17 253902 = true := by decide +kernel
theorem v507806 : checked 18 507806 = true := by decide +kernel
theorem v507807 : checked 18 507807 = true := by decide +kernel
theorem v253903 : checked 17 253903 = true := join 17 253903 (by decide +kernel) v507806 v507807
theorem v126951 : checked 16 126951 = true := join 16 126951 (by decide +kernel) v253902 v253903
theorem v63475 : checked 15 63475 = true := join 15 63475 (by decide +kernel) v126950 v126951
theorem v31737 : checked 14 31737 = true := join 14 31737 (by decide +kernel) v63474 v63475
theorem v15868 : checked 13 15868 = true := join 13 15868 (by decide +kernel) v31736 v31737
theorem v63476 : checked 15 63476 = true := by decide +kernel
theorem v126954 : checked 16 126954 = true := by decide +kernel
theorem v253910 : checked 17 253910 = true := by decide +kernel
theorem v507822 : checked 18 507822 = true := by decide +kernel
theorem v1015646 : checked 19 1015646 = true := by decide +kernel
theorem v2031294 : checked 20 2031294 = true := by decide +kernel
theorem v2031295 : checked 20 2031295 = true := by decide +kernel
theorem v1015647 : checked 19 1015647 = true := join 19 1015647 (by decide +kernel) v2031294 v2031295
theorem v507823 : checked 18 507823 = true := join 18 507823 (by decide +kernel) v1015646 v1015647
theorem v253911 : checked 17 253911 = true := join 17 253911 (by decide +kernel) v507822 v507823
theorem v126955 : checked 16 126955 = true := join 16 126955 (by decide +kernel) v253910 v253911
theorem v63477 : checked 15 63477 = true := join 15 63477 (by decide +kernel) v126954 v126955
theorem v31738 : checked 14 31738 = true := join 14 31738 (by decide +kernel) v63476 v63477
theorem v126956 : checked 16 126956 = true := by decide +kernel
theorem v253914 : checked 17 253914 = true := by decide +kernel
theorem v507830 : checked 18 507830 = true := by decide +kernel
theorem v1015662 : checked 19 1015662 = true := by decide +kernel
theorem v2031326 : checked 20 2031326 = true := by decide +kernel
theorem v4062654 : checked 21 4062654 = true := by decide +kernel
theorem v8125310 : checked 22 8125310 = true := by decide +kernel
theorem v8125311 : checked 22 8125311 = true := by decide +kernel
theorem v4062655 : checked 21 4062655 = true := join 21 4062655 (by decide +kernel) v8125310 v8125311
theorem v2031327 : checked 20 2031327 = true := join 20 2031327 (by decide +kernel) v4062654 v4062655
theorem v1015663 : checked 19 1015663 = true := join 19 1015663 (by decide +kernel) v2031326 v2031327
theorem v507831 : checked 18 507831 = true := join 18 507831 (by decide +kernel) v1015662 v1015663
theorem v253915 : checked 17 253915 = true := join 17 253915 (by decide +kernel) v507830 v507831
theorem v126957 : checked 16 126957 = true := join 16 126957 (by decide +kernel) v253914 v253915
theorem v63478 : checked 15 63478 = true := join 15 63478 (by decide +kernel) v126956 v126957
theorem v253916 : checked 17 253916 = true := by decide +kernel
theorem v507834 : checked 18 507834 = true := by decide +kernel
theorem v507835 : checked 18 507835 = true := by decide +kernel
theorem v253917 : checked 17 253917 = true := join 17 253917 (by decide +kernel) v507834 v507835
theorem v126958 : checked 16 126958 = true := join 16 126958 (by decide +kernel) v253916 v253917
theorem v253918 : checked 17 253918 = true := by decide +kernel
theorem v1015676 : checked 19 1015676 = true := by decide +kernel
theorem v1015677 : checked 19 1015677 = true := by decide +kernel
theorem v507838 : checked 18 507838 = true := join 18 507838 (by decide +kernel) v1015676 v1015677
theorem v1015678 : checked 19 1015678 = true := by decide +kernel
theorem v2031358 : checked 20 2031358 = true := by decide +kernel
theorem v4062718 : checked 21 4062718 = true := by decide +kernel
theorem v8125438 : checked 22 8125438 = true := by decide +kernel
theorem v16250878 : checked 23 16250878 = true := by decide +kernel
theorem v32501758 : checked 24 32501758 = true := by decide +kernel
theorem v65003518 : checked 25 65003518 = true := by decide +kernel
theorem v130007038 : checked 26 130007038 = true := by decide +kernel
theorem v260014078 : checked 27 260014078 = true := by decide +kernel
theorem v520028158 : checked 28 520028158 = true := by decide +kernel
theorem v1040056318 : checked 29 1040056318 = true := by decide +kernel
theorem v2080112638 : checked 30 2080112638 = true := by decide +kernel
theorem v4160225278 : checked 31 4160225278 = true := by decide +kernel
theorem v8320450558 : checked 32 8320450558 = true := by decide +kernel
theorem v16640901118 : checked 33 16640901118 = true := by decide +kernel
theorem v33281802238 : checked 34 33281802238 = true := by decide +kernel
theorem v66563604478 : checked 35 66563604478 = true := by decide +kernel
theorem v133127208958 : checked 36 133127208958 = true := by decide +kernel
theorem v266254417918 : checked 37 266254417918 = true := by decide +kernel
theorem v532508835838 : checked 38 532508835838 = true := by decide +kernel
theorem v1065017671678 : checked 39 1065017671678 = true := by decide +kernel
theorem v2130035343358 : checked 40 2130035343358 = true := by decide +kernel
theorem v4260070686718 : checked 41 4260070686718 = true := by decide +kernel
theorem v8520141373438 : checked 42 8520141373438 = true := by decide +kernel
theorem v17040282746878 : checked 43 17040282746878 = true := by decide +kernel
theorem v34080565493758 : checked 44 34080565493758 = true := by decide +kernel
theorem v34080565493759 : checked 44 34080565493759 = true := by decide +kernel
theorem v17040282746879 : checked 43 17040282746879 = true := join 43 17040282746879 (by decide +kernel) v34080565493758 v34080565493759
theorem v8520141373439 : checked 42 8520141373439 = true := join 42 8520141373439 (by decide +kernel) v17040282746878 v17040282746879
theorem v4260070686719 : checked 41 4260070686719 = true := join 41 4260070686719 (by decide +kernel) v8520141373438 v8520141373439
theorem v2130035343359 : checked 40 2130035343359 = true := join 40 2130035343359 (by decide +kernel) v4260070686718 v4260070686719
theorem v1065017671679 : checked 39 1065017671679 = true := join 39 1065017671679 (by decide +kernel) v2130035343358 v2130035343359
theorem v532508835839 : checked 38 532508835839 = true := join 38 532508835839 (by decide +kernel) v1065017671678 v1065017671679
theorem v266254417919 : checked 37 266254417919 = true := join 37 266254417919 (by decide +kernel) v532508835838 v532508835839
theorem v133127208959 : checked 36 133127208959 = true := join 36 133127208959 (by decide +kernel) v266254417918 v266254417919
theorem v66563604479 : checked 35 66563604479 = true := join 35 66563604479 (by decide +kernel) v133127208958 v133127208959
theorem v33281802239 : checked 34 33281802239 = true := join 34 33281802239 (by decide +kernel) v66563604478 v66563604479
theorem v16640901119 : checked 33 16640901119 = true := join 33 16640901119 (by decide +kernel) v33281802238 v33281802239
theorem v8320450559 : checked 32 8320450559 = true := join 32 8320450559 (by decide +kernel) v16640901118 v16640901119
theorem v4160225279 : checked 31 4160225279 = true := join 31 4160225279 (by decide +kernel) v8320450558 v8320450559
theorem v2080112639 : checked 30 2080112639 = true := join 30 2080112639 (by decide +kernel) v4160225278 v4160225279
theorem v1040056319 : checked 29 1040056319 = true := join 29 1040056319 (by decide +kernel) v2080112638 v2080112639
theorem v520028159 : checked 28 520028159 = true := join 28 520028159 (by decide +kernel) v1040056318 v1040056319
theorem v260014079 : checked 27 260014079 = true := join 27 260014079 (by decide +kernel) v520028158 v520028159
theorem v130007039 : checked 26 130007039 = true := join 26 130007039 (by decide +kernel) v260014078 v260014079
theorem v65003519 : checked 25 65003519 = true := join 25 65003519 (by decide +kernel) v130007038 v130007039
theorem v32501759 : checked 24 32501759 = true := join 24 32501759 (by decide +kernel) v65003518 v65003519
theorem v16250879 : checked 23 16250879 = true := join 23 16250879 (by decide +kernel) v32501758 v32501759
theorem v8125439 : checked 22 8125439 = true := join 22 8125439 (by decide +kernel) v16250878 v16250879
theorem v4062719 : checked 21 4062719 = true := join 21 4062719 (by decide +kernel) v8125438 v8125439
theorem v2031359 : checked 20 2031359 = true := join 20 2031359 (by decide +kernel) v4062718 v4062719
theorem v1015679 : checked 19 1015679 = true := join 19 1015679 (by decide +kernel) v2031358 v2031359
theorem v507839 : checked 18 507839 = true := join 18 507839 (by decide +kernel) v1015678 v1015679
theorem v253919 : checked 17 253919 = true := join 17 253919 (by decide +kernel) v507838 v507839
theorem v126959 : checked 16 126959 = true := join 16 126959 (by decide +kernel) v253918 v253919
theorem v63479 : checked 15 63479 = true := join 15 63479 (by decide +kernel) v126958 v126959
theorem v31739 : checked 14 31739 = true := join 14 31739 (by decide +kernel) v63478 v63479
theorem v15869 : checked 13 15869 = true := join 13 15869 (by decide +kernel) v31738 v31739
theorem v7934 : checked 12 7934 = true := join 12 7934 (by decide +kernel) v15868 v15869
theorem v63480 : checked 15 63480 = true := by decide +kernel
theorem v126962 : checked 16 126962 = true := by decide +kernel
theorem v253926 : checked 17 253926 = true := by decide +kernel
theorem v507854 : checked 18 507854 = true := by decide +kernel
theorem v1015710 : checked 19 1015710 = true := by decide +kernel
theorem v2031422 : checked 20 2031422 = true := by decide +kernel
theorem v4062846 : checked 21 4062846 = true := by decide +kernel
theorem v4062847 : checked 21 4062847 = true := by decide +kernel
theorem v2031423 : checked 20 2031423 = true := join 20 2031423 (by decide +kernel) v4062846 v4062847
theorem v1015711 : checked 19 1015711 = true := join 19 1015711 (by decide +kernel) v2031422 v2031423
theorem v507855 : checked 18 507855 = true := join 18 507855 (by decide +kernel) v1015710 v1015711
theorem v253927 : checked 17 253927 = true := join 17 253927 (by decide +kernel) v507854 v507855
theorem v126963 : checked 16 126963 = true := join 16 126963 (by decide +kernel) v253926 v253927
theorem v63481 : checked 15 63481 = true := join 15 63481 (by decide +kernel) v126962 v126963
theorem v31740 : checked 14 31740 = true := join 14 31740 (by decide +kernel) v63480 v63481
theorem v126964 : checked 16 126964 = true := by decide +kernel
theorem v253930 : checked 17 253930 = true := by decide +kernel
theorem v507862 : checked 18 507862 = true := by decide +kernel
theorem v1015726 : checked 19 1015726 = true := by decide +kernel
theorem v2031454 : checked 20 2031454 = true := by decide +kernel
theorem v4062910 : checked 21 4062910 = true := by decide +kernel
theorem v8125822 : checked 22 8125822 = true := by decide +kernel
theorem v16251646 : checked 23 16251646 = true := by decide +kernel
theorem v32503294 : checked 24 32503294 = true := by decide +kernel
theorem v32503295 : checked 24 32503295 = true := by decide +kernel
theorem v16251647 : checked 23 16251647 = true := join 23 16251647 (by decide +kernel) v32503294 v32503295
theorem v8125823 : checked 22 8125823 = true := join 22 8125823 (by decide +kernel) v16251646 v16251647
theorem v4062911 : checked 21 4062911 = true := join 21 4062911 (by decide +kernel) v8125822 v8125823
theorem v2031455 : checked 20 2031455 = true := join 20 2031455 (by decide +kernel) v4062910 v4062911
theorem v1015727 : checked 19 1015727 = true := join 19 1015727 (by decide +kernel) v2031454 v2031455
theorem v507863 : checked 18 507863 = true := join 18 507863 (by decide +kernel) v1015726 v1015727
theorem v253931 : checked 17 253931 = true := join 17 253931 (by decide +kernel) v507862 v507863
theorem v126965 : checked 16 126965 = true := join 16 126965 (by decide +kernel) v253930 v253931
theorem v63482 : checked 15 63482 = true := join 15 63482 (by decide +kernel) v126964 v126965
theorem v253932 : checked 17 253932 = true := by decide +kernel
theorem v507866 : checked 18 507866 = true := by decide +kernel
theorem v1015734 : checked 19 1015734 = true := by decide +kernel
theorem v2031470 : checked 20 2031470 = true := by decide +kernel
theorem v4062942 : checked 21 4062942 = true := by decide +kernel
theorem v4062943 : checked 21 4062943 = true := by decide +kernel
theorem v2031471 : checked 20 2031471 = true := join 20 2031471 (by decide +kernel) v4062942 v4062943
theorem v1015735 : checked 19 1015735 = true := join 19 1015735 (by decide +kernel) v2031470 v2031471
theorem v507867 : checked 18 507867 = true := join 18 507867 (by decide +kernel) v1015734 v1015735
theorem v253933 : checked 17 253933 = true := join 17 253933 (by decide +kernel) v507866 v507867
theorem v126966 : checked 16 126966 = true := join 16 126966 (by decide +kernel) v253932 v253933
theorem v507868 : checked 18 507868 = true := by decide +kernel
theorem v1015738 : checked 19 1015738 = true := by decide +kernel
theorem v2031478 : checked 20 2031478 = true := by decide +kernel
theorem v4062958 : checked 21 4062958 = true := by decide +kernel
theorem v8125918 : checked 22 8125918 = true := by decide +kernel
theorem v16251838 : checked 23 16251838 = true := by decide +kernel
theorem v16251839 : checked 23 16251839 = true := by decide +kernel
theorem v8125919 : checked 22 8125919 = true := join 22 8125919 (by decide +kernel) v16251838 v16251839
theorem v4062959 : checked 21 4062959 = true := join 21 4062959 (by decide +kernel) v8125918 v8125919
theorem v2031479 : checked 20 2031479 = true := join 20 2031479 (by decide +kernel) v4062958 v4062959
theorem v1015739 : checked 19 1015739 = true := join 19 1015739 (by decide +kernel) v2031478 v2031479
theorem v507869 : checked 18 507869 = true := join 18 507869 (by decide +kernel) v1015738 v1015739
theorem v253934 : checked 17 253934 = true := join 17 253934 (by decide +kernel) v507868 v507869
theorem v507870 : checked 18 507870 = true := by decide +kernel
theorem v2031484 : checked 20 2031484 = true := by decide +kernel
theorem v4062970 : checked 21 4062970 = true := by decide +kernel
theorem v8125942 : checked 22 8125942 = true := by decide +kernel
theorem v16251886 : checked 23 16251886 = true := by decide +kernel
theorem v16251887 : checked 23 16251887 = true := by decide +kernel
theorem v8125943 : checked 22 8125943 = true := join 22 8125943 (by decide +kernel) v16251886 v16251887
theorem v4062971 : checked 21 4062971 = true := join 21 4062971 (by decide +kernel) v8125942 v8125943
theorem v2031485 : checked 20 2031485 = true := join 20 2031485 (by decide +kernel) v4062970 v4062971
theorem v1015742 : checked 19 1015742 = true := join 19 1015742 (by decide +kernel) v2031484 v2031485
theorem v2031486 : checked 20 2031486 = true := by decide +kernel
theorem v4062974 : checked 21 4062974 = true := by decide +kernel
theorem v8125950 : checked 22 8125950 = true := by decide +kernel
theorem v16251902 : checked 23 16251902 = true := by decide +kernel
theorem v32503806 : checked 24 32503806 = true := by decide +kernel
theorem v65007614 : checked 25 65007614 = true := by decide +kernel
theorem v130015230 : checked 26 130015230 = true := by decide +kernel
theorem v260030462 : checked 27 260030462 = true := by decide +kernel
theorem v520060926 : checked 28 520060926 = true := by decide +kernel
theorem v1040121854 : checked 29 1040121854 = true := by decide +kernel
theorem v2080243710 : checked 30 2080243710 = true := by decide +kernel
theorem v4160487422 : checked 31 4160487422 = true := by decide +kernel
theorem v8320974846 : checked 32 8320974846 = true := by decide +kernel
theorem v16641949694 : checked 33 16641949694 = true := by decide +kernel
theorem v33283899390 : checked 34 33283899390 = true := by decide +kernel
theorem v66567798782 : checked 35 66567798782 = true := by decide +kernel
theorem v133135597566 : checked 36 133135597566 = true := by decide +kernel
theorem v266271195134 : checked 37 266271195134 = true := by decide +kernel
theorem v532542390270 : checked 38 532542390270 = true := by decide +kernel
theorem v1065084780542 : checked 39 1065084780542 = true := by decide +kernel
theorem v2130169561086 : checked 40 2130169561086 = true := by decide +kernel
theorem v4260339122174 : checked 41 4260339122174 = true := by decide +kernel
theorem v8520678244350 : checked 42 8520678244350 = true := by decide +kernel
theorem v17041356488702 : checked 43 17041356488702 = true := by decide +kernel
theorem v34082712977406 : checked 44 34082712977406 = true := by decide +kernel
theorem v68165425954814 : checked 45 68165425954814 = true := by decide +kernel
theorem v136330851909630 : checked 46 136330851909630 = true := by decide +kernel
theorem v136330851909631 : checked 46 136330851909631 = true := by decide +kernel
theorem v68165425954815 : checked 45 68165425954815 = true := join 45 68165425954815 (by decide +kernel) v136330851909630 v136330851909631
theorem v34082712977407 : checked 44 34082712977407 = true := join 44 34082712977407 (by decide +kernel) v68165425954814 v68165425954815
theorem v17041356488703 : checked 43 17041356488703 = true := join 43 17041356488703 (by decide +kernel) v34082712977406 v34082712977407
theorem v8520678244351 : checked 42 8520678244351 = true := join 42 8520678244351 (by decide +kernel) v17041356488702 v17041356488703
theorem v4260339122175 : checked 41 4260339122175 = true := join 41 4260339122175 (by decide +kernel) v8520678244350 v8520678244351
theorem v2130169561087 : checked 40 2130169561087 = true := join 40 2130169561087 (by decide +kernel) v4260339122174 v4260339122175
theorem v1065084780543 : checked 39 1065084780543 = true := join 39 1065084780543 (by decide +kernel) v2130169561086 v2130169561087
theorem v532542390271 : checked 38 532542390271 = true := join 38 532542390271 (by decide +kernel) v1065084780542 v1065084780543
theorem v266271195135 : checked 37 266271195135 = true := join 37 266271195135 (by decide +kernel) v532542390270 v532542390271
theorem v133135597567 : checked 36 133135597567 = true := join 36 133135597567 (by decide +kernel) v266271195134 v266271195135
theorem v66567798783 : checked 35 66567798783 = true := join 35 66567798783 (by decide +kernel) v133135597566 v133135597567
theorem v33283899391 : checked 34 33283899391 = true := join 34 33283899391 (by decide +kernel) v66567798782 v66567798783
theorem v16641949695 : checked 33 16641949695 = true := join 33 16641949695 (by decide +kernel) v33283899390 v33283899391
theorem v8320974847 : checked 32 8320974847 = true := join 32 8320974847 (by decide +kernel) v16641949694 v16641949695
theorem v4160487423 : checked 31 4160487423 = true := join 31 4160487423 (by decide +kernel) v8320974846 v8320974847
theorem v2080243711 : checked 30 2080243711 = true := join 30 2080243711 (by decide +kernel) v4160487422 v4160487423
theorem v1040121855 : checked 29 1040121855 = true := join 29 1040121855 (by decide +kernel) v2080243710 v2080243711
theorem v520060927 : checked 28 520060927 = true := join 28 520060927 (by decide +kernel) v1040121854 v1040121855
theorem v260030463 : checked 27 260030463 = true := join 27 260030463 (by decide +kernel) v520060926 v520060927
theorem v130015231 : checked 26 130015231 = true := join 26 130015231 (by decide +kernel) v260030462 v260030463
theorem v65007615 : checked 25 65007615 = true := join 25 65007615 (by decide +kernel) v130015230 v130015231
theorem v32503807 : checked 24 32503807 = true := join 24 32503807 (by decide +kernel) v65007614 v65007615
theorem v16251903 : checked 23 16251903 = true := join 23 16251903 (by decide +kernel) v32503806 v32503807
theorem v8125951 : checked 22 8125951 = true := join 22 8125951 (by decide +kernel) v16251902 v16251903
theorem v4062975 : checked 21 4062975 = true := join 21 4062975 (by decide +kernel) v8125950 v8125951
theorem v2031487 : checked 20 2031487 = true := join 20 2031487 (by decide +kernel) v4062974 v4062975
theorem v1015743 : checked 19 1015743 = true := join 19 1015743 (by decide +kernel) v2031486 v2031487
theorem v507871 : checked 18 507871 = true := join 18 507871 (by decide +kernel) v1015742 v1015743
theorem v253935 : checked 17 253935 = true := join 17 253935 (by decide +kernel) v507870 v507871
theorem v126967 : checked 16 126967 = true := join 16 126967 (by decide +kernel) v253934 v253935
theorem v63483 : checked 15 63483 = true := join 15 63483 (by decide +kernel) v126966 v126967
theorem v31741 : checked 14 31741 = true := join 14 31741 (by decide +kernel) v63482 v63483
theorem v15870 : checked 13 15870 = true := join 13 15870 (by decide +kernel) v31740 v31741

end Erdos789
