import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v940 : checked 9 940 = true := by decide +kernel
theorem v1882 : checked 10 1882 = true := by decide +kernel
theorem v3766 : checked 11 3766 = true := by decide +kernel
theorem v7534 : checked 12 7534 = true := by decide +kernel
theorem v15070 : checked 13 15070 = true := by decide +kernel
theorem v30142 : checked 14 30142 = true := by decide +kernel
theorem v60286 : checked 15 60286 = true := by decide +kernel
theorem v120574 : checked 16 120574 = true := by decide +kernel
theorem v241150 : checked 17 241150 = true := by decide +kernel
theorem v482302 : checked 18 482302 = true := by decide +kernel
theorem v964606 : checked 19 964606 = true := by decide +kernel
theorem v1929214 : checked 20 1929214 = true := by decide +kernel
theorem v3858430 : checked 21 3858430 = true := by decide +kernel
theorem v7716862 : checked 22 7716862 = true := by decide +kernel
theorem v15433726 : checked 23 15433726 = true := by decide +kernel
theorem v30867454 : checked 24 30867454 = true := by decide +kernel
theorem v61734910 : checked 25 61734910 = true := by decide +kernel
theorem v61734911 : checked 25 61734911 = true := by decide +kernel
theorem v30867455 : checked 24 30867455 = true := join 24 30867455 (by decide +kernel) v61734910 v61734911
theorem v15433727 : checked 23 15433727 = true := join 23 15433727 (by decide +kernel) v30867454 v30867455
theorem v7716863 : checked 22 7716863 = true := join 22 7716863 (by decide +kernel) v15433726 v15433727
theorem v3858431 : checked 21 3858431 = true := join 21 3858431 (by decide +kernel) v7716862 v7716863
theorem v1929215 : checked 20 1929215 = true := join 20 1929215 (by decide +kernel) v3858430 v3858431
theorem v964607 : checked 19 964607 = true := join 19 964607 (by decide +kernel) v1929214 v1929215
theorem v482303 : checked 18 482303 = true := join 18 482303 (by decide +kernel) v964606 v964607
theorem v241151 : checked 17 241151 = true := join 17 241151 (by decide +kernel) v482302 v482303
theorem v120575 : checked 16 120575 = true := join 16 120575 (by decide +kernel) v241150 v241151
theorem v60287 : checked 15 60287 = true := join 15 60287 (by decide +kernel) v120574 v120575
theorem v30143 : checked 14 30143 = true := join 14 30143 (by decide +kernel) v60286 v60287
theorem v15071 : checked 13 15071 = true := join 13 15071 (by decide +kernel) v30142 v30143
theorem v7535 : checked 12 7535 = true := join 12 7535 (by decide +kernel) v15070 v15071
theorem v3767 : checked 11 3767 = true := join 11 3767 (by decide +kernel) v7534 v7535
theorem v1883 : checked 10 1883 = true := join 10 1883 (by decide +kernel) v3766 v3767
theorem v941 : checked 9 941 = true := join 9 941 (by decide +kernel) v1882 v1883
theorem v470 : checked 8 470 = true := join 8 470 (by decide +kernel) v940 v941
theorem v1884 : checked 10 1884 = true := by decide +kernel
theorem v3770 : checked 11 3770 = true := by decide +kernel
theorem v7542 : checked 12 7542 = true := by decide +kernel
theorem v15086 : checked 13 15086 = true := by decide +kernel
theorem v30174 : checked 14 30174 = true := by decide +kernel
theorem v60350 : checked 15 60350 = true := by decide +kernel
theorem v120702 : checked 16 120702 = true := by decide +kernel
theorem v241406 : checked 17 241406 = true := by decide +kernel
theorem v482814 : checked 18 482814 = true := by decide +kernel
theorem v965630 : checked 19 965630 = true := by decide +kernel
theorem v1931262 : checked 20 1931262 = true := by decide +kernel
theorem v3862526 : checked 21 3862526 = true := by decide +kernel
theorem v7725054 : checked 22 7725054 = true := by decide +kernel
theorem v15450110 : checked 23 15450110 = true := by decide +kernel
theorem v30900222 : checked 24 30900222 = true := by decide +kernel
theorem v61800446 : checked 25 61800446 = true := by decide +kernel
theorem v61800447 : checked 25 61800447 = true := by decide +kernel
theorem v30900223 : checked 24 30900223 = true := join 24 30900223 (by decide +kernel) v61800446 v61800447
theorem v15450111 : checked 23 15450111 = true := join 23 15450111 (by decide +kernel) v30900222 v30900223
theorem v7725055 : checked 22 7725055 = true := join 22 7725055 (by decide +kernel) v15450110 v15450111
theorem v3862527 : checked 21 3862527 = true := join 21 3862527 (by decide +kernel) v7725054 v7725055
theorem v1931263 : checked 20 1931263 = true := join 20 1931263 (by decide +kernel) v3862526 v3862527
theorem v965631 : checked 19 965631 = true := join 19 965631 (by decide +kernel) v1931262 v1931263
theorem v482815 : checked 18 482815 = true := join 18 482815 (by decide +kernel) v965630 v965631
theorem v241407 : checked 17 241407 = true := join 17 241407 (by decide +kernel) v482814 v482815
theorem v120703 : checked 16 120703 = true := join 16 120703 (by decide +kernel) v241406 v241407
theorem v60351 : checked 15 60351 = true := join 15 60351 (by decide +kernel) v120702 v120703
theorem v30175 : checked 14 30175 = true := join 14 30175 (by decide +kernel) v60350 v60351
theorem v15087 : checked 13 15087 = true := join 13 15087 (by decide +kernel) v30174 v30175
theorem v7543 : checked 12 7543 = true := join 12 7543 (by decide +kernel) v15086 v15087
theorem v3771 : checked 11 3771 = true := join 11 3771 (by decide +kernel) v7542 v7543
theorem v1885 : checked 10 1885 = true := join 10 1885 (by decide +kernel) v3770 v3771
theorem v942 : checked 9 942 = true := join 9 942 (by decide +kernel) v1884 v1885
theorem v3772 : checked 11 3772 = true := by decide +kernel
theorem v7546 : checked 12 7546 = true := by decide +kernel
theorem v15094 : checked 13 15094 = true := by decide +kernel
theorem v30190 : checked 14 30190 = true := by decide +kernel
theorem v60382 : checked 15 60382 = true := by decide +kernel
theorem v120766 : checked 16 120766 = true := by decide +kernel
theorem v241534 : checked 17 241534 = true := by decide +kernel
theorem v483070 : checked 18 483070 = true := by decide +kernel
theorem v966142 : checked 19 966142 = true := by decide +kernel
theorem v1932286 : checked 20 1932286 = true := by decide +kernel
theorem v3864574 : checked 21 3864574 = true := by decide +kernel
theorem v7729150 : checked 22 7729150 = true := by decide +kernel
theorem v15458302 : checked 23 15458302 = true := by decide +kernel
theorem v15458303 : checked 23 15458303 = true := by decide +kernel
theorem v7729151 : checked 22 7729151 = true := join 22 7729151 (by decide +kernel) v15458302 v15458303
theorem v3864575 : checked 21 3864575 = true := join 21 3864575 (by decide +kernel) v7729150 v7729151
theorem v1932287 : checked 20 1932287 = true := join 20 1932287 (by decide +kernel) v3864574 v3864575
theorem v966143 : checked 19 966143 = true := join 19 966143 (by decide +kernel) v1932286 v1932287
theorem v483071 : checked 18 483071 = true := join 18 483071 (by decide +kernel) v966142 v966143
theorem v241535 : checked 17 241535 = true := join 17 241535 (by decide +kernel) v483070 v483071
theorem v120767 : checked 16 120767 = true := join 16 120767 (by decide +kernel) v241534 v241535
theorem v60383 : checked 15 60383 = true := join 15 60383 (by decide +kernel) v120766 v120767
theorem v30191 : checked 14 30191 = true := join 14 30191 (by decide +kernel) v60382 v60383
theorem v15095 : checked 13 15095 = true := join 13 15095 (by decide +kernel) v30190 v30191
theorem v7547 : checked 12 7547 = true := join 12 7547 (by decide +kernel) v15094 v15095
theorem v3773 : checked 11 3773 = true := join 11 3773 (by decide +kernel) v7546 v7547
theorem v1886 : checked 10 1886 = true := join 10 1886 (by decide +kernel) v3772 v3773
theorem v7548 : checked 12 7548 = true := by decide +kernel
theorem v15098 : checked 13 15098 = true := by decide +kernel
theorem v30198 : checked 14 30198 = true := by decide +kernel
theorem v60398 : checked 15 60398 = true := by decide +kernel
theorem v120798 : checked 16 120798 = true := by decide +kernel
theorem v241598 : checked 17 241598 = true := by decide +kernel
theorem v483198 : checked 18 483198 = true := by decide +kernel
theorem v966398 : checked 19 966398 = true := by decide +kernel
theorem v1932798 : checked 20 1932798 = true := by decide +kernel
theorem v3865598 : checked 21 3865598 = true := by decide +kernel
theorem v7731198 : checked 22 7731198 = true := by decide +kernel
theorem v15462398 : checked 23 15462398 = true := by decide +kernel
theorem v30924798 : checked 24 30924798 = true := by decide +kernel
theorem v61849598 : checked 25 61849598 = true := by decide +kernel
theorem v123699198 : checked 26 123699198 = true := by decide +kernel
theorem v247398398 : checked 27 247398398 = true := by decide +kernel
theorem v494796798 : checked 28 494796798 = true := by decide +kernel
theorem v989593598 : checked 29 989593598 = true := by decide +kernel
theorem v989593599 : checked 29 989593599 = true := by decide +kernel
theorem v494796799 : checked 28 494796799 = true := join 28 494796799 (by decide +kernel) v989593598 v989593599
theorem v247398399 : checked 27 247398399 = true := join 27 247398399 (by decide +kernel) v494796798 v494796799
theorem v123699199 : checked 26 123699199 = true := join 26 123699199 (by decide +kernel) v247398398 v247398399
theorem v61849599 : checked 25 61849599 = true := join 25 61849599 (by decide +kernel) v123699198 v123699199
theorem v30924799 : checked 24 30924799 = true := join 24 30924799 (by decide +kernel) v61849598 v61849599
theorem v15462399 : checked 23 15462399 = true := join 23 15462399 (by decide +kernel) v30924798 v30924799
theorem v7731199 : checked 22 7731199 = true := join 22 7731199 (by decide +kernel) v15462398 v15462399
theorem v3865599 : checked 21 3865599 = true := join 21 3865599 (by decide +kernel) v7731198 v7731199
theorem v1932799 : checked 20 1932799 = true := join 20 1932799 (by decide +kernel) v3865598 v3865599
theorem v966399 : checked 19 966399 = true := join 19 966399 (by decide +kernel) v1932798 v1932799
theorem v483199 : checked 18 483199 = true := join 18 483199 (by decide +kernel) v966398 v966399
theorem v241599 : checked 17 241599 = true := join 17 241599 (by decide +kernel) v483198 v483199
theorem v120799 : checked 16 120799 = true := join 16 120799 (by decide +kernel) v241598 v241599
theorem v60399 : checked 15 60399 = true := join 15 60399 (by decide +kernel) v120798 v120799
theorem v30199 : checked 14 30199 = true := join 14 30199 (by decide +kernel) v60398 v60399
theorem v15099 : checked 13 15099 = true := join 13 15099 (by decide +kernel) v30198 v30199
theorem v7549 : checked 12 7549 = true := join 12 7549 (by decide +kernel) v15098 v15099
theorem v3774 : checked 11 3774 = true := join 11 3774 (by decide +kernel) v7548 v7549
theorem v15100 : checked 13 15100 = true := by decide +kernel
theorem v30202 : checked 14 30202 = true := by decide +kernel
theorem v60406 : checked 15 60406 = true := by decide +kernel
theorem v120814 : checked 16 120814 = true := by decide +kernel
theorem v241630 : checked 17 241630 = true := by decide +kernel
theorem v483262 : checked 18 483262 = true := by decide +kernel
theorem v966526 : checked 19 966526 = true := by decide +kernel
theorem v1933054 : checked 20 1933054 = true := by decide +kernel
theorem v3866110 : checked 21 3866110 = true := by decide +kernel
theorem v7732222 : checked 22 7732222 = true := by decide +kernel
theorem v7732223 : checked 22 7732223 = true := by decide +kernel
theorem v3866111 : checked 21 3866111 = true := join 21 3866111 (by decide +kernel) v7732222 v7732223
theorem v1933055 : checked 20 1933055 = true := join 20 1933055 (by decide +kernel) v3866110 v3866111
theorem v966527 : checked 19 966527 = true := join 19 966527 (by decide +kernel) v1933054 v1933055
theorem v483263 : checked 18 483263 = true := join 18 483263 (by decide +kernel) v966526 v966527
theorem v241631 : checked 17 241631 = true := join 17 241631 (by decide +kernel) v483262 v483263
theorem v120815 : checked 16 120815 = true := join 16 120815 (by decide +kernel) v241630 v241631
theorem v60407 : checked 15 60407 = true := join 15 60407 (by decide +kernel) v120814 v120815
theorem v30203 : checked 14 30203 = true := join 14 30203 (by decide +kernel) v60406 v60407
theorem v15101 : checked 13 15101 = true := join 13 15101 (by decide +kernel) v30202 v30203
theorem v7550 : checked 12 7550 = true := join 12 7550 (by decide +kernel) v15100 v15101

end Erdos789
