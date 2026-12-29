import ErdosNotes.P789.Middle.Core

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789.Middle

theorem v116 : checked 6 116 = true := by decide +kernel
theorem v234 : checked 7 234 = true := by decide +kernel
theorem v470 : checked 8 470 = true := by decide +kernel
theorem v942 : checked 9 942 = true := by decide +kernel
theorem v1886 : checked 10 1886 = true := by decide +kernel
theorem v3774 : checked 11 3774 = true := by decide +kernel
theorem v7550 : checked 12 7550 = true := by decide +kernel
theorem v15102 : checked 13 15102 = true := by decide +kernel
theorem v30206 : checked 14 30206 = true := by decide +kernel
theorem v60414 : checked 15 60414 = true := by decide +kernel
theorem v120830 : checked 16 120830 = true := by decide +kernel
theorem v241662 : checked 17 241662 = true := by decide +kernel
theorem v483326 : checked 18 483326 = true := by decide +kernel
theorem v966654 : checked 19 966654 = true := by decide +kernel
theorem v1933310 : checked 20 1933310 = true := by decide +kernel
theorem v3866622 : checked 21 3866622 = true := by decide +kernel
theorem v7733246 : checked 22 7733246 = true := by decide +kernel
theorem v15466494 : checked 23 15466494 = true := by decide +kernel
theorem v30932990 : checked 24 30932990 = true := by decide +kernel
theorem v61865982 : checked 25 61865982 = true := by decide +kernel
theorem v61865983 : checked 25 61865983 = true := by decide +kernel
theorem v30932991 : checked 24 30932991 = true := join 24 30932991 (by decide +kernel) v61865982 v61865983
theorem v15466495 : checked 23 15466495 = true := join 23 15466495 (by decide +kernel) v30932990 v30932991
theorem v7733247 : checked 22 7733247 = true := join 22 7733247 (by decide +kernel) v15466494 v15466495
theorem v3866623 : checked 21 3866623 = true := join 21 3866623 (by decide +kernel) v7733246 v7733247
theorem v1933311 : checked 20 1933311 = true := join 20 1933311 (by decide +kernel) v3866622 v3866623
theorem v966655 : checked 19 966655 = true := join 19 966655 (by decide +kernel) v1933310 v1933311
theorem v483327 : checked 18 483327 = true := join 18 483327 (by decide +kernel) v966654 v966655
theorem v241663 : checked 17 241663 = true := join 17 241663 (by decide +kernel) v483326 v483327
theorem v120831 : checked 16 120831 = true := join 16 120831 (by decide +kernel) v241662 v241663
theorem v60415 : checked 15 60415 = true := join 15 60415 (by decide +kernel) v120830 v120831
theorem v30207 : checked 14 30207 = true := join 14 30207 (by decide +kernel) v60414 v60415
theorem v15103 : checked 13 15103 = true := join 13 15103 (by decide +kernel) v30206 v30207
theorem v7551 : checked 12 7551 = true := join 12 7551 (by decide +kernel) v15102 v15103
theorem v3775 : checked 11 3775 = true := join 11 3775 (by decide +kernel) v7550 v7551
theorem v1887 : checked 10 1887 = true := join 10 1887 (by decide +kernel) v3774 v3775
theorem v943 : checked 9 943 = true := join 9 943 (by decide +kernel) v1886 v1887
theorem v471 : checked 8 471 = true := join 8 471 (by decide +kernel) v942 v943
theorem v235 : checked 7 235 = true := join 7 235 (by decide +kernel) v470 v471
theorem v117 : checked 6 117 = true := join 6 117 (by decide +kernel) v234 v235
theorem v58 : checked 5 58 = true := join 5 58 (by decide +kernel) v116 v117
theorem v236 : checked 7 236 = true := by decide +kernel
theorem v474 : checked 8 474 = true := by decide +kernel
theorem v950 : checked 9 950 = true := by decide +kernel
theorem v1902 : checked 10 1902 = true := by decide +kernel
theorem v3806 : checked 11 3806 = true := by decide +kernel
theorem v7614 : checked 12 7614 = true := by decide +kernel
theorem v15230 : checked 13 15230 = true := by decide +kernel
theorem v30462 : checked 14 30462 = true := by decide +kernel
theorem v60926 : checked 15 60926 = true := by decide +kernel
theorem v121854 : checked 16 121854 = true := by decide +kernel
theorem v243710 : checked 17 243710 = true := by decide +kernel
theorem v487422 : checked 18 487422 = true := by decide +kernel
theorem v974846 : checked 19 974846 = true := by decide +kernel
theorem v1949694 : checked 20 1949694 = true := by decide +kernel
theorem v3899390 : checked 21 3899390 = true := by decide +kernel
theorem v7798782 : checked 22 7798782 = true := by decide +kernel
theorem v15597566 : checked 23 15597566 = true := by decide +kernel
theorem v15597567 : checked 23 15597567 = true := by decide +kernel
theorem v7798783 : checked 22 7798783 = true := join 22 7798783 (by decide +kernel) v15597566 v15597567
theorem v3899391 : checked 21 3899391 = true := join 21 3899391 (by decide +kernel) v7798782 v7798783
theorem v1949695 : checked 20 1949695 = true := join 20 1949695 (by decide +kernel) v3899390 v3899391
theorem v974847 : checked 19 974847 = true := join 19 974847 (by decide +kernel) v1949694 v1949695
theorem v487423 : checked 18 487423 = true := join 18 487423 (by decide +kernel) v974846 v974847
theorem v243711 : checked 17 243711 = true := join 17 243711 (by decide +kernel) v487422 v487423
theorem v121855 : checked 16 121855 = true := join 16 121855 (by decide +kernel) v243710 v243711
theorem v60927 : checked 15 60927 = true := join 15 60927 (by decide +kernel) v121854 v121855
theorem v30463 : checked 14 30463 = true := join 14 30463 (by decide +kernel) v60926 v60927
theorem v15231 : checked 13 15231 = true := join 13 15231 (by decide +kernel) v30462 v30463
theorem v7615 : checked 12 7615 = true := join 12 7615 (by decide +kernel) v15230 v15231
theorem v3807 : checked 11 3807 = true := join 11 3807 (by decide +kernel) v7614 v7615
theorem v1903 : checked 10 1903 = true := join 10 1903 (by decide +kernel) v3806 v3807
theorem v951 : checked 9 951 = true := join 9 951 (by decide +kernel) v1902 v1903
theorem v475 : checked 8 475 = true := join 8 475 (by decide +kernel) v950 v951
theorem v237 : checked 7 237 = true := join 7 237 (by decide +kernel) v474 v475
theorem v118 : checked 6 118 = true := join 6 118 (by decide +kernel) v236 v237
theorem v476 : checked 8 476 = true := by decide +kernel
theorem v954 : checked 9 954 = true := by decide +kernel
theorem v1910 : checked 10 1910 = true := by decide +kernel
theorem v3822 : checked 11 3822 = true := by decide +kernel
theorem v7646 : checked 12 7646 = true := by decide +kernel
theorem v15294 : checked 13 15294 = true := by decide +kernel
theorem v30590 : checked 14 30590 = true := by decide +kernel
theorem v61182 : checked 15 61182 = true := by decide +kernel
theorem v122366 : checked 16 122366 = true := by decide +kernel
theorem v244734 : checked 17 244734 = true := by decide +kernel
theorem v489470 : checked 18 489470 = true := by decide +kernel
theorem v978942 : checked 19 978942 = true := by decide +kernel
theorem v1957886 : checked 20 1957886 = true := by decide +kernel
theorem v3915774 : checked 21 3915774 = true := by decide +kernel
theorem v7831550 : checked 22 7831550 = true := by decide +kernel
theorem v15663102 : checked 23 15663102 = true := by decide +kernel
theorem v15663103 : checked 23 15663103 = true := by decide +kernel
theorem v7831551 : checked 22 7831551 = true := join 22 7831551 (by decide +kernel) v15663102 v15663103
theorem v3915775 : checked 21 3915775 = true := join 21 3915775 (by decide +kernel) v7831550 v7831551
theorem v1957887 : checked 20 1957887 = true := join 20 1957887 (by decide +kernel) v3915774 v3915775
theorem v978943 : checked 19 978943 = true := join 19 978943 (by decide +kernel) v1957886 v1957887
theorem v489471 : checked 18 489471 = true := join 18 489471 (by decide +kernel) v978942 v978943
theorem v244735 : checked 17 244735 = true := join 17 244735 (by decide +kernel) v489470 v489471
theorem v122367 : checked 16 122367 = true := join 16 122367 (by decide +kernel) v244734 v244735
theorem v61183 : checked 15 61183 = true := join 15 61183 (by decide +kernel) v122366 v122367
theorem v30591 : checked 14 30591 = true := join 14 30591 (by decide +kernel) v61182 v61183
theorem v15295 : checked 13 15295 = true := join 13 15295 (by decide +kernel) v30590 v30591
theorem v7647 : checked 12 7647 = true := join 12 7647 (by decide +kernel) v15294 v15295
theorem v3823 : checked 11 3823 = true := join 11 3823 (by decide +kernel) v7646 v7647
theorem v1911 : checked 10 1911 = true := join 10 1911 (by decide +kernel) v3822 v3823
theorem v955 : checked 9 955 = true := join 9 955 (by decide +kernel) v1910 v1911
theorem v477 : checked 8 477 = true := join 8 477 (by decide +kernel) v954 v955
theorem v238 : checked 7 238 = true := join 7 238 (by decide +kernel) v476 v477
theorem v956 : checked 9 956 = true := by decide +kernel
theorem v1914 : checked 10 1914 = true := by decide +kernel
theorem v3830 : checked 11 3830 = true := by decide +kernel
theorem v7662 : checked 12 7662 = true := by decide +kernel
theorem v15326 : checked 13 15326 = true := by decide +kernel
theorem v30654 : checked 14 30654 = true := by decide +kernel
theorem v61310 : checked 15 61310 = true := by decide +kernel
theorem v122622 : checked 16 122622 = true := by decide +kernel
theorem v245246 : checked 17 245246 = true := by decide +kernel
theorem v490494 : checked 18 490494 = true := by decide +kernel
theorem v980990 : checked 19 980990 = true := by decide +kernel
theorem v1961982 : checked 20 1961982 = true := by decide +kernel
theorem v3923966 : checked 21 3923966 = true := by decide +kernel
theorem v7847934 : checked 22 7847934 = true := by decide +kernel
theorem v15695870 : checked 23 15695870 = true := by decide +kernel
theorem v31391742 : checked 24 31391742 = true := by decide +kernel
theorem v31391743 : checked 24 31391743 = true := by decide +kernel
theorem v15695871 : checked 23 15695871 = true := join 23 15695871 (by decide +kernel) v31391742 v31391743
theorem v7847935 : checked 22 7847935 = true := join 22 7847935 (by decide +kernel) v15695870 v15695871
theorem v3923967 : checked 21 3923967 = true := join 21 3923967 (by decide +kernel) v7847934 v7847935
theorem v1961983 : checked 20 1961983 = true := join 20 1961983 (by decide +kernel) v3923966 v3923967
theorem v980991 : checked 19 980991 = true := join 19 980991 (by decide +kernel) v1961982 v1961983
theorem v490495 : checked 18 490495 = true := join 18 490495 (by decide +kernel) v980990 v980991
theorem v245247 : checked 17 245247 = true := join 17 245247 (by decide +kernel) v490494 v490495
theorem v122623 : checked 16 122623 = true := join 16 122623 (by decide +kernel) v245246 v245247
theorem v61311 : checked 15 61311 = true := join 15 61311 (by decide +kernel) v122622 v122623
theorem v30655 : checked 14 30655 = true := join 14 30655 (by decide +kernel) v61310 v61311
theorem v15327 : checked 13 15327 = true := join 13 15327 (by decide +kernel) v30654 v30655
theorem v7663 : checked 12 7663 = true := join 12 7663 (by decide +kernel) v15326 v15327
theorem v3831 : checked 11 3831 = true := join 11 3831 (by decide +kernel) v7662 v7663
theorem v1915 : checked 10 1915 = true := join 10 1915 (by decide +kernel) v3830 v3831
theorem v957 : checked 9 957 = true := join 9 957 (by decide +kernel) v1914 v1915
theorem v478 : checked 8 478 = true := join 8 478 (by decide +kernel) v956 v957

end Erdos789.Middle
