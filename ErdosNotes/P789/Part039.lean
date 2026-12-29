import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v3576 : checked 11 3576 = true := by decide +kernel
theorem v7154 : checked 12 7154 = true := by decide +kernel
theorem v14310 : checked 13 14310 = true := by decide +kernel
theorem v28622 : checked 14 28622 = true := by decide +kernel
theorem v57246 : checked 15 57246 = true := by decide +kernel
theorem v114494 : checked 16 114494 = true := by decide +kernel
theorem v228990 : checked 17 228990 = true := by decide +kernel
theorem v457982 : checked 18 457982 = true := by decide +kernel
theorem v915966 : checked 19 915966 = true := by decide +kernel
theorem v1831934 : checked 20 1831934 = true := by decide +kernel
theorem v3663870 : checked 21 3663870 = true := by decide +kernel
theorem v7327742 : checked 22 7327742 = true := by decide +kernel
theorem v14655486 : checked 23 14655486 = true := by decide +kernel
theorem v14655487 : checked 23 14655487 = true := by decide +kernel
theorem v7327743 : checked 22 7327743 = true := join 22 7327743 (by decide +kernel) v14655486 v14655487
theorem v3663871 : checked 21 3663871 = true := join 21 3663871 (by decide +kernel) v7327742 v7327743
theorem v1831935 : checked 20 1831935 = true := join 20 1831935 (by decide +kernel) v3663870 v3663871
theorem v915967 : checked 19 915967 = true := join 19 915967 (by decide +kernel) v1831934 v1831935
theorem v457983 : checked 18 457983 = true := join 18 457983 (by decide +kernel) v915966 v915967
theorem v228991 : checked 17 228991 = true := join 17 228991 (by decide +kernel) v457982 v457983
theorem v114495 : checked 16 114495 = true := join 16 114495 (by decide +kernel) v228990 v228991
theorem v57247 : checked 15 57247 = true := join 15 57247 (by decide +kernel) v114494 v114495
theorem v28623 : checked 14 28623 = true := join 14 28623 (by decide +kernel) v57246 v57247
theorem v14311 : checked 13 14311 = true := join 13 14311 (by decide +kernel) v28622 v28623
theorem v7155 : checked 12 7155 = true := join 12 7155 (by decide +kernel) v14310 v14311
theorem v3577 : checked 11 3577 = true := join 11 3577 (by decide +kernel) v7154 v7155
theorem v1788 : checked 10 1788 = true := join 10 1788 (by decide +kernel) v3576 v3577
theorem v7156 : checked 12 7156 = true := by decide +kernel
theorem v14314 : checked 13 14314 = true := by decide +kernel
theorem v28630 : checked 14 28630 = true := by decide +kernel
theorem v57262 : checked 15 57262 = true := by decide +kernel
theorem v114526 : checked 16 114526 = true := by decide +kernel
theorem v229054 : checked 17 229054 = true := by decide +kernel
theorem v458110 : checked 18 458110 = true := by decide +kernel
theorem v916222 : checked 19 916222 = true := by decide +kernel
theorem v1832446 : checked 20 1832446 = true := by decide +kernel
theorem v3664894 : checked 21 3664894 = true := by decide +kernel
theorem v7329790 : checked 22 7329790 = true := by decide +kernel
theorem v14659582 : checked 23 14659582 = true := by decide +kernel
theorem v14659583 : checked 23 14659583 = true := by decide +kernel
theorem v7329791 : checked 22 7329791 = true := join 22 7329791 (by decide +kernel) v14659582 v14659583
theorem v3664895 : checked 21 3664895 = true := join 21 3664895 (by decide +kernel) v7329790 v7329791
theorem v1832447 : checked 20 1832447 = true := join 20 1832447 (by decide +kernel) v3664894 v3664895
theorem v916223 : checked 19 916223 = true := join 19 916223 (by decide +kernel) v1832446 v1832447
theorem v458111 : checked 18 458111 = true := join 18 458111 (by decide +kernel) v916222 v916223
theorem v229055 : checked 17 229055 = true := join 17 229055 (by decide +kernel) v458110 v458111
theorem v114527 : checked 16 114527 = true := join 16 114527 (by decide +kernel) v229054 v229055
theorem v57263 : checked 15 57263 = true := join 15 57263 (by decide +kernel) v114526 v114527
theorem v28631 : checked 14 28631 = true := join 14 28631 (by decide +kernel) v57262 v57263
theorem v14315 : checked 13 14315 = true := join 13 14315 (by decide +kernel) v28630 v28631
theorem v7157 : checked 12 7157 = true := join 12 7157 (by decide +kernel) v14314 v14315
theorem v3578 : checked 11 3578 = true := join 11 3578 (by decide +kernel) v7156 v7157
theorem v14316 : checked 13 14316 = true := by decide +kernel
theorem v28634 : checked 14 28634 = true := by decide +kernel
theorem v57270 : checked 15 57270 = true := by decide +kernel
theorem v114542 : checked 16 114542 = true := by decide +kernel
theorem v114543 : checked 16 114543 = true := by decide +kernel
theorem v57271 : checked 15 57271 = true := join 15 57271 (by decide +kernel) v114542 v114543
theorem v28635 : checked 14 28635 = true := join 14 28635 (by decide +kernel) v57270 v57271
theorem v14317 : checked 13 14317 = true := join 13 14317 (by decide +kernel) v28634 v28635
theorem v7158 : checked 12 7158 = true := join 12 7158 (by decide +kernel) v14316 v14317
theorem v28636 : checked 14 28636 = true := by decide +kernel
theorem v57274 : checked 15 57274 = true := by decide +kernel
theorem v114550 : checked 16 114550 = true := by decide +kernel
theorem v229102 : checked 17 229102 = true := by decide +kernel
theorem v458206 : checked 18 458206 = true := by decide +kernel
theorem v916414 : checked 19 916414 = true := by decide +kernel
theorem v1832830 : checked 20 1832830 = true := by decide +kernel
theorem v1832831 : checked 20 1832831 = true := by decide +kernel
theorem v916415 : checked 19 916415 = true := join 19 916415 (by decide +kernel) v1832830 v1832831
theorem v458207 : checked 18 458207 = true := join 18 458207 (by decide +kernel) v916414 v916415
theorem v229103 : checked 17 229103 = true := join 17 229103 (by decide +kernel) v458206 v458207
theorem v114551 : checked 16 114551 = true := join 16 114551 (by decide +kernel) v229102 v229103
theorem v57275 : checked 15 57275 = true := join 15 57275 (by decide +kernel) v114550 v114551
theorem v28637 : checked 14 28637 = true := join 14 28637 (by decide +kernel) v57274 v57275
theorem v14318 : checked 13 14318 = true := join 13 14318 (by decide +kernel) v28636 v28637
theorem v57276 : checked 15 57276 = true := by decide +kernel
theorem v114554 : checked 16 114554 = true := by decide +kernel
theorem v229110 : checked 17 229110 = true := by decide +kernel
theorem v458222 : checked 18 458222 = true := by decide +kernel
theorem v916446 : checked 19 916446 = true := by decide +kernel
theorem v1832894 : checked 20 1832894 = true := by decide +kernel
theorem v3665790 : checked 21 3665790 = true := by decide +kernel
theorem v7331582 : checked 22 7331582 = true := by decide +kernel
theorem v7331583 : checked 22 7331583 = true := by decide +kernel
theorem v3665791 : checked 21 3665791 = true := join 21 3665791 (by decide +kernel) v7331582 v7331583
theorem v1832895 : checked 20 1832895 = true := join 20 1832895 (by decide +kernel) v3665790 v3665791
theorem v916447 : checked 19 916447 = true := join 19 916447 (by decide +kernel) v1832894 v1832895
theorem v458223 : checked 18 458223 = true := join 18 458223 (by decide +kernel) v916446 v916447
theorem v229111 : checked 17 229111 = true := join 17 229111 (by decide +kernel) v458222 v458223
theorem v114555 : checked 16 114555 = true := join 16 114555 (by decide +kernel) v229110 v229111
theorem v57277 : checked 15 57277 = true := join 15 57277 (by decide +kernel) v114554 v114555
theorem v28638 : checked 14 28638 = true := join 14 28638 (by decide +kernel) v57276 v57277
theorem v114556 : checked 16 114556 = true := by decide +kernel
theorem v229114 : checked 17 229114 = true := by decide +kernel
theorem v458230 : checked 18 458230 = true := by decide +kernel
theorem v916462 : checked 19 916462 = true := by decide +kernel
theorem v1832926 : checked 20 1832926 = true := by decide +kernel
theorem v1832927 : checked 20 1832927 = true := by decide +kernel
theorem v916463 : checked 19 916463 = true := join 19 916463 (by decide +kernel) v1832926 v1832927
theorem v458231 : checked 18 458231 = true := join 18 458231 (by decide +kernel) v916462 v916463
theorem v229115 : checked 17 229115 = true := join 17 229115 (by decide +kernel) v458230 v458231
theorem v114557 : checked 16 114557 = true := join 16 114557 (by decide +kernel) v229114 v229115
theorem v57278 : checked 15 57278 = true := join 15 57278 (by decide +kernel) v114556 v114557
theorem v229116 : checked 17 229116 = true := by decide +kernel
theorem v458234 : checked 18 458234 = true := by decide +kernel
theorem v916470 : checked 19 916470 = true := by decide +kernel
theorem v1832942 : checked 20 1832942 = true := by decide +kernel
theorem v3665886 : checked 21 3665886 = true := by decide +kernel
theorem v7331774 : checked 22 7331774 = true := by decide +kernel
theorem v7331775 : checked 22 7331775 = true := by decide +kernel
theorem v3665887 : checked 21 3665887 = true := join 21 3665887 (by decide +kernel) v7331774 v7331775
theorem v1832943 : checked 20 1832943 = true := join 20 1832943 (by decide +kernel) v3665886 v3665887
theorem v916471 : checked 19 916471 = true := join 19 916471 (by decide +kernel) v1832942 v1832943
theorem v458235 : checked 18 458235 = true := join 18 458235 (by decide +kernel) v916470 v916471
theorem v229117 : checked 17 229117 = true := join 17 229117 (by decide +kernel) v458234 v458235
theorem v114558 : checked 16 114558 = true := join 16 114558 (by decide +kernel) v229116 v229117
theorem v229118 : checked 17 229118 = true := by decide +kernel
theorem v916476 : checked 19 916476 = true := by decide +kernel
theorem v1832954 : checked 20 1832954 = true := by decide +kernel
theorem v3665910 : checked 21 3665910 = true := by decide +kernel
theorem v3665911 : checked 21 3665911 = true := by decide +kernel
theorem v1832955 : checked 20 1832955 = true := join 20 1832955 (by decide +kernel) v3665910 v3665911
theorem v916477 : checked 19 916477 = true := join 19 916477 (by decide +kernel) v1832954 v1832955
theorem v458238 : checked 18 458238 = true := join 18 458238 (by decide +kernel) v916476 v916477
theorem v1832956 : checked 20 1832956 = true := by decide +kernel
theorem v3665914 : checked 21 3665914 = true := by decide +kernel
theorem v7331830 : checked 22 7331830 = true := by decide +kernel
theorem v14663662 : checked 23 14663662 = true := by decide +kernel
theorem v14663663 : checked 23 14663663 = true := by decide +kernel
theorem v7331831 : checked 22 7331831 = true := join 22 7331831 (by decide +kernel) v14663662 v14663663
theorem v3665915 : checked 21 3665915 = true := join 21 3665915 (by decide +kernel) v7331830 v7331831
theorem v1832957 : checked 20 1832957 = true := join 20 1832957 (by decide +kernel) v3665914 v3665915
theorem v916478 : checked 19 916478 = true := join 19 916478 (by decide +kernel) v1832956 v1832957
theorem v3665916 : checked 21 3665916 = true := by decide +kernel
theorem v7331834 : checked 22 7331834 = true := by decide +kernel
theorem v14663670 : checked 23 14663670 = true := by decide +kernel
theorem v29327342 : checked 24 29327342 = true := by decide +kernel
theorem v58654686 : checked 25 58654686 = true := by decide +kernel
theorem v117309374 : checked 26 117309374 = true := by decide +kernel
theorem v117309375 : checked 26 117309375 = true := by decide +kernel
theorem v58654687 : checked 25 58654687 = true := join 25 58654687 (by decide +kernel) v117309374 v117309375
theorem v29327343 : checked 24 29327343 = true := join 24 29327343 (by decide +kernel) v58654686 v58654687
theorem v14663671 : checked 23 14663671 = true := join 23 14663671 (by decide +kernel) v29327342 v29327343
theorem v7331835 : checked 22 7331835 = true := join 22 7331835 (by decide +kernel) v14663670 v14663671
theorem v3665917 : checked 21 3665917 = true := join 21 3665917 (by decide +kernel) v7331834 v7331835
theorem v1832958 : checked 20 1832958 = true := join 20 1832958 (by decide +kernel) v3665916 v3665917
theorem v7331836 : checked 22 7331836 = true := by decide +kernel
theorem v14663674 : checked 23 14663674 = true := by decide +kernel
theorem v14663675 : checked 23 14663675 = true := by decide +kernel
theorem v7331837 : checked 22 7331837 = true := join 22 7331837 (by decide +kernel) v14663674 v14663675
theorem v3665918 : checked 21 3665918 = true := join 21 3665918 (by decide +kernel) v7331836 v7331837
theorem v7331838 : checked 22 7331838 = true := by decide +kernel
theorem v14663678 : checked 23 14663678 = true := by decide +kernel
theorem v29327358 : checked 24 29327358 = true := by decide +kernel
theorem v58654718 : checked 25 58654718 = true := by decide +kernel
theorem v117309438 : checked 26 117309438 = true := by decide +kernel
theorem v234618878 : checked 27 234618878 = true := by decide +kernel
theorem v469237758 : checked 28 469237758 = true := by decide +kernel
theorem v938475518 : checked 29 938475518 = true := by decide +kernel
theorem v1876951038 : checked 30 1876951038 = true := by decide +kernel
theorem v3753902078 : checked 31 3753902078 = true := by decide +kernel
theorem v7507804158 : checked 32 7507804158 = true := by decide +kernel
theorem v15015608318 : checked 33 15015608318 = true := by decide +kernel
theorem v30031216638 : checked 34 30031216638 = true := by decide +kernel
theorem v60062433278 : checked 35 60062433278 = true := by decide +kernel
theorem v120124866558 : checked 36 120124866558 = true := by decide +kernel
theorem v240249733118 : checked 37 240249733118 = true := by decide +kernel
theorem v480499466238 : checked 38 480499466238 = true := by decide +kernel
theorem v960998932478 : checked 39 960998932478 = true := by decide +kernel
theorem v1921997864958 : checked 40 1921997864958 = true := by decide +kernel
theorem v3843995729918 : checked 41 3843995729918 = true := by decide +kernel
theorem v7687991459838 : checked 42 7687991459838 = true := by decide +kernel
theorem v15375982919678 : checked 43 15375982919678 = true := by decide +kernel
theorem v30751965839358 : checked 44 30751965839358 = true := by decide +kernel
theorem v30751965839359 : checked 44 30751965839359 = true := by decide +kernel
theorem v15375982919679 : checked 43 15375982919679 = true := join 43 15375982919679 (by decide +kernel) v30751965839358 v30751965839359
theorem v7687991459839 : checked 42 7687991459839 = true := join 42 7687991459839 (by decide +kernel) v15375982919678 v15375982919679
theorem v3843995729919 : checked 41 3843995729919 = true := join 41 3843995729919 (by decide +kernel) v7687991459838 v7687991459839
theorem v1921997864959 : checked 40 1921997864959 = true := join 40 1921997864959 (by decide +kernel) v3843995729918 v3843995729919
theorem v960998932479 : checked 39 960998932479 = true := join 39 960998932479 (by decide +kernel) v1921997864958 v1921997864959
theorem v480499466239 : checked 38 480499466239 = true := join 38 480499466239 (by decide +kernel) v960998932478 v960998932479
theorem v240249733119 : checked 37 240249733119 = true := join 37 240249733119 (by decide +kernel) v480499466238 v480499466239
theorem v120124866559 : checked 36 120124866559 = true := join 36 120124866559 (by decide +kernel) v240249733118 v240249733119
theorem v60062433279 : checked 35 60062433279 = true := join 35 60062433279 (by decide +kernel) v120124866558 v120124866559
theorem v30031216639 : checked 34 30031216639 = true := join 34 30031216639 (by decide +kernel) v60062433278 v60062433279
theorem v15015608319 : checked 33 15015608319 = true := join 33 15015608319 (by decide +kernel) v30031216638 v30031216639
theorem v7507804159 : checked 32 7507804159 = true := join 32 7507804159 (by decide +kernel) v15015608318 v15015608319
theorem v3753902079 : checked 31 3753902079 = true := join 31 3753902079 (by decide +kernel) v7507804158 v7507804159
theorem v1876951039 : checked 30 1876951039 = true := join 30 1876951039 (by decide +kernel) v3753902078 v3753902079
theorem v938475519 : checked 29 938475519 = true := join 29 938475519 (by decide +kernel) v1876951038 v1876951039
theorem v469237759 : checked 28 469237759 = true := join 28 469237759 (by decide +kernel) v938475518 v938475519
theorem v234618879 : checked 27 234618879 = true := join 27 234618879 (by decide +kernel) v469237758 v469237759
theorem v117309439 : checked 26 117309439 = true := join 26 117309439 (by decide +kernel) v234618878 v234618879
theorem v58654719 : checked 25 58654719 = true := join 25 58654719 (by decide +kernel) v117309438 v117309439
theorem v29327359 : checked 24 29327359 = true := join 24 29327359 (by decide +kernel) v58654718 v58654719
theorem v14663679 : checked 23 14663679 = true := join 23 14663679 (by decide +kernel) v29327358 v29327359
theorem v7331839 : checked 22 7331839 = true := join 22 7331839 (by decide +kernel) v14663678 v14663679
theorem v3665919 : checked 21 3665919 = true := join 21 3665919 (by decide +kernel) v7331838 v7331839
theorem v1832959 : checked 20 1832959 = true := join 20 1832959 (by decide +kernel) v3665918 v3665919
theorem v916479 : checked 19 916479 = true := join 19 916479 (by decide +kernel) v1832958 v1832959
theorem v458239 : checked 18 458239 = true := join 18 458239 (by decide +kernel) v916478 v916479
theorem v229119 : checked 17 229119 = true := join 17 229119 (by decide +kernel) v458238 v458239
theorem v114559 : checked 16 114559 = true := join 16 114559 (by decide +kernel) v229118 v229119
theorem v57279 : checked 15 57279 = true := join 15 57279 (by decide +kernel) v114558 v114559
theorem v28639 : checked 14 28639 = true := join 14 28639 (by decide +kernel) v57278 v57279
theorem v14319 : checked 13 14319 = true := join 13 14319 (by decide +kernel) v28638 v28639
theorem v7159 : checked 12 7159 = true := join 12 7159 (by decide +kernel) v14318 v14319
theorem v3579 : checked 11 3579 = true := join 11 3579 (by decide +kernel) v7158 v7159
theorem v1789 : checked 10 1789 = true := join 10 1789 (by decide +kernel) v3578 v3579
theorem v894 : checked 9 894 = true := join 9 894 (by decide +kernel) v1788 v1789

end Erdos789
