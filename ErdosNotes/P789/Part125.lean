import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v67092476 : checked 25 67092476 = true := by decide +kernel
theorem v134184954 : checked 26 134184954 = true := by decide +kernel
theorem v268369910 : checked 27 268369910 = true := by decide +kernel
theorem v536739822 : checked 28 536739822 = true := by decide +kernel
theorem v1073479646 : checked 29 1073479646 = true := by decide +kernel
theorem v2146959294 : checked 30 2146959294 = true := by decide +kernel
theorem v4293918590 : checked 31 4293918590 = true := by decide +kernel
theorem v8587837182 : checked 32 8587837182 = true := by decide +kernel
theorem v17175674366 : checked 33 17175674366 = true := by decide +kernel
theorem v34351348734 : checked 34 34351348734 = true := by decide +kernel
theorem v68702697470 : checked 35 68702697470 = true := by decide +kernel
theorem v137405394942 : checked 36 137405394942 = true := by decide +kernel
theorem v274810789886 : checked 37 274810789886 = true := by decide +kernel
theorem v549621579774 : checked 38 549621579774 = true := by decide +kernel
theorem v1099243159550 : checked 39 1099243159550 = true := by decide +kernel
theorem v2198486319102 : checked 40 2198486319102 = true := by decide +kernel
theorem v2198486319103 : checked 40 2198486319103 = true := by decide +kernel
theorem v1099243159551 : checked 39 1099243159551 = true := join 39 1099243159551 (by decide +kernel) v2198486319102 v2198486319103
theorem v549621579775 : checked 38 549621579775 = true := join 38 549621579775 (by decide +kernel) v1099243159550 v1099243159551
theorem v274810789887 : checked 37 274810789887 = true := join 37 274810789887 (by decide +kernel) v549621579774 v549621579775
theorem v137405394943 : checked 36 137405394943 = true := join 36 137405394943 (by decide +kernel) v274810789886 v274810789887
theorem v68702697471 : checked 35 68702697471 = true := join 35 68702697471 (by decide +kernel) v137405394942 v137405394943
theorem v34351348735 : checked 34 34351348735 = true := join 34 34351348735 (by decide +kernel) v68702697470 v68702697471
theorem v17175674367 : checked 33 17175674367 = true := join 33 17175674367 (by decide +kernel) v34351348734 v34351348735
theorem v8587837183 : checked 32 8587837183 = true := join 32 8587837183 (by decide +kernel) v17175674366 v17175674367
theorem v4293918591 : checked 31 4293918591 = true := join 31 4293918591 (by decide +kernel) v8587837182 v8587837183
theorem v2146959295 : checked 30 2146959295 = true := join 30 2146959295 (by decide +kernel) v4293918590 v4293918591
theorem v1073479647 : checked 29 1073479647 = true := join 29 1073479647 (by decide +kernel) v2146959294 v2146959295
theorem v536739823 : checked 28 536739823 = true := join 28 536739823 (by decide +kernel) v1073479646 v1073479647
theorem v268369911 : checked 27 268369911 = true := join 27 268369911 (by decide +kernel) v536739822 v536739823
theorem v134184955 : checked 26 134184955 = true := join 26 134184955 (by decide +kernel) v268369910 v268369911
theorem v67092477 : checked 25 67092477 = true := join 25 67092477 (by decide +kernel) v134184954 v134184955
theorem v33546238 : checked 24 33546238 = true := join 24 33546238 (by decide +kernel) v67092476 v67092477
theorem v134184956 : checked 26 134184956 = true := by decide +kernel
theorem v268369914 : checked 27 268369914 = true := by decide +kernel
theorem v536739830 : checked 28 536739830 = true := by decide +kernel
theorem v1073479662 : checked 29 1073479662 = true := by decide +kernel
theorem v2146959326 : checked 30 2146959326 = true := by decide +kernel
theorem v4293918654 : checked 31 4293918654 = true := by decide +kernel
theorem v8587837310 : checked 32 8587837310 = true := by decide +kernel
theorem v17175674622 : checked 33 17175674622 = true := by decide +kernel
theorem v34351349246 : checked 34 34351349246 = true := by decide +kernel
theorem v68702698494 : checked 35 68702698494 = true := by decide +kernel
theorem v137405396990 : checked 36 137405396990 = true := by decide +kernel
theorem v274810793982 : checked 37 274810793982 = true := by decide +kernel
theorem v549621587966 : checked 38 549621587966 = true := by decide +kernel
theorem v1099243175934 : checked 39 1099243175934 = true := by decide +kernel
theorem v2198486351870 : checked 40 2198486351870 = true := by decide +kernel
theorem v4396972703742 : checked 41 4396972703742 = true := by decide +kernel
theorem v8793945407486 : checked 42 8793945407486 = true := by decide +kernel
theorem v17587890814974 : checked 43 17587890814974 = true := by decide +kernel
theorem v35175781629950 : checked 44 35175781629950 = true := by decide +kernel
theorem v35175781629951 : checked 44 35175781629951 = true := by decide +kernel
theorem v17587890814975 : checked 43 17587890814975 = true := join 43 17587890814975 (by decide +kernel) v35175781629950 v35175781629951
theorem v8793945407487 : checked 42 8793945407487 = true := join 42 8793945407487 (by decide +kernel) v17587890814974 v17587890814975
theorem v4396972703743 : checked 41 4396972703743 = true := join 41 4396972703743 (by decide +kernel) v8793945407486 v8793945407487
theorem v2198486351871 : checked 40 2198486351871 = true := join 40 2198486351871 (by decide +kernel) v4396972703742 v4396972703743
theorem v1099243175935 : checked 39 1099243175935 = true := join 39 1099243175935 (by decide +kernel) v2198486351870 v2198486351871
theorem v549621587967 : checked 38 549621587967 = true := join 38 549621587967 (by decide +kernel) v1099243175934 v1099243175935
theorem v274810793983 : checked 37 274810793983 = true := join 37 274810793983 (by decide +kernel) v549621587966 v549621587967
theorem v137405396991 : checked 36 137405396991 = true := join 36 137405396991 (by decide +kernel) v274810793982 v274810793983
theorem v68702698495 : checked 35 68702698495 = true := join 35 68702698495 (by decide +kernel) v137405396990 v137405396991
theorem v34351349247 : checked 34 34351349247 = true := join 34 34351349247 (by decide +kernel) v68702698494 v68702698495
theorem v17175674623 : checked 33 17175674623 = true := join 33 17175674623 (by decide +kernel) v34351349246 v34351349247
theorem v8587837311 : checked 32 8587837311 = true := join 32 8587837311 (by decide +kernel) v17175674622 v17175674623
theorem v4293918655 : checked 31 4293918655 = true := join 31 4293918655 (by decide +kernel) v8587837310 v8587837311
theorem v2146959327 : checked 30 2146959327 = true := join 30 2146959327 (by decide +kernel) v4293918654 v4293918655
theorem v1073479663 : checked 29 1073479663 = true := join 29 1073479663 (by decide +kernel) v2146959326 v2146959327
theorem v536739831 : checked 28 536739831 = true := join 28 536739831 (by decide +kernel) v1073479662 v1073479663
theorem v268369915 : checked 27 268369915 = true := join 27 268369915 (by decide +kernel) v536739830 v536739831
theorem v134184957 : checked 26 134184957 = true := join 26 134184957 (by decide +kernel) v268369914 v268369915
theorem v67092478 : checked 25 67092478 = true := join 25 67092478 (by decide +kernel) v134184956 v134184957
theorem v268369916 : checked 27 268369916 = true := by decide +kernel
theorem v536739834 : checked 28 536739834 = true := by decide +kernel
theorem v1073479670 : checked 29 1073479670 = true := by decide +kernel
theorem v2146959342 : checked 30 2146959342 = true := by decide +kernel
theorem v4293918686 : checked 31 4293918686 = true := by decide +kernel
theorem v8587837374 : checked 32 8587837374 = true := by decide +kernel
theorem v17175674750 : checked 33 17175674750 = true := by decide +kernel
theorem v34351349502 : checked 34 34351349502 = true := by decide +kernel
theorem v68702699006 : checked 35 68702699006 = true := by decide +kernel
theorem v137405398014 : checked 36 137405398014 = true := by decide +kernel
theorem v274810796030 : checked 37 274810796030 = true := by decide +kernel
theorem v549621592062 : checked 38 549621592062 = true := by decide +kernel
theorem v1099243184126 : checked 39 1099243184126 = true := by decide +kernel
theorem v2198486368254 : checked 40 2198486368254 = true := by decide +kernel
theorem v4396972736510 : checked 41 4396972736510 = true := by decide +kernel
theorem v8793945473022 : checked 42 8793945473022 = true := by decide +kernel
theorem v8793945473023 : checked 42 8793945473023 = true := by decide +kernel
theorem v4396972736511 : checked 41 4396972736511 = true := join 41 4396972736511 (by decide +kernel) v8793945473022 v8793945473023
theorem v2198486368255 : checked 40 2198486368255 = true := join 40 2198486368255 (by decide +kernel) v4396972736510 v4396972736511
theorem v1099243184127 : checked 39 1099243184127 = true := join 39 1099243184127 (by decide +kernel) v2198486368254 v2198486368255
theorem v549621592063 : checked 38 549621592063 = true := join 38 549621592063 (by decide +kernel) v1099243184126 v1099243184127
theorem v274810796031 : checked 37 274810796031 = true := join 37 274810796031 (by decide +kernel) v549621592062 v549621592063
theorem v137405398015 : checked 36 137405398015 = true := join 36 137405398015 (by decide +kernel) v274810796030 v274810796031
theorem v68702699007 : checked 35 68702699007 = true := join 35 68702699007 (by decide +kernel) v137405398014 v137405398015
theorem v34351349503 : checked 34 34351349503 = true := join 34 34351349503 (by decide +kernel) v68702699006 v68702699007
theorem v17175674751 : checked 33 17175674751 = true := join 33 17175674751 (by decide +kernel) v34351349502 v34351349503
theorem v8587837375 : checked 32 8587837375 = true := join 32 8587837375 (by decide +kernel) v17175674750 v17175674751
theorem v4293918687 : checked 31 4293918687 = true := join 31 4293918687 (by decide +kernel) v8587837374 v8587837375
theorem v2146959343 : checked 30 2146959343 = true := join 30 2146959343 (by decide +kernel) v4293918686 v4293918687
theorem v1073479671 : checked 29 1073479671 = true := join 29 1073479671 (by decide +kernel) v2146959342 v2146959343
theorem v536739835 : checked 28 536739835 = true := join 28 536739835 (by decide +kernel) v1073479670 v1073479671
theorem v268369917 : checked 27 268369917 = true := join 27 268369917 (by decide +kernel) v536739834 v536739835
theorem v134184958 : checked 26 134184958 = true := join 26 134184958 (by decide +kernel) v268369916 v268369917
theorem v536739836 : checked 28 536739836 = true := by decide +kernel
theorem v1073479674 : checked 29 1073479674 = true := by decide +kernel
theorem v2146959350 : checked 30 2146959350 = true := by decide +kernel
theorem v4293918702 : checked 31 4293918702 = true := by decide +kernel
theorem v8587837406 : checked 32 8587837406 = true := by decide +kernel
theorem v17175674814 : checked 33 17175674814 = true := by decide +kernel
theorem v34351349630 : checked 34 34351349630 = true := by decide +kernel
theorem v68702699262 : checked 35 68702699262 = true := by decide +kernel
theorem v137405398526 : checked 36 137405398526 = true := by decide +kernel
theorem v274810797054 : checked 37 274810797054 = true := by decide +kernel
theorem v549621594110 : checked 38 549621594110 = true := by decide +kernel
theorem v1099243188222 : checked 39 1099243188222 = true := by decide +kernel
theorem v2198486376446 : checked 40 2198486376446 = true := by decide +kernel
theorem v4396972752894 : checked 41 4396972752894 = true := by decide +kernel
theorem v8793945505790 : checked 42 8793945505790 = true := by decide +kernel
theorem v17587891011582 : checked 43 17587891011582 = true := by decide +kernel
theorem v35175782023166 : checked 44 35175782023166 = true := by decide +kernel
theorem v70351564046334 : checked 45 70351564046334 = true := by decide +kernel
theorem v70351564046335 : checked 45 70351564046335 = true := by decide +kernel
theorem v35175782023167 : checked 44 35175782023167 = true := join 44 35175782023167 (by decide +kernel) v70351564046334 v70351564046335
theorem v17587891011583 : checked 43 17587891011583 = true := join 43 17587891011583 (by decide +kernel) v35175782023166 v35175782023167
theorem v8793945505791 : checked 42 8793945505791 = true := join 42 8793945505791 (by decide +kernel) v17587891011582 v17587891011583
theorem v4396972752895 : checked 41 4396972752895 = true := join 41 4396972752895 (by decide +kernel) v8793945505790 v8793945505791
theorem v2198486376447 : checked 40 2198486376447 = true := join 40 2198486376447 (by decide +kernel) v4396972752894 v4396972752895
theorem v1099243188223 : checked 39 1099243188223 = true := join 39 1099243188223 (by decide +kernel) v2198486376446 v2198486376447
theorem v549621594111 : checked 38 549621594111 = true := join 38 549621594111 (by decide +kernel) v1099243188222 v1099243188223
theorem v274810797055 : checked 37 274810797055 = true := join 37 274810797055 (by decide +kernel) v549621594110 v549621594111
theorem v137405398527 : checked 36 137405398527 = true := join 36 137405398527 (by decide +kernel) v274810797054 v274810797055
theorem v68702699263 : checked 35 68702699263 = true := join 35 68702699263 (by decide +kernel) v137405398526 v137405398527
theorem v34351349631 : checked 34 34351349631 = true := join 34 34351349631 (by decide +kernel) v68702699262 v68702699263
theorem v17175674815 : checked 33 17175674815 = true := join 33 17175674815 (by decide +kernel) v34351349630 v34351349631
theorem v8587837407 : checked 32 8587837407 = true := join 32 8587837407 (by decide +kernel) v17175674814 v17175674815
theorem v4293918703 : checked 31 4293918703 = true := join 31 4293918703 (by decide +kernel) v8587837406 v8587837407
theorem v2146959351 : checked 30 2146959351 = true := join 30 2146959351 (by decide +kernel) v4293918702 v4293918703
theorem v1073479675 : checked 29 1073479675 = true := join 29 1073479675 (by decide +kernel) v2146959350 v2146959351
theorem v536739837 : checked 28 536739837 = true := join 28 536739837 (by decide +kernel) v1073479674 v1073479675
theorem v268369918 : checked 27 268369918 = true := join 27 268369918 (by decide +kernel) v536739836 v536739837
theorem v1073479676 : checked 29 1073479676 = true := by decide +kernel
theorem v2146959354 : checked 30 2146959354 = true := by decide +kernel
theorem v4293918710 : checked 31 4293918710 = true := by decide +kernel
theorem v8587837422 : checked 32 8587837422 = true := by decide +kernel
theorem v17175674846 : checked 33 17175674846 = true := by decide +kernel
theorem v34351349694 : checked 34 34351349694 = true := by decide +kernel
theorem v68702699390 : checked 35 68702699390 = true := by decide +kernel
theorem v137405398782 : checked 36 137405398782 = true := by decide +kernel
theorem v274810797566 : checked 37 274810797566 = true := by decide +kernel
theorem v549621595134 : checked 38 549621595134 = true := by decide +kernel
theorem v1099243190270 : checked 39 1099243190270 = true := by decide +kernel
theorem v2198486380542 : checked 40 2198486380542 = true := by decide +kernel
theorem v2198486380543 : checked 40 2198486380543 = true := by decide +kernel
theorem v1099243190271 : checked 39 1099243190271 = true := join 39 1099243190271 (by decide +kernel) v2198486380542 v2198486380543
theorem v549621595135 : checked 38 549621595135 = true := join 38 549621595135 (by decide +kernel) v1099243190270 v1099243190271
theorem v274810797567 : checked 37 274810797567 = true := join 37 274810797567 (by decide +kernel) v549621595134 v549621595135
theorem v137405398783 : checked 36 137405398783 = true := join 36 137405398783 (by decide +kernel) v274810797566 v274810797567
theorem v68702699391 : checked 35 68702699391 = true := join 35 68702699391 (by decide +kernel) v137405398782 v137405398783
theorem v34351349695 : checked 34 34351349695 = true := join 34 34351349695 (by decide +kernel) v68702699390 v68702699391
theorem v17175674847 : checked 33 17175674847 = true := join 33 17175674847 (by decide +kernel) v34351349694 v34351349695
theorem v8587837423 : checked 32 8587837423 = true := join 32 8587837423 (by decide +kernel) v17175674846 v17175674847
theorem v4293918711 : checked 31 4293918711 = true := join 31 4293918711 (by decide +kernel) v8587837422 v8587837423
theorem v2146959355 : checked 30 2146959355 = true := join 30 2146959355 (by decide +kernel) v4293918710 v4293918711
theorem v1073479677 : checked 29 1073479677 = true := join 29 1073479677 (by decide +kernel) v2146959354 v2146959355
theorem v536739838 : checked 28 536739838 = true := join 28 536739838 (by decide +kernel) v1073479676 v1073479677

end Erdos789
