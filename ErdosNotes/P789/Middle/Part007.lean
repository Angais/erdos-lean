import ErdosNotes.P789.Middle.Core

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789.Middle

theorem v244 : checked 7 244 = true := by decide +kernel
theorem v490 : checked 8 490 = true := by decide +kernel
theorem v982 : checked 9 982 = true := by decide +kernel
theorem v1966 : checked 10 1966 = true := by decide +kernel
theorem v3934 : checked 11 3934 = true := by decide +kernel
theorem v7870 : checked 12 7870 = true := by decide +kernel
theorem v15742 : checked 13 15742 = true := by decide +kernel
theorem v31486 : checked 14 31486 = true := by decide +kernel
theorem v62974 : checked 15 62974 = true := by decide +kernel
theorem v125950 : checked 16 125950 = true := by decide +kernel
theorem v251902 : checked 17 251902 = true := by decide +kernel
theorem v503806 : checked 18 503806 = true := by decide +kernel
theorem v1007614 : checked 19 1007614 = true := by decide +kernel
theorem v2015230 : checked 20 2015230 = true := by decide +kernel
theorem v4030462 : checked 21 4030462 = true := by decide +kernel
theorem v8060926 : checked 22 8060926 = true := by decide +kernel
theorem v16121854 : checked 23 16121854 = true := by decide +kernel
theorem v32243710 : checked 24 32243710 = true := by decide +kernel
theorem v64487422 : checked 25 64487422 = true := by decide +kernel
theorem v64487423 : checked 25 64487423 = true := by decide +kernel
theorem v32243711 : checked 24 32243711 = true := join 24 32243711 (by decide +kernel) v64487422 v64487423
theorem v16121855 : checked 23 16121855 = true := join 23 16121855 (by decide +kernel) v32243710 v32243711
theorem v8060927 : checked 22 8060927 = true := join 22 8060927 (by decide +kernel) v16121854 v16121855
theorem v4030463 : checked 21 4030463 = true := join 21 4030463 (by decide +kernel) v8060926 v8060927
theorem v2015231 : checked 20 2015231 = true := join 20 2015231 (by decide +kernel) v4030462 v4030463
theorem v1007615 : checked 19 1007615 = true := join 19 1007615 (by decide +kernel) v2015230 v2015231
theorem v503807 : checked 18 503807 = true := join 18 503807 (by decide +kernel) v1007614 v1007615
theorem v251903 : checked 17 251903 = true := join 17 251903 (by decide +kernel) v503806 v503807
theorem v125951 : checked 16 125951 = true := join 16 125951 (by decide +kernel) v251902 v251903
theorem v62975 : checked 15 62975 = true := join 15 62975 (by decide +kernel) v125950 v125951
theorem v31487 : checked 14 31487 = true := join 14 31487 (by decide +kernel) v62974 v62975
theorem v15743 : checked 13 15743 = true := join 13 15743 (by decide +kernel) v31486 v31487
theorem v7871 : checked 12 7871 = true := join 12 7871 (by decide +kernel) v15742 v15743
theorem v3935 : checked 11 3935 = true := join 11 3935 (by decide +kernel) v7870 v7871
theorem v1967 : checked 10 1967 = true := join 10 1967 (by decide +kernel) v3934 v3935
theorem v983 : checked 9 983 = true := join 9 983 (by decide +kernel) v1966 v1967
theorem v491 : checked 8 491 = true := join 8 491 (by decide +kernel) v982 v983
theorem v245 : checked 7 245 = true := join 7 245 (by decide +kernel) v490 v491
theorem v122 : checked 6 122 = true := join 6 122 (by decide +kernel) v244 v245
theorem v492 : checked 8 492 = true := by decide +kernel
theorem v986 : checked 9 986 = true := by decide +kernel
theorem v1974 : checked 10 1974 = true := by decide +kernel
theorem v3950 : checked 11 3950 = true := by decide +kernel
theorem v7902 : checked 12 7902 = true := by decide +kernel
theorem v15806 : checked 13 15806 = true := by decide +kernel
theorem v31614 : checked 14 31614 = true := by decide +kernel
theorem v63230 : checked 15 63230 = true := by decide +kernel
theorem v126462 : checked 16 126462 = true := by decide +kernel
theorem v252926 : checked 17 252926 = true := by decide +kernel
theorem v505854 : checked 18 505854 = true := by decide +kernel
theorem v1011710 : checked 19 1011710 = true := by decide +kernel
theorem v2023422 : checked 20 2023422 = true := by decide +kernel
theorem v4046846 : checked 21 4046846 = true := by decide +kernel
theorem v8093694 : checked 22 8093694 = true := by decide +kernel
theorem v16187390 : checked 23 16187390 = true := by decide +kernel
theorem v32374782 : checked 24 32374782 = true := by decide +kernel
theorem v64749566 : checked 25 64749566 = true := by decide +kernel
theorem v129499134 : checked 26 129499134 = true := by decide +kernel
theorem v129499135 : checked 26 129499135 = true := by decide +kernel
theorem v64749567 : checked 25 64749567 = true := join 25 64749567 (by decide +kernel) v129499134 v129499135
theorem v32374783 : checked 24 32374783 = true := join 24 32374783 (by decide +kernel) v64749566 v64749567
theorem v16187391 : checked 23 16187391 = true := join 23 16187391 (by decide +kernel) v32374782 v32374783
theorem v8093695 : checked 22 8093695 = true := join 22 8093695 (by decide +kernel) v16187390 v16187391
theorem v4046847 : checked 21 4046847 = true := join 21 4046847 (by decide +kernel) v8093694 v8093695
theorem v2023423 : checked 20 2023423 = true := join 20 2023423 (by decide +kernel) v4046846 v4046847
theorem v1011711 : checked 19 1011711 = true := join 19 1011711 (by decide +kernel) v2023422 v2023423
theorem v505855 : checked 18 505855 = true := join 18 505855 (by decide +kernel) v1011710 v1011711
theorem v252927 : checked 17 252927 = true := join 17 252927 (by decide +kernel) v505854 v505855
theorem v126463 : checked 16 126463 = true := join 16 126463 (by decide +kernel) v252926 v252927
theorem v63231 : checked 15 63231 = true := join 15 63231 (by decide +kernel) v126462 v126463
theorem v31615 : checked 14 31615 = true := join 14 31615 (by decide +kernel) v63230 v63231
theorem v15807 : checked 13 15807 = true := join 13 15807 (by decide +kernel) v31614 v31615
theorem v7903 : checked 12 7903 = true := join 12 7903 (by decide +kernel) v15806 v15807
theorem v3951 : checked 11 3951 = true := join 11 3951 (by decide +kernel) v7902 v7903
theorem v1975 : checked 10 1975 = true := join 10 1975 (by decide +kernel) v3950 v3951
theorem v987 : checked 9 987 = true := join 9 987 (by decide +kernel) v1974 v1975
theorem v493 : checked 8 493 = true := join 8 493 (by decide +kernel) v986 v987
theorem v246 : checked 7 246 = true := join 7 246 (by decide +kernel) v492 v493
theorem v988 : checked 9 988 = true := by decide +kernel
theorem v1978 : checked 10 1978 = true := by decide +kernel
theorem v3958 : checked 11 3958 = true := by decide +kernel
theorem v7918 : checked 12 7918 = true := by decide +kernel
theorem v15838 : checked 13 15838 = true := by decide +kernel
theorem v31678 : checked 14 31678 = true := by decide +kernel
theorem v63358 : checked 15 63358 = true := by decide +kernel
theorem v126718 : checked 16 126718 = true := by decide +kernel
theorem v253438 : checked 17 253438 = true := by decide +kernel
theorem v506878 : checked 18 506878 = true := by decide +kernel
theorem v1013758 : checked 19 1013758 = true := by decide +kernel
theorem v2027518 : checked 20 2027518 = true := by decide +kernel
theorem v4055038 : checked 21 4055038 = true := by decide +kernel
theorem v8110078 : checked 22 8110078 = true := by decide +kernel
theorem v16220158 : checked 23 16220158 = true := by decide +kernel
theorem v32440318 : checked 24 32440318 = true := by decide +kernel
theorem v32440319 : checked 24 32440319 = true := by decide +kernel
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
theorem v494 : checked 8 494 = true := join 8 494 (by decide +kernel) v988 v989

end Erdos789.Middle
