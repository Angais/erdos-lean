import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v16775164 : checked 23 16775164 = true := by decide +kernel
theorem v33550330 : checked 24 33550330 = true := by decide +kernel
theorem v67100662 : checked 25 67100662 = true := by decide +kernel
theorem v134201326 : checked 26 134201326 = true := by decide +kernel
theorem v268402654 : checked 27 268402654 = true := by decide +kernel
theorem v536805310 : checked 28 536805310 = true := by decide +kernel
theorem v1073610622 : checked 29 1073610622 = true := by decide +kernel
theorem v2147221246 : checked 30 2147221246 = true := by decide +kernel
theorem v4294442494 : checked 31 4294442494 = true := by decide +kernel
theorem v8588884990 : checked 32 8588884990 = true := by decide +kernel
theorem v17177769982 : checked 33 17177769982 = true := by decide +kernel
theorem v34355539966 : checked 34 34355539966 = true := by decide +kernel
theorem v68711079934 : checked 35 68711079934 = true := by decide +kernel
theorem v137422159870 : checked 36 137422159870 = true := by decide +kernel
theorem v274844319742 : checked 37 274844319742 = true := by decide +kernel
theorem v549688639486 : checked 38 549688639486 = true := by decide +kernel
theorem v549688639487 : checked 38 549688639487 = true := by decide +kernel
theorem v274844319743 : checked 37 274844319743 = true := join 37 274844319743 (by decide +kernel) v549688639486 v549688639487
theorem v137422159871 : checked 36 137422159871 = true := join 36 137422159871 (by decide +kernel) v274844319742 v274844319743
theorem v68711079935 : checked 35 68711079935 = true := join 35 68711079935 (by decide +kernel) v137422159870 v137422159871
theorem v34355539967 : checked 34 34355539967 = true := join 34 34355539967 (by decide +kernel) v68711079934 v68711079935
theorem v17177769983 : checked 33 17177769983 = true := join 33 17177769983 (by decide +kernel) v34355539966 v34355539967
theorem v8588884991 : checked 32 8588884991 = true := join 32 8588884991 (by decide +kernel) v17177769982 v17177769983
theorem v4294442495 : checked 31 4294442495 = true := join 31 4294442495 (by decide +kernel) v8588884990 v8588884991
theorem v2147221247 : checked 30 2147221247 = true := join 30 2147221247 (by decide +kernel) v4294442494 v4294442495
theorem v1073610623 : checked 29 1073610623 = true := join 29 1073610623 (by decide +kernel) v2147221246 v2147221247
theorem v536805311 : checked 28 536805311 = true := join 28 536805311 (by decide +kernel) v1073610622 v1073610623
theorem v268402655 : checked 27 268402655 = true := join 27 268402655 (by decide +kernel) v536805310 v536805311
theorem v134201327 : checked 26 134201327 = true := join 26 134201327 (by decide +kernel) v268402654 v268402655
theorem v67100663 : checked 25 67100663 = true := join 25 67100663 (by decide +kernel) v134201326 v134201327
theorem v33550331 : checked 24 33550331 = true := join 24 33550331 (by decide +kernel) v67100662 v67100663
theorem v16775165 : checked 23 16775165 = true := join 23 16775165 (by decide +kernel) v33550330 v33550331
theorem v8387582 : checked 22 8387582 = true := join 22 8387582 (by decide +kernel) v16775164 v16775165
theorem v33550332 : checked 24 33550332 = true := by decide +kernel
theorem v67100666 : checked 25 67100666 = true := by decide +kernel
theorem v134201334 : checked 26 134201334 = true := by decide +kernel
theorem v268402670 : checked 27 268402670 = true := by decide +kernel
theorem v536805342 : checked 28 536805342 = true := by decide +kernel
theorem v1073610686 : checked 29 1073610686 = true := by decide +kernel
theorem v2147221374 : checked 30 2147221374 = true := by decide +kernel
theorem v4294442750 : checked 31 4294442750 = true := by decide +kernel
theorem v8588885502 : checked 32 8588885502 = true := by decide +kernel
theorem v17177771006 : checked 33 17177771006 = true := by decide +kernel
theorem v34355542014 : checked 34 34355542014 = true := by decide +kernel
theorem v68711084030 : checked 35 68711084030 = true := by decide +kernel
theorem v137422168062 : checked 36 137422168062 = true := by decide +kernel
theorem v274844336126 : checked 37 274844336126 = true := by decide +kernel
theorem v549688672254 : checked 38 549688672254 = true := by decide +kernel
theorem v1099377344510 : checked 39 1099377344510 = true := by decide +kernel
theorem v2198754689022 : checked 40 2198754689022 = true := by decide +kernel
theorem v4397509378046 : checked 41 4397509378046 = true := by decide +kernel
theorem v4397509378047 : checked 41 4397509378047 = true := by decide +kernel
theorem v2198754689023 : checked 40 2198754689023 = true := join 40 2198754689023 (by decide +kernel) v4397509378046 v4397509378047
theorem v1099377344511 : checked 39 1099377344511 = true := join 39 1099377344511 (by decide +kernel) v2198754689022 v2198754689023
theorem v549688672255 : checked 38 549688672255 = true := join 38 549688672255 (by decide +kernel) v1099377344510 v1099377344511
theorem v274844336127 : checked 37 274844336127 = true := join 37 274844336127 (by decide +kernel) v549688672254 v549688672255
theorem v137422168063 : checked 36 137422168063 = true := join 36 137422168063 (by decide +kernel) v274844336126 v274844336127
theorem v68711084031 : checked 35 68711084031 = true := join 35 68711084031 (by decide +kernel) v137422168062 v137422168063
theorem v34355542015 : checked 34 34355542015 = true := join 34 34355542015 (by decide +kernel) v68711084030 v68711084031
theorem v17177771007 : checked 33 17177771007 = true := join 33 17177771007 (by decide +kernel) v34355542014 v34355542015
theorem v8588885503 : checked 32 8588885503 = true := join 32 8588885503 (by decide +kernel) v17177771006 v17177771007
theorem v4294442751 : checked 31 4294442751 = true := join 31 4294442751 (by decide +kernel) v8588885502 v8588885503
theorem v2147221375 : checked 30 2147221375 = true := join 30 2147221375 (by decide +kernel) v4294442750 v4294442751
theorem v1073610687 : checked 29 1073610687 = true := join 29 1073610687 (by decide +kernel) v2147221374 v2147221375
theorem v536805343 : checked 28 536805343 = true := join 28 536805343 (by decide +kernel) v1073610686 v1073610687
theorem v268402671 : checked 27 268402671 = true := join 27 268402671 (by decide +kernel) v536805342 v536805343
theorem v134201335 : checked 26 134201335 = true := join 26 134201335 (by decide +kernel) v268402670 v268402671
theorem v67100667 : checked 25 67100667 = true := join 25 67100667 (by decide +kernel) v134201334 v134201335
theorem v33550333 : checked 24 33550333 = true := join 24 33550333 (by decide +kernel) v67100666 v67100667
theorem v16775166 : checked 23 16775166 = true := join 23 16775166 (by decide +kernel) v33550332 v33550333
theorem v67100668 : checked 25 67100668 = true := by decide +kernel
theorem v134201338 : checked 26 134201338 = true := by decide +kernel
theorem v268402678 : checked 27 268402678 = true := by decide +kernel
theorem v536805358 : checked 28 536805358 = true := by decide +kernel
theorem v1073610718 : checked 29 1073610718 = true := by decide +kernel
theorem v2147221438 : checked 30 2147221438 = true := by decide +kernel
theorem v4294442878 : checked 31 4294442878 = true := by decide +kernel
theorem v8588885758 : checked 32 8588885758 = true := by decide +kernel
theorem v17177771518 : checked 33 17177771518 = true := by decide +kernel
theorem v34355543038 : checked 34 34355543038 = true := by decide +kernel
theorem v68711086078 : checked 35 68711086078 = true := by decide +kernel
theorem v137422172158 : checked 36 137422172158 = true := by decide +kernel
theorem v274844344318 : checked 37 274844344318 = true := by decide +kernel
theorem v549688688638 : checked 38 549688688638 = true := by decide +kernel
theorem v1099377377278 : checked 39 1099377377278 = true := by decide +kernel
theorem v2198754754558 : checked 40 2198754754558 = true := by decide +kernel
theorem v2198754754559 : checked 40 2198754754559 = true := by decide +kernel
theorem v1099377377279 : checked 39 1099377377279 = true := join 39 1099377377279 (by decide +kernel) v2198754754558 v2198754754559
theorem v549688688639 : checked 38 549688688639 = true := join 38 549688688639 (by decide +kernel) v1099377377278 v1099377377279
theorem v274844344319 : checked 37 274844344319 = true := join 37 274844344319 (by decide +kernel) v549688688638 v549688688639
theorem v137422172159 : checked 36 137422172159 = true := join 36 137422172159 (by decide +kernel) v274844344318 v274844344319
theorem v68711086079 : checked 35 68711086079 = true := join 35 68711086079 (by decide +kernel) v137422172158 v137422172159
theorem v34355543039 : checked 34 34355543039 = true := join 34 34355543039 (by decide +kernel) v68711086078 v68711086079
theorem v17177771519 : checked 33 17177771519 = true := join 33 17177771519 (by decide +kernel) v34355543038 v34355543039
theorem v8588885759 : checked 32 8588885759 = true := join 32 8588885759 (by decide +kernel) v17177771518 v17177771519
theorem v4294442879 : checked 31 4294442879 = true := join 31 4294442879 (by decide +kernel) v8588885758 v8588885759
theorem v2147221439 : checked 30 2147221439 = true := join 30 2147221439 (by decide +kernel) v4294442878 v4294442879
theorem v1073610719 : checked 29 1073610719 = true := join 29 1073610719 (by decide +kernel) v2147221438 v2147221439
theorem v536805359 : checked 28 536805359 = true := join 28 536805359 (by decide +kernel) v1073610718 v1073610719
theorem v268402679 : checked 27 268402679 = true := join 27 268402679 (by decide +kernel) v536805358 v536805359
theorem v134201339 : checked 26 134201339 = true := join 26 134201339 (by decide +kernel) v268402678 v268402679
theorem v67100669 : checked 25 67100669 = true := join 25 67100669 (by decide +kernel) v134201338 v134201339
theorem v33550334 : checked 24 33550334 = true := join 24 33550334 (by decide +kernel) v67100668 v67100669
theorem v134201340 : checked 26 134201340 = true := by decide +kernel
theorem v268402682 : checked 27 268402682 = true := by decide +kernel
theorem v536805366 : checked 28 536805366 = true := by decide +kernel
theorem v1073610734 : checked 29 1073610734 = true := by decide +kernel
theorem v2147221470 : checked 30 2147221470 = true := by decide +kernel
theorem v4294442942 : checked 31 4294442942 = true := by decide +kernel
theorem v8588885886 : checked 32 8588885886 = true := by decide +kernel
theorem v17177771774 : checked 33 17177771774 = true := by decide +kernel
theorem v34355543550 : checked 34 34355543550 = true := by decide +kernel
theorem v68711087102 : checked 35 68711087102 = true := by decide +kernel
theorem v137422174206 : checked 36 137422174206 = true := by decide +kernel
theorem v274844348414 : checked 37 274844348414 = true := by decide +kernel
theorem v549688696830 : checked 38 549688696830 = true := by decide +kernel
theorem v1099377393662 : checked 39 1099377393662 = true := by decide +kernel
theorem v2198754787326 : checked 40 2198754787326 = true := by decide +kernel
theorem v4397509574654 : checked 41 4397509574654 = true := by decide +kernel
theorem v8795019149310 : checked 42 8795019149310 = true := by decide +kernel
theorem v8795019149311 : checked 42 8795019149311 = true := by decide +kernel
theorem v4397509574655 : checked 41 4397509574655 = true := join 41 4397509574655 (by decide +kernel) v8795019149310 v8795019149311
theorem v2198754787327 : checked 40 2198754787327 = true := join 40 2198754787327 (by decide +kernel) v4397509574654 v4397509574655
theorem v1099377393663 : checked 39 1099377393663 = true := join 39 1099377393663 (by decide +kernel) v2198754787326 v2198754787327
theorem v549688696831 : checked 38 549688696831 = true := join 38 549688696831 (by decide +kernel) v1099377393662 v1099377393663
theorem v274844348415 : checked 37 274844348415 = true := join 37 274844348415 (by decide +kernel) v549688696830 v549688696831
theorem v137422174207 : checked 36 137422174207 = true := join 36 137422174207 (by decide +kernel) v274844348414 v274844348415
theorem v68711087103 : checked 35 68711087103 = true := join 35 68711087103 (by decide +kernel) v137422174206 v137422174207
theorem v34355543551 : checked 34 34355543551 = true := join 34 34355543551 (by decide +kernel) v68711087102 v68711087103
theorem v17177771775 : checked 33 17177771775 = true := join 33 17177771775 (by decide +kernel) v34355543550 v34355543551
theorem v8588885887 : checked 32 8588885887 = true := join 32 8588885887 (by decide +kernel) v17177771774 v17177771775
theorem v4294442943 : checked 31 4294442943 = true := join 31 4294442943 (by decide +kernel) v8588885886 v8588885887
theorem v2147221471 : checked 30 2147221471 = true := join 30 2147221471 (by decide +kernel) v4294442942 v4294442943
theorem v1073610735 : checked 29 1073610735 = true := join 29 1073610735 (by decide +kernel) v2147221470 v2147221471
theorem v536805367 : checked 28 536805367 = true := join 28 536805367 (by decide +kernel) v1073610734 v1073610735
theorem v268402683 : checked 27 268402683 = true := join 27 268402683 (by decide +kernel) v536805366 v536805367
theorem v134201341 : checked 26 134201341 = true := join 26 134201341 (by decide +kernel) v268402682 v268402683
theorem v67100670 : checked 25 67100670 = true := join 25 67100670 (by decide +kernel) v134201340 v134201341
theorem v268402684 : checked 27 268402684 = true := by decide +kernel
theorem v536805370 : checked 28 536805370 = true := by decide +kernel
theorem v1073610742 : checked 29 1073610742 = true := by decide +kernel
theorem v2147221486 : checked 30 2147221486 = true := by decide +kernel
theorem v4294442974 : checked 31 4294442974 = true := by decide +kernel
theorem v8588885950 : checked 32 8588885950 = true := by decide +kernel
theorem v17177771902 : checked 33 17177771902 = true := by decide +kernel
theorem v34355543806 : checked 34 34355543806 = true := by decide +kernel
theorem v68711087614 : checked 35 68711087614 = true := by decide +kernel
theorem v137422175230 : checked 36 137422175230 = true := by decide +kernel
theorem v274844350462 : checked 37 274844350462 = true := by decide +kernel
theorem v549688700926 : checked 38 549688700926 = true := by decide +kernel
theorem v1099377401854 : checked 39 1099377401854 = true := by decide +kernel
theorem v2198754803710 : checked 40 2198754803710 = true := by decide +kernel
theorem v2198754803711 : checked 40 2198754803711 = true := by decide +kernel
theorem v1099377401855 : checked 39 1099377401855 = true := join 39 1099377401855 (by decide +kernel) v2198754803710 v2198754803711
theorem v549688700927 : checked 38 549688700927 = true := join 38 549688700927 (by decide +kernel) v1099377401854 v1099377401855
theorem v274844350463 : checked 37 274844350463 = true := join 37 274844350463 (by decide +kernel) v549688700926 v549688700927
theorem v137422175231 : checked 36 137422175231 = true := join 36 137422175231 (by decide +kernel) v274844350462 v274844350463
theorem v68711087615 : checked 35 68711087615 = true := join 35 68711087615 (by decide +kernel) v137422175230 v137422175231
theorem v34355543807 : checked 34 34355543807 = true := join 34 34355543807 (by decide +kernel) v68711087614 v68711087615
theorem v17177771903 : checked 33 17177771903 = true := join 33 17177771903 (by decide +kernel) v34355543806 v34355543807
theorem v8588885951 : checked 32 8588885951 = true := join 32 8588885951 (by decide +kernel) v17177771902 v17177771903
theorem v4294442975 : checked 31 4294442975 = true := join 31 4294442975 (by decide +kernel) v8588885950 v8588885951
theorem v2147221487 : checked 30 2147221487 = true := join 30 2147221487 (by decide +kernel) v4294442974 v4294442975
theorem v1073610743 : checked 29 1073610743 = true := join 29 1073610743 (by decide +kernel) v2147221486 v2147221487
theorem v536805371 : checked 28 536805371 = true := join 28 536805371 (by decide +kernel) v1073610742 v1073610743
theorem v268402685 : checked 27 268402685 = true := join 27 268402685 (by decide +kernel) v536805370 v536805371
theorem v134201342 : checked 26 134201342 = true := join 26 134201342 (by decide +kernel) v268402684 v268402685

end Erdos789
