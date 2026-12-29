import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v8120 : checked 12 8120 = true := by decide +kernel
theorem v16242 : checked 13 16242 = true := by decide +kernel
theorem v32486 : checked 14 32486 = true := by decide +kernel
theorem v64974 : checked 15 64974 = true := by decide +kernel
theorem v129950 : checked 16 129950 = true := by decide +kernel
theorem v129951 : checked 16 129951 = true := by decide +kernel
theorem v64975 : checked 15 64975 = true := join 15 64975 (by decide +kernel) v129950 v129951
theorem v32487 : checked 14 32487 = true := join 14 32487 (by decide +kernel) v64974 v64975
theorem v16243 : checked 13 16243 = true := join 13 16243 (by decide +kernel) v32486 v32487
theorem v8121 : checked 12 8121 = true := join 12 8121 (by decide +kernel) v16242 v16243
theorem v4060 : checked 11 4060 = true := join 11 4060 (by decide +kernel) v8120 v8121
theorem v16244 : checked 13 16244 = true := by decide +kernel
theorem v32490 : checked 14 32490 = true := by decide +kernel
theorem v32491 : checked 14 32491 = true := by decide +kernel
theorem v16245 : checked 13 16245 = true := join 13 16245 (by decide +kernel) v32490 v32491
theorem v8122 : checked 12 8122 = true := join 12 8122 (by decide +kernel) v16244 v16245
theorem v16246 : checked 13 16246 = true := by decide +kernel
theorem v32494 : checked 14 32494 = true := by decide +kernel
theorem v64990 : checked 15 64990 = true := by decide +kernel
theorem v129982 : checked 16 129982 = true := by decide +kernel
theorem v259966 : checked 17 259966 = true := by decide +kernel
theorem v519934 : checked 18 519934 = true := by decide +kernel
theorem v1039870 : checked 19 1039870 = true := by decide +kernel
theorem v2079742 : checked 20 2079742 = true := by decide +kernel
theorem v4159486 : checked 21 4159486 = true := by decide +kernel
theorem v8318974 : checked 22 8318974 = true := by decide +kernel
theorem v16637950 : checked 23 16637950 = true := by decide +kernel
theorem v33275902 : checked 24 33275902 = true := by decide +kernel
theorem v66551806 : checked 25 66551806 = true := by decide +kernel
theorem v133103614 : checked 26 133103614 = true := by decide +kernel
theorem v266207230 : checked 27 266207230 = true := by decide +kernel
theorem v532414462 : checked 28 532414462 = true := by decide +kernel
theorem v1064828926 : checked 29 1064828926 = true := by decide +kernel
theorem v2129657854 : checked 30 2129657854 = true := by decide +kernel
theorem v4259315710 : checked 31 4259315710 = true := by decide +kernel
theorem v8518631422 : checked 32 8518631422 = true := by decide +kernel
theorem v17037262846 : checked 33 17037262846 = true := by decide +kernel
theorem v34074525694 : checked 34 34074525694 = true := by decide +kernel
theorem v68149051390 : checked 35 68149051390 = true := by decide +kernel
theorem v136298102782 : checked 36 136298102782 = true := by decide +kernel
theorem v272596205566 : checked 37 272596205566 = true := by decide +kernel
theorem v545192411134 : checked 38 545192411134 = true := by decide +kernel
theorem v1090384822270 : checked 39 1090384822270 = true := by decide +kernel
theorem v2180769644542 : checked 40 2180769644542 = true := by decide +kernel
theorem v4361539289086 : checked 41 4361539289086 = true := by decide +kernel
theorem v8723078578174 : checked 42 8723078578174 = true := by decide +kernel
theorem v17446157156350 : checked 43 17446157156350 = true := by decide +kernel
theorem v17446157156351 : checked 43 17446157156351 = true := by decide +kernel
theorem v8723078578175 : checked 42 8723078578175 = true := join 42 8723078578175 (by decide +kernel) v17446157156350 v17446157156351
theorem v4361539289087 : checked 41 4361539289087 = true := join 41 4361539289087 (by decide +kernel) v8723078578174 v8723078578175
theorem v2180769644543 : checked 40 2180769644543 = true := join 40 2180769644543 (by decide +kernel) v4361539289086 v4361539289087
theorem v1090384822271 : checked 39 1090384822271 = true := join 39 1090384822271 (by decide +kernel) v2180769644542 v2180769644543
theorem v545192411135 : checked 38 545192411135 = true := join 38 545192411135 (by decide +kernel) v1090384822270 v1090384822271
theorem v272596205567 : checked 37 272596205567 = true := join 37 272596205567 (by decide +kernel) v545192411134 v545192411135
theorem v136298102783 : checked 36 136298102783 = true := join 36 136298102783 (by decide +kernel) v272596205566 v272596205567
theorem v68149051391 : checked 35 68149051391 = true := join 35 68149051391 (by decide +kernel) v136298102782 v136298102783
theorem v34074525695 : checked 34 34074525695 = true := join 34 34074525695 (by decide +kernel) v68149051390 v68149051391
theorem v17037262847 : checked 33 17037262847 = true := join 33 17037262847 (by decide +kernel) v34074525694 v34074525695
theorem v8518631423 : checked 32 8518631423 = true := join 32 8518631423 (by decide +kernel) v17037262846 v17037262847
theorem v4259315711 : checked 31 4259315711 = true := join 31 4259315711 (by decide +kernel) v8518631422 v8518631423
theorem v2129657855 : checked 30 2129657855 = true := join 30 2129657855 (by decide +kernel) v4259315710 v4259315711
theorem v1064828927 : checked 29 1064828927 = true := join 29 1064828927 (by decide +kernel) v2129657854 v2129657855
theorem v532414463 : checked 28 532414463 = true := join 28 532414463 (by decide +kernel) v1064828926 v1064828927
theorem v266207231 : checked 27 266207231 = true := join 27 266207231 (by decide +kernel) v532414462 v532414463
theorem v133103615 : checked 26 133103615 = true := join 26 133103615 (by decide +kernel) v266207230 v266207231
theorem v66551807 : checked 25 66551807 = true := join 25 66551807 (by decide +kernel) v133103614 v133103615
theorem v33275903 : checked 24 33275903 = true := join 24 33275903 (by decide +kernel) v66551806 v66551807
theorem v16637951 : checked 23 16637951 = true := join 23 16637951 (by decide +kernel) v33275902 v33275903
theorem v8318975 : checked 22 8318975 = true := join 22 8318975 (by decide +kernel) v16637950 v16637951
theorem v4159487 : checked 21 4159487 = true := join 21 4159487 (by decide +kernel) v8318974 v8318975
theorem v2079743 : checked 20 2079743 = true := join 20 2079743 (by decide +kernel) v4159486 v4159487
theorem v1039871 : checked 19 1039871 = true := join 19 1039871 (by decide +kernel) v2079742 v2079743
theorem v519935 : checked 18 519935 = true := join 18 519935 (by decide +kernel) v1039870 v1039871
theorem v259967 : checked 17 259967 = true := join 17 259967 (by decide +kernel) v519934 v519935
theorem v129983 : checked 16 129983 = true := join 16 129983 (by decide +kernel) v259966 v259967
theorem v64991 : checked 15 64991 = true := join 15 64991 (by decide +kernel) v129982 v129983
theorem v32495 : checked 14 32495 = true := join 14 32495 (by decide +kernel) v64990 v64991
theorem v16247 : checked 13 16247 = true := join 13 16247 (by decide +kernel) v32494 v32495
theorem v8123 : checked 12 8123 = true := join 12 8123 (by decide +kernel) v16246 v16247
theorem v4061 : checked 11 4061 = true := join 11 4061 (by decide +kernel) v8122 v8123
theorem v2030 : checked 10 2030 = true := join 10 2030 (by decide +kernel) v4060 v4061
theorem v16248 : checked 13 16248 = true := by decide +kernel
theorem v32498 : checked 14 32498 = true := by decide +kernel
theorem v64998 : checked 15 64998 = true := by decide +kernel
theorem v129998 : checked 16 129998 = true := by decide +kernel
theorem v259998 : checked 17 259998 = true := by decide +kernel
theorem v259999 : checked 17 259999 = true := by decide +kernel
theorem v129999 : checked 16 129999 = true := join 16 129999 (by decide +kernel) v259998 v259999
theorem v64999 : checked 15 64999 = true := join 15 64999 (by decide +kernel) v129998 v129999
theorem v32499 : checked 14 32499 = true := join 14 32499 (by decide +kernel) v64998 v64999
theorem v16249 : checked 13 16249 = true := join 13 16249 (by decide +kernel) v32498 v32499
theorem v8124 : checked 12 8124 = true := join 12 8124 (by decide +kernel) v16248 v16249
theorem v16250 : checked 13 16250 = true := by decide +kernel
theorem v65004 : checked 15 65004 = true := by decide +kernel
theorem v65005 : checked 15 65005 = true := by decide +kernel
theorem v32502 : checked 14 32502 = true := join 14 32502 (by decide +kernel) v65004 v65005
theorem v65006 : checked 15 65006 = true := by decide +kernel
theorem v260028 : checked 17 260028 = true := by decide +kernel
theorem v520058 : checked 18 520058 = true := by decide +kernel
theorem v1040118 : checked 19 1040118 = true := by decide +kernel
theorem v2080238 : checked 20 2080238 = true := by decide +kernel
theorem v4160478 : checked 21 4160478 = true := by decide +kernel
theorem v4160479 : checked 21 4160479 = true := by decide +kernel
theorem v2080239 : checked 20 2080239 = true := join 20 2080239 (by decide +kernel) v4160478 v4160479
theorem v1040119 : checked 19 1040119 = true := join 19 1040119 (by decide +kernel) v2080238 v2080239
theorem v520059 : checked 18 520059 = true := join 18 520059 (by decide +kernel) v1040118 v1040119
theorem v260029 : checked 17 260029 = true := join 17 260029 (by decide +kernel) v520058 v520059
theorem v130014 : checked 16 130014 = true := join 16 130014 (by decide +kernel) v260028 v260029
theorem v260030 : checked 17 260030 = true := by decide +kernel
theorem v520062 : checked 18 520062 = true := by decide +kernel
theorem v1040126 : checked 19 1040126 = true := by decide +kernel
theorem v2080254 : checked 20 2080254 = true := by decide +kernel
theorem v4160510 : checked 21 4160510 = true := by decide +kernel
theorem v8321022 : checked 22 8321022 = true := by decide +kernel
theorem v16642046 : checked 23 16642046 = true := by decide +kernel
theorem v33284094 : checked 24 33284094 = true := by decide +kernel
theorem v66568190 : checked 25 66568190 = true := by decide +kernel
theorem v133136382 : checked 26 133136382 = true := by decide +kernel
theorem v266272766 : checked 27 266272766 = true := by decide +kernel
theorem v532545534 : checked 28 532545534 = true := by decide +kernel
theorem v1065091070 : checked 29 1065091070 = true := by decide +kernel
theorem v2130182142 : checked 30 2130182142 = true := by decide +kernel
theorem v4260364286 : checked 31 4260364286 = true := by decide +kernel
theorem v8520728574 : checked 32 8520728574 = true := by decide +kernel
theorem v17041457150 : checked 33 17041457150 = true := by decide +kernel
theorem v34082914302 : checked 34 34082914302 = true := by decide +kernel
theorem v68165828606 : checked 35 68165828606 = true := by decide +kernel
theorem v136331657214 : checked 36 136331657214 = true := by decide +kernel
theorem v272663314430 : checked 37 272663314430 = true := by decide +kernel
theorem v545326628862 : checked 38 545326628862 = true := by decide +kernel
theorem v1090653257726 : checked 39 1090653257726 = true := by decide +kernel
theorem v2181306515454 : checked 40 2181306515454 = true := by decide +kernel
theorem v4362613030910 : checked 41 4362613030910 = true := by decide +kernel
theorem v8725226061822 : checked 42 8725226061822 = true := by decide +kernel
theorem v17450452123646 : checked 43 17450452123646 = true := by decide +kernel
theorem v17450452123647 : checked 43 17450452123647 = true := by decide +kernel
theorem v8725226061823 : checked 42 8725226061823 = true := join 42 8725226061823 (by decide +kernel) v17450452123646 v17450452123647
theorem v4362613030911 : checked 41 4362613030911 = true := join 41 4362613030911 (by decide +kernel) v8725226061822 v8725226061823
theorem v2181306515455 : checked 40 2181306515455 = true := join 40 2181306515455 (by decide +kernel) v4362613030910 v4362613030911
theorem v1090653257727 : checked 39 1090653257727 = true := join 39 1090653257727 (by decide +kernel) v2181306515454 v2181306515455
theorem v545326628863 : checked 38 545326628863 = true := join 38 545326628863 (by decide +kernel) v1090653257726 v1090653257727
theorem v272663314431 : checked 37 272663314431 = true := join 37 272663314431 (by decide +kernel) v545326628862 v545326628863
theorem v136331657215 : checked 36 136331657215 = true := join 36 136331657215 (by decide +kernel) v272663314430 v272663314431
theorem v68165828607 : checked 35 68165828607 = true := join 35 68165828607 (by decide +kernel) v136331657214 v136331657215
theorem v34082914303 : checked 34 34082914303 = true := join 34 34082914303 (by decide +kernel) v68165828606 v68165828607
theorem v17041457151 : checked 33 17041457151 = true := join 33 17041457151 (by decide +kernel) v34082914302 v34082914303
theorem v8520728575 : checked 32 8520728575 = true := join 32 8520728575 (by decide +kernel) v17041457150 v17041457151
theorem v4260364287 : checked 31 4260364287 = true := join 31 4260364287 (by decide +kernel) v8520728574 v8520728575
theorem v2130182143 : checked 30 2130182143 = true := join 30 2130182143 (by decide +kernel) v4260364286 v4260364287
theorem v1065091071 : checked 29 1065091071 = true := join 29 1065091071 (by decide +kernel) v2130182142 v2130182143
theorem v532545535 : checked 28 532545535 = true := join 28 532545535 (by decide +kernel) v1065091070 v1065091071
theorem v266272767 : checked 27 266272767 = true := join 27 266272767 (by decide +kernel) v532545534 v532545535
theorem v133136383 : checked 26 133136383 = true := join 26 133136383 (by decide +kernel) v266272766 v266272767
theorem v66568191 : checked 25 66568191 = true := join 25 66568191 (by decide +kernel) v133136382 v133136383
theorem v33284095 : checked 24 33284095 = true := join 24 33284095 (by decide +kernel) v66568190 v66568191
theorem v16642047 : checked 23 16642047 = true := join 23 16642047 (by decide +kernel) v33284094 v33284095
theorem v8321023 : checked 22 8321023 = true := join 22 8321023 (by decide +kernel) v16642046 v16642047
theorem v4160511 : checked 21 4160511 = true := join 21 4160511 (by decide +kernel) v8321022 v8321023
theorem v2080255 : checked 20 2080255 = true := join 20 2080255 (by decide +kernel) v4160510 v4160511
theorem v1040127 : checked 19 1040127 = true := join 19 1040127 (by decide +kernel) v2080254 v2080255
theorem v520063 : checked 18 520063 = true := join 18 520063 (by decide +kernel) v1040126 v1040127
theorem v260031 : checked 17 260031 = true := join 17 260031 (by decide +kernel) v520062 v520063
theorem v130015 : checked 16 130015 = true := join 16 130015 (by decide +kernel) v260030 v260031
theorem v65007 : checked 15 65007 = true := join 15 65007 (by decide +kernel) v130014 v130015
theorem v32503 : checked 14 32503 = true := join 14 32503 (by decide +kernel) v65006 v65007
theorem v16251 : checked 13 16251 = true := join 13 16251 (by decide +kernel) v32502 v32503
theorem v8125 : checked 12 8125 = true := join 12 8125 (by decide +kernel) v16250 v16251
theorem v4062 : checked 11 4062 = true := join 11 4062 (by decide +kernel) v8124 v8125

end Erdos789
