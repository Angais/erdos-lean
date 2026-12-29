import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v458744 : checked 18 458744 = true := by decide +kernel
theorem v917490 : checked 19 917490 = true := by decide +kernel
theorem v1834982 : checked 20 1834982 = true := by decide +kernel
theorem v3669966 : checked 21 3669966 = true := by decide +kernel
theorem v3669967 : checked 21 3669967 = true := by decide +kernel
theorem v1834983 : checked 20 1834983 = true := join 20 1834983 (by decide +kernel) v3669966 v3669967
theorem v917491 : checked 19 917491 = true := join 19 917491 (by decide +kernel) v1834982 v1834983
theorem v458745 : checked 18 458745 = true := join 18 458745 (by decide +kernel) v917490 v917491
theorem v229372 : checked 17 229372 = true := join 17 229372 (by decide +kernel) v458744 v458745
theorem v458746 : checked 18 458746 = true := by decide +kernel
theorem v1834988 : checked 20 1834988 = true := by decide +kernel
theorem v3669978 : checked 21 3669978 = true := by decide +kernel
theorem v7339958 : checked 22 7339958 = true := by decide +kernel
theorem v14679918 : checked 23 14679918 = true := by decide +kernel
theorem v29359838 : checked 24 29359838 = true := by decide +kernel
theorem v29359839 : checked 24 29359839 = true := by decide +kernel
theorem v14679919 : checked 23 14679919 = true := join 23 14679919 (by decide +kernel) v29359838 v29359839
theorem v7339959 : checked 22 7339959 = true := join 22 7339959 (by decide +kernel) v14679918 v14679919
theorem v3669979 : checked 21 3669979 = true := join 21 3669979 (by decide +kernel) v7339958 v7339959
theorem v1834989 : checked 20 1834989 = true := join 20 1834989 (by decide +kernel) v3669978 v3669979
theorem v917494 : checked 19 917494 = true := join 19 917494 (by decide +kernel) v1834988 v1834989
theorem v3669980 : checked 21 3669980 = true := by decide +kernel
theorem v3669981 : checked 21 3669981 = true := by decide +kernel
theorem v1834990 : checked 20 1834990 = true := join 20 1834990 (by decide +kernel) v3669980 v3669981
theorem v3669982 : checked 21 3669982 = true := by decide +kernel
theorem v14679932 : checked 23 14679932 = true := by decide +kernel
theorem v29359866 : checked 24 29359866 = true := by decide +kernel
theorem v58719734 : checked 25 58719734 = true := by decide +kernel
theorem v117439470 : checked 26 117439470 = true := by decide +kernel
theorem v117439471 : checked 26 117439471 = true := by decide +kernel
theorem v58719735 : checked 25 58719735 = true := join 25 58719735 (by decide +kernel) v117439470 v117439471
theorem v29359867 : checked 24 29359867 = true := join 24 29359867 (by decide +kernel) v58719734 v58719735
theorem v14679933 : checked 23 14679933 = true := join 23 14679933 (by decide +kernel) v29359866 v29359867
theorem v7339966 : checked 22 7339966 = true := join 22 7339966 (by decide +kernel) v14679932 v14679933
theorem v14679934 : checked 23 14679934 = true := by decide +kernel
theorem v29359870 : checked 24 29359870 = true := by decide +kernel
theorem v58719742 : checked 25 58719742 = true := by decide +kernel
theorem v117439486 : checked 26 117439486 = true := by decide +kernel
theorem v234878974 : checked 27 234878974 = true := by decide +kernel
theorem v469757950 : checked 28 469757950 = true := by decide +kernel
theorem v939515902 : checked 29 939515902 = true := by decide +kernel
theorem v1879031806 : checked 30 1879031806 = true := by decide +kernel
theorem v3758063614 : checked 31 3758063614 = true := by decide +kernel
theorem v7516127230 : checked 32 7516127230 = true := by decide +kernel
theorem v15032254462 : checked 33 15032254462 = true := by decide +kernel
theorem v30064508926 : checked 34 30064508926 = true := by decide +kernel
theorem v60129017854 : checked 35 60129017854 = true := by decide +kernel
theorem v120258035710 : checked 36 120258035710 = true := by decide +kernel
theorem v240516071422 : checked 37 240516071422 = true := by decide +kernel
theorem v481032142846 : checked 38 481032142846 = true := by decide +kernel
theorem v962064285694 : checked 39 962064285694 = true := by decide +kernel
theorem v1924128571390 : checked 40 1924128571390 = true := by decide +kernel
theorem v3848257142782 : checked 41 3848257142782 = true := by decide +kernel
theorem v7696514285566 : checked 42 7696514285566 = true := by decide +kernel
theorem v15393028571134 : checked 43 15393028571134 = true := by decide +kernel
theorem v30786057142270 : checked 44 30786057142270 = true := by decide +kernel
theorem v30786057142271 : checked 44 30786057142271 = true := by decide +kernel
theorem v15393028571135 : checked 43 15393028571135 = true := join 43 15393028571135 (by decide +kernel) v30786057142270 v30786057142271
theorem v7696514285567 : checked 42 7696514285567 = true := join 42 7696514285567 (by decide +kernel) v15393028571134 v15393028571135
theorem v3848257142783 : checked 41 3848257142783 = true := join 41 3848257142783 (by decide +kernel) v7696514285566 v7696514285567
theorem v1924128571391 : checked 40 1924128571391 = true := join 40 1924128571391 (by decide +kernel) v3848257142782 v3848257142783
theorem v962064285695 : checked 39 962064285695 = true := join 39 962064285695 (by decide +kernel) v1924128571390 v1924128571391
theorem v481032142847 : checked 38 481032142847 = true := join 38 481032142847 (by decide +kernel) v962064285694 v962064285695
theorem v240516071423 : checked 37 240516071423 = true := join 37 240516071423 (by decide +kernel) v481032142846 v481032142847
theorem v120258035711 : checked 36 120258035711 = true := join 36 120258035711 (by decide +kernel) v240516071422 v240516071423
theorem v60129017855 : checked 35 60129017855 = true := join 35 60129017855 (by decide +kernel) v120258035710 v120258035711
theorem v30064508927 : checked 34 30064508927 = true := join 34 30064508927 (by decide +kernel) v60129017854 v60129017855
theorem v15032254463 : checked 33 15032254463 = true := join 33 15032254463 (by decide +kernel) v30064508926 v30064508927
theorem v7516127231 : checked 32 7516127231 = true := join 32 7516127231 (by decide +kernel) v15032254462 v15032254463
theorem v3758063615 : checked 31 3758063615 = true := join 31 3758063615 (by decide +kernel) v7516127230 v7516127231
theorem v1879031807 : checked 30 1879031807 = true := join 30 1879031807 (by decide +kernel) v3758063614 v3758063615
theorem v939515903 : checked 29 939515903 = true := join 29 939515903 (by decide +kernel) v1879031806 v1879031807
theorem v469757951 : checked 28 469757951 = true := join 28 469757951 (by decide +kernel) v939515902 v939515903
theorem v234878975 : checked 27 234878975 = true := join 27 234878975 (by decide +kernel) v469757950 v469757951
theorem v117439487 : checked 26 117439487 = true := join 26 117439487 (by decide +kernel) v234878974 v234878975
theorem v58719743 : checked 25 58719743 = true := join 25 58719743 (by decide +kernel) v117439486 v117439487
theorem v29359871 : checked 24 29359871 = true := join 24 29359871 (by decide +kernel) v58719742 v58719743
theorem v14679935 : checked 23 14679935 = true := join 23 14679935 (by decide +kernel) v29359870 v29359871
theorem v7339967 : checked 22 7339967 = true := join 22 7339967 (by decide +kernel) v14679934 v14679935
theorem v3669983 : checked 21 3669983 = true := join 21 3669983 (by decide +kernel) v7339966 v7339967
theorem v1834991 : checked 20 1834991 = true := join 20 1834991 (by decide +kernel) v3669982 v3669983
theorem v917495 : checked 19 917495 = true := join 19 917495 (by decide +kernel) v1834990 v1834991
theorem v458747 : checked 18 458747 = true := join 18 458747 (by decide +kernel) v917494 v917495
theorem v229373 : checked 17 229373 = true := join 17 229373 (by decide +kernel) v458746 v458747
theorem v114686 : checked 16 114686 = true := join 16 114686 (by decide +kernel) v229372 v229373
theorem v917496 : checked 19 917496 = true := by decide +kernel
theorem v917497 : checked 19 917497 = true := by decide +kernel
theorem v458748 : checked 18 458748 = true := join 18 458748 (by decide +kernel) v917496 v917497
theorem v1834996 : checked 20 1834996 = true := by decide +kernel
theorem v3669994 : checked 21 3669994 = true := by decide +kernel
theorem v7339990 : checked 22 7339990 = true := by decide +kernel
theorem v14679982 : checked 23 14679982 = true := by decide +kernel
theorem v29359966 : checked 24 29359966 = true := by decide +kernel
theorem v29359967 : checked 24 29359967 = true := by decide +kernel
theorem v14679983 : checked 23 14679983 = true := join 23 14679983 (by decide +kernel) v29359966 v29359967
theorem v7339991 : checked 22 7339991 = true := join 22 7339991 (by decide +kernel) v14679982 v14679983
theorem v3669995 : checked 21 3669995 = true := join 21 3669995 (by decide +kernel) v7339990 v7339991
theorem v1834997 : checked 20 1834997 = true := join 20 1834997 (by decide +kernel) v3669994 v3669995
theorem v917498 : checked 19 917498 = true := join 19 917498 (by decide +kernel) v1834996 v1834997
theorem v3669996 : checked 21 3669996 = true := by decide +kernel
theorem v7339994 : checked 22 7339994 = true := by decide +kernel
theorem v14679990 : checked 23 14679990 = true := by decide +kernel
theorem v29359982 : checked 24 29359982 = true := by decide +kernel
theorem v58719966 : checked 25 58719966 = true := by decide +kernel
theorem v117439934 : checked 26 117439934 = true := by decide +kernel
theorem v234879870 : checked 27 234879870 = true := by decide +kernel
theorem v234879871 : checked 27 234879871 = true := by decide +kernel
theorem v117439935 : checked 26 117439935 = true := join 26 117439935 (by decide +kernel) v234879870 v234879871
theorem v58719967 : checked 25 58719967 = true := join 25 58719967 (by decide +kernel) v117439934 v117439935
theorem v29359983 : checked 24 29359983 = true := join 24 29359983 (by decide +kernel) v58719966 v58719967
theorem v14679991 : checked 23 14679991 = true := join 23 14679991 (by decide +kernel) v29359982 v29359983
theorem v7339995 : checked 22 7339995 = true := join 22 7339995 (by decide +kernel) v14679990 v14679991
theorem v3669997 : checked 21 3669997 = true := join 21 3669997 (by decide +kernel) v7339994 v7339995
theorem v1834998 : checked 20 1834998 = true := join 20 1834998 (by decide +kernel) v3669996 v3669997
theorem v7339996 : checked 22 7339996 = true := by decide +kernel
theorem v7339997 : checked 22 7339997 = true := by decide +kernel
theorem v3669998 : checked 21 3669998 = true := join 21 3669998 (by decide +kernel) v7339996 v7339997
theorem v14679996 : checked 23 14679996 = true := by decide +kernel
theorem v29359994 : checked 24 29359994 = true := by decide +kernel
theorem v58719990 : checked 25 58719990 = true := by decide +kernel
theorem v58719991 : checked 25 58719991 = true := by decide +kernel
theorem v29359995 : checked 24 29359995 = true := join 24 29359995 (by decide +kernel) v58719990 v58719991
theorem v14679997 : checked 23 14679997 = true := join 23 14679997 (by decide +kernel) v29359994 v29359995
theorem v7339998 : checked 22 7339998 = true := join 22 7339998 (by decide +kernel) v14679996 v14679997
theorem v29359996 : checked 24 29359996 = true := by decide +kernel
theorem v58719994 : checked 25 58719994 = true := by decide +kernel
theorem v117439990 : checked 26 117439990 = true := by decide +kernel
theorem v117439991 : checked 26 117439991 = true := by decide +kernel
theorem v58719995 : checked 25 58719995 = true := join 25 58719995 (by decide +kernel) v117439990 v117439991
theorem v29359997 : checked 24 29359997 = true := join 24 29359997 (by decide +kernel) v58719994 v58719995
theorem v14679998 : checked 23 14679998 = true := join 23 14679998 (by decide +kernel) v29359996 v29359997
theorem v29359998 : checked 24 29359998 = true := by decide +kernel
theorem v58719998 : checked 25 58719998 = true := by decide +kernel
theorem v117439998 : checked 26 117439998 = true := by decide +kernel
theorem v234879998 : checked 27 234879998 = true := by decide +kernel
theorem v469759998 : checked 28 469759998 = true := by decide +kernel
theorem v939519998 : checked 29 939519998 = true := by decide +kernel
theorem v1879039998 : checked 30 1879039998 = true := by decide +kernel
theorem v3758079998 : checked 31 3758079998 = true := by decide +kernel
theorem v7516159998 : checked 32 7516159998 = true := by decide +kernel
theorem v15032319998 : checked 33 15032319998 = true := by decide +kernel
theorem v30064639998 : checked 34 30064639998 = true := by decide +kernel
theorem v60129279998 : checked 35 60129279998 = true := by decide +kernel
theorem v120258559998 : checked 36 120258559998 = true := by decide +kernel
theorem v240517119998 : checked 37 240517119998 = true := by decide +kernel
theorem v481034239998 : checked 38 481034239998 = true := by decide +kernel
theorem v962068479998 : checked 39 962068479998 = true := by decide +kernel
theorem v1924136959998 : checked 40 1924136959998 = true := by decide +kernel
theorem v3848273919998 : checked 41 3848273919998 = true := by decide +kernel
theorem v7696547839998 : checked 42 7696547839998 = true := by decide +kernel
theorem v15393095679998 : checked 43 15393095679998 = true := by decide +kernel
theorem v30786191359998 : checked 44 30786191359998 = true := by decide +kernel
theorem v61572382719998 : checked 45 61572382719998 = true := by decide +kernel
theorem v123144765439998 : checked 46 123144765439998 = true := by decide +kernel
theorem v123144765439999 : checked 46 123144765439999 = true := by decide +kernel
theorem v61572382719999 : checked 45 61572382719999 = true := join 45 61572382719999 (by decide +kernel) v123144765439998 v123144765439999
theorem v30786191359999 : checked 44 30786191359999 = true := join 44 30786191359999 (by decide +kernel) v61572382719998 v61572382719999
theorem v15393095679999 : checked 43 15393095679999 = true := join 43 15393095679999 (by decide +kernel) v30786191359998 v30786191359999
theorem v7696547839999 : checked 42 7696547839999 = true := join 42 7696547839999 (by decide +kernel) v15393095679998 v15393095679999
theorem v3848273919999 : checked 41 3848273919999 = true := join 41 3848273919999 (by decide +kernel) v7696547839998 v7696547839999
theorem v1924136959999 : checked 40 1924136959999 = true := join 40 1924136959999 (by decide +kernel) v3848273919998 v3848273919999
theorem v962068479999 : checked 39 962068479999 = true := join 39 962068479999 (by decide +kernel) v1924136959998 v1924136959999
theorem v481034239999 : checked 38 481034239999 = true := join 38 481034239999 (by decide +kernel) v962068479998 v962068479999
theorem v240517119999 : checked 37 240517119999 = true := join 37 240517119999 (by decide +kernel) v481034239998 v481034239999
theorem v120258559999 : checked 36 120258559999 = true := join 36 120258559999 (by decide +kernel) v240517119998 v240517119999
theorem v60129279999 : checked 35 60129279999 = true := join 35 60129279999 (by decide +kernel) v120258559998 v120258559999
theorem v30064639999 : checked 34 30064639999 = true := join 34 30064639999 (by decide +kernel) v60129279998 v60129279999
theorem v15032319999 : checked 33 15032319999 = true := join 33 15032319999 (by decide +kernel) v30064639998 v30064639999
theorem v7516159999 : checked 32 7516159999 = true := join 32 7516159999 (by decide +kernel) v15032319998 v15032319999
theorem v3758079999 : checked 31 3758079999 = true := join 31 3758079999 (by decide +kernel) v7516159998 v7516159999
theorem v1879039999 : checked 30 1879039999 = true := join 30 1879039999 (by decide +kernel) v3758079998 v3758079999
theorem v939519999 : checked 29 939519999 = true := join 29 939519999 (by decide +kernel) v1879039998 v1879039999
theorem v469759999 : checked 28 469759999 = true := join 28 469759999 (by decide +kernel) v939519998 v939519999
theorem v234879999 : checked 27 234879999 = true := join 27 234879999 (by decide +kernel) v469759998 v469759999
theorem v117439999 : checked 26 117439999 = true := join 26 117439999 (by decide +kernel) v234879998 v234879999
theorem v58719999 : checked 25 58719999 = true := join 25 58719999 (by decide +kernel) v117439998 v117439999
theorem v29359999 : checked 24 29359999 = true := join 24 29359999 (by decide +kernel) v58719998 v58719999
theorem v14679999 : checked 23 14679999 = true := join 23 14679999 (by decide +kernel) v29359998 v29359999
theorem v7339999 : checked 22 7339999 = true := join 22 7339999 (by decide +kernel) v14679998 v14679999
theorem v3669999 : checked 21 3669999 = true := join 21 3669999 (by decide +kernel) v7339998 v7339999
theorem v1834999 : checked 20 1834999 = true := join 20 1834999 (by decide +kernel) v3669998 v3669999
theorem v917499 : checked 19 917499 = true := join 19 917499 (by decide +kernel) v1834998 v1834999
theorem v458749 : checked 18 458749 = true := join 18 458749 (by decide +kernel) v917498 v917499
theorem v229374 : checked 17 229374 = true := join 17 229374 (by decide +kernel) v458748 v458749

end Erdos789
