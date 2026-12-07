module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220MaxFeature.EdgeRefAll
public import Durer.Champions.Tet220MaxFeature.Clauses

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_1900 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [28, 34, 36], [3, 5, 7, 25, 26, 27, 30, 33, 35], [4, 28, 29, 31, 32, 34, 36, 38, 39, 40], false, true, false, none, .direct (2200589693496689677386178703110667) (314104696835314943382882351861635)⟩)]

private theorem hEC_1900 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9057 ecItem_1900 = true := by
  decide +kernel

@[expose] def ecItem_1901 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [44, 50, 52], [3, 4, 8, 41, 42, 43, 46, 49, 51], [5, 44, 45, 47, 48, 50, 52, 54, 55, 56], false, true, false, none, .direct (2200589693496689677386178703110667) (314104696835314943382882351861635)⟩)]

private theorem hEC_1901 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9058 ecItem_1901 = true := by
  decide +kernel

@[expose] def ecItem_1902 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [12, 18, 20], [4, 5, 6, 9, 10, 11, 14, 17, 19], [3, 12, 13, 15, 16, 18, 20, 22, 23, 24], false, true, false, none, .direct (2200589693496689677386178703110667) (314104696835314943382882351861635)⟩)]

private theorem hEC_1902 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9059 ecItem_1902 = true := by
  decide +kernel

@[expose] def ecItem_1903 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [11, 15, 19, 20], [4, 5, 6, 9, 10, 12, 14, 17, 18, 22], [3, 11, 13, 15, 16, 19, 20, 23, 24], false, true, false, none, .direct (688329035745838514269412911992302) (98386056331857779143157424355299)⟩)]

private theorem hEC_1903 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9060 ecItem_1903 = true := by
  decide +kernel

@[expose] def ecItem_1904 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [43, 47, 51, 52], [3, 4, 8, 41, 42, 44, 46, 49, 50, 54], [5, 43, 45, 47, 48, 51, 52, 55, 56], false, true, false, none, .direct (688329035745838514269412911992302) (98386056331857779143157424355299)⟩)]

private theorem hEC_1904 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9061 ecItem_1904 = true := by
  decide +kernel

@[expose] def ecItem_1905 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 46, 47, 54], [3, 4, 8, 41, 42, 49, 50, 51, 52], [5, 43, 44, 46, 47, 48, 53, 54, 55, 56], false, true, false, none, .direct (557494364611452053219698379911806) (141327426971689069064899489832894)⟩)]

private theorem hEC_1905 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9062 ecItem_1905 = true := by
  decide +kernel

@[expose] def ecItem_1906 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 14, 15, 22], [4, 5, 6, 9, 10, 17, 18, 19, 20], [3, 11, 12, 14, 15, 16, 21, 22, 23, 24], false, true, false, none, .direct (557494364611452053219698379911806) (141327426971689069064899489832894)⟩)]

private theorem hEC_1906 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9063 ecItem_1906 = true := by
  decide +kernel

@[expose] def ecItem_1907 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [26, 34], [3, 5, 7, 25, 33], [4, 26, 27, 28, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (3361205898970755546274834112736604) (851687012517321733879911423994765)⟩)]

private theorem hEC_1907 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9064 ecItem_1907 = true := by
  decide +kernel

@[expose] def ecItem_1908 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [42, 50], [3, 4, 8, 41, 49], [5, 42, 43, 44, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (3361205898970755546274834112736604) (851687012517321733879911423994765)⟩)]

private theorem hEC_1908 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9065 ecItem_1908 = true := by
  decide +kernel

@[expose] def ecItem_1909 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [10, 18], [4, 5, 6, 9, 17], [3, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (3361205898970755546274834112736604) (851687012517321733879911423994765)⟩)]

private theorem hEC_1909 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9066 ecItem_1909 = true := by
  decide +kernel

@[expose] def ecItem_1910 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 51, 54], [3, 4, 8, 41, 42, 46, 47, 49, 50, 52], [5, 43, 44, 48, 51, 53, 54, 55, 56], false, true, false, none, .direct (563728688684806367391316406541766) (142787274286520466963974985183617)⟩)]

private theorem hEC_1910 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9067 ecItem_1910 = true := by
  decide +kernel

@[expose] def ecItem_1911 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 19, 22], [4, 5, 6, 9, 10, 14, 15, 17, 18, 20], [3, 11, 12, 16, 19, 21, 22, 23, 24], false, true, false, none, .direct (563728688684806367391316406541766) (142787274286520466963974985183617)⟩)]

private theorem hEC_1911 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9068 ecItem_1911 = true := by
  decide +kernel

@[expose] def ecItem_1912 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(62, 2, ⟨7, 26, [36], [4], [7, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1912 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9069 ecItem_1912 = true := by
  decide +kernel

@[expose] def ecItem_1913 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(72, 2, ⟨8, 42, [52], [5], [8, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1913 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9070 ecItem_1913 = true := by
  decide +kernel

@[expose] def ecItem_1914 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(53, 3, ⟨6, 10, [20], [3], [6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1914 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9071 ecItem_1914 = true := by
  decide +kernel

@[expose] def ecItem_1915 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 46, 51, 54], [3, 4, 8, 41, 42, 47, 49, 50, 52], [5, 43, 44, 46, 48, 51, 53, 54, 55, 56], false, true, false, none, .direct (652720108477729025490059234076669) (165387688135572035360935511322685)⟩)]

private theorem hEC_1915 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9072 ecItem_1915 = true := by
  decide +kernel

@[expose] def ecItem_1916 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 14, 19, 22], [4, 5, 6, 9, 10, 15, 17, 18, 20], [3, 11, 12, 14, 16, 19, 21, 22, 23, 24], false, true, false, none, .direct (652720108477729025490059234076669) (165387688135572035360935511322685)⟩)]

private theorem hEC_1916 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9073 ecItem_1916 = true := by
  decide +kernel

@[expose] def ecItem_1917 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 46, 47, 52, 54], [3, 4, 8, 41, 42, 49, 50, 51], [5, 43, 44, 46, 47, 48, 52, 53, 54, 55, 56], false, true, false, none, .direct (682370439934775347684946722445094) (172950617690752570150433753773091)⟩)]

private theorem hEC_1917 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9074 ecItem_1917 = true := by
  decide +kernel

@[expose] def ecItem_1918 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 14, 15, 20, 22], [4, 5, 6, 9, 10, 17, 18, 19], [3, 11, 12, 14, 15, 16, 20, 21, 22, 23, 24], false, true, false, none, .direct (682370439934775347684946722445094) (172950617690752570150433753773091)⟩)]

private theorem hEC_1918 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9075 ecItem_1918 = true := by
  decide +kernel

@[expose] def ecItem_1919 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 46, 47, 52], [3, 4, 8, 41, 42, 49, 50, 51, 54], [5, 43, 44, 46, 47, 48, 52, 53, 55, 56], false, true, false, none, .direct (572687288575879032767169313578256) (145218508519725912612394168800271)⟩)]

private theorem hEC_1919 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9076 ecItem_1919 = true := by
  decide +kernel

@[expose] def ecItem_1920 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 14, 15, 20], [4, 5, 6, 9, 10, 17, 18, 19, 22], [3, 11, 12, 14, 15, 16, 20, 21, 23, 24], false, true, false, none, .direct (572687288575879032767169313578256) (145218508519725912612394168800271)⟩)]

private theorem hEC_1920 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9077 ecItem_1920 = true := by
  decide +kernel

@[expose] def ecItem_1921 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 46, 51], [3, 4, 8, 41, 42, 47, 49, 50, 52, 54], [5, 43, 44, 46, 48, 51, 53, 55, 56], false, true, false, none, .direct (543036893663521806015019465180510) (137655575987176993602035910698598)⟩)]

private theorem hEC_1921 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9078 ecItem_1921 = true := by
  decide +kernel

@[expose] def ecItem_1922 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 14, 19], [4, 5, 6, 9, 10, 15, 17, 18, 20, 22], [3, 11, 12, 14, 16, 19, 21, 23, 24], false, true, false, none, .direct (543036893663521806015019465180510) (137655575987176993602035910698598)⟩)]

private theorem hEC_1922 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9079 ecItem_1922 = true := by
  decide +kernel

@[expose] def ecItem_1923 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 46, 47, 51], [3, 4, 8, 41, 42, 49, 50, 52, 54], [5, 43, 44, 46, 47, 48, 51, 53, 55, 56], false, true, false, none, .direct (648240077353991214558954097106823) (164392708108720154930090331312979)⟩)]

private theorem hEC_1923 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9080 ecItem_1923 = true := by
  decide +kernel

@[expose] def ecItem_1924 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 14, 15, 19], [4, 5, 6, 9, 10, 17, 18, 20, 22], [3, 11, 12, 14, 15, 16, 19, 21, 23, 24], false, true, false, none, .direct (648240077353991214558954097106823) (164392708108720154930090331312979)⟩)]

private theorem hEC_1924 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9081 ecItem_1924 = true := by
  decide +kernel

@[expose] def ecItem_1925 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 46, 47, 51, 52], [3, 4, 8, 41, 42, 49, 50, 54], [5, 43, 44, 46, 47, 48, 51, 52, 53, 55, 56], false, true, false, none, .direct (773115937729725459853358956334550) (196015888752352853844851163405652)⟩)]

private theorem hEC_1925 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9082 ecItem_1925 = true := by
  decide +kernel

@[expose] def ecItem_1926 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 14, 15, 19, 20], [4, 5, 6, 9, 10, 17, 18, 22], [3, 11, 12, 14, 15, 16, 19, 20, 21, 23, 24], false, true, false, none, .direct (773115937729725459853358956334550) (196015888752352853844851163405652)⟩)]

private theorem hEC_1926 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9083 ecItem_1926 = true := by
  decide +kernel

@[expose] def ecItem_1927 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 50, 51, 52], [3, 4, 8, 41, 42, 46, 49], [5, 43, 44, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (2277572972656583425921531487455339) (576520656865901116275950200363972)⟩)]

private theorem hEC_1927 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9084 ecItem_1927 = true := by
  decide +kernel

@[expose] def ecItem_1928 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 18, 19, 20], [4, 5, 6, 9, 10, 14, 17], [3, 11, 12, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (2277572972656583425921531487455339) (576520656865901116275950200363972)⟩)]

private theorem hEC_1928 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9085 ecItem_1928 = true := by
  decide +kernel

@[expose] def ecItem_1929 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 46, 47, 50, 52], [3, 4, 8, 41, 42, 49, 51], [5, 43, 44, 46, 47, 48, 50, 52, 53, 54, 55, 56], false, true, false, none, .direct (2218739346176544940905096577991338) (561692350451901219526735229277279)⟩)]

private theorem hEC_1929 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9086 ecItem_1929 = true := by
  decide +kernel

@[expose] def ecItem_1930 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 14, 15, 18, 20], [4, 5, 6, 9, 10, 17, 19], [3, 11, 12, 14, 15, 16, 18, 20, 21, 22, 23, 24], false, true, false, none, .direct (2218739346176544940905096577991338) (561692350451901219526735229277279)⟩)]

private theorem hEC_1930 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9087 ecItem_1930 = true := by
  decide +kernel

@[expose] def ecItem_1931 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 46, 50, 51, 52], [3, 4, 8, 41, 42, 49], [5, 43, 44, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (2366561130992792276271068061152465) (599120917902911188838916353491811)⟩)]

private theorem hEC_1931 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9088 ecItem_1931 = true := by
  decide +kernel

@[expose] def ecItem_1932 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 14, 18, 19, 20], [4, 5, 6, 9, 10, 17], [3, 11, 12, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (2366561130992792276271068061152465) (599120917902911188838916353491811)⟩)]

private theorem hEC_1932 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9089 ecItem_1932 = true := by
  decide +kernel

@[expose] def ecItem_1933 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [27, 30, 31, 34, 36], [3, 5, 7, 25, 26, 28, 33, 35], [4, 27, 29, 30, 31, 34, 36, 37, 38, 39, 40], false, true, false, none, .direct (2221201532152177423802577937249462) (391572825518630124204062165549325)⟩)]

private theorem hEC_1933 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9090 ecItem_1933 = true := by
  decide +kernel

@[expose] def ecItem_1934 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [43, 46, 47, 50, 52], [3, 4, 8, 41, 42, 44, 49, 51], [5, 43, 45, 46, 47, 50, 52, 53, 54, 55, 56], false, true, false, none, .direct (2221201532152177423802577937249462) (391572825518630124204062165549325)⟩)]

private theorem hEC_1934 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9091 ecItem_1934 = true := by
  decide +kernel

@[expose] def ecItem_1935 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [11, 14, 15, 18, 20], [4, 5, 6, 9, 10, 12, 17, 19], [3, 11, 13, 14, 15, 18, 20, 21, 22, 23, 24], false, true, false, none, .direct (2221201532152177423802577937249462) (391572825518630124204062165549325)⟩)]

private theorem hEC_1935 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9092 ecItem_1935 = true := by
  decide +kernel

@[expose] def ecItem_1936 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [27, 28, 30, 31, 34, 36], [3, 5, 7, 25, 26, 33, 35], [4, 27, 28, 29, 30, 31, 34, 36, 37, 38, 39, 40], false, true, false, none, .direct (2293547572551758331887396281708252) (404347364687614642136450063638235)⟩)]

private theorem hEC_1936 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9093 ecItem_1936 = true := by
  decide +kernel

@[expose] def ecItem_1937 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [43, 44, 46, 47, 50, 52], [3, 4, 8, 41, 42, 49, 51], [5, 43, 44, 45, 46, 47, 50, 52, 53, 54, 55, 56], false, true, false, none, .direct (2293547572551758331887396281708252) (404347364687614642136450063638235)⟩)]

private theorem hEC_1937 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9094 ecItem_1937 = true := by
  decide +kernel

@[expose] def ecItem_1938 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [11, 12, 14, 15, 18, 20], [4, 5, 6, 9, 10, 17, 19], [3, 11, 12, 13, 14, 15, 18, 20, 21, 22, 23, 24], false, true, false, none, .direct (2293547572551758331887396281708252) (404347364687614642136450063638235)⟩)]

private theorem hEC_1938 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9095 ecItem_1938 = true := by
  decide +kernel

@[expose] def ecItem_1939 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [27, 28, 30, 34, 35], [3, 5, 7, 25, 26, 33, 36], [4, 27, 28, 29, 30, 31, 34, 35, 37, 38, 39, 40], false, true, false, none, .direct (2317057176171126507230512902662502) (408489539481249618534562318750902)⟩)]

private theorem hEC_1939 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9096 ecItem_1939 = true := by
  decide +kernel

@[expose] def ecItem_1940 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [43, 44, 46, 50, 51], [3, 4, 8, 41, 42, 49, 52], [5, 43, 44, 45, 46, 47, 50, 51, 53, 54, 55, 56], false, true, false, none, .direct (2317057176171126507230512902662502) (408489539481249618534562318750902)⟩)]

private theorem hEC_1940 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9097 ecItem_1940 = true := by
  decide +kernel

@[expose] def ecItem_1941 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [11, 12, 14, 18, 19], [4, 5, 6, 9, 10, 17, 20], [3, 11, 12, 13, 14, 15, 18, 19, 21, 22, 23, 24], false, true, false, none, .direct (2317057176171126507230512902662502) (408489539481249618534562318750902)⟩)]

private theorem hEC_1941 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9098 ecItem_1941 = true := by
  decide +kernel

@[expose] def ecItem_1942 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [27, 28, 30, 34, 35, 36], [3, 5, 7, 25, 26, 33], [4, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (2446628186906270905024529662621390) (431339021261891558586453147792484)⟩)]

private theorem hEC_1942 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9099 ecItem_1942 = true := by
  decide +kernel

@[expose] def ecItem_1943 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [43, 44, 46, 50, 51, 52], [3, 4, 8, 41, 42, 49], [5, 43, 44, 45, 46, 47, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (2446628186906270905024529662621390) (431339021261891558586453147792484)⟩)]

private theorem hEC_1943 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9100 ecItem_1943 = true := by
  decide +kernel

@[expose] def ecItem_1944 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [11, 12, 14, 18, 19, 20], [4, 5, 6, 9, 10, 17], [3, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (2446628186906270905024529662621390) (431339021261891558586453147792484)⟩)]

private theorem hEC_1944 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9101 ecItem_1944 = true := by
  decide +kernel

@[expose] def ecItem_1945 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(24, 11, ⟨4, 27, [32], [3, 5, 7], [4, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[25, 26, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(25, 391570216866112081180411715125248), (26, 390684827011590227252780562644992), (29, 325069522157842352700695024500736), (31, 401383592235158782020952277385216), (32, 379666623091841596858814018093056), (33, 325076056141546509098511113388032), (34, 398481307508105510496733705011200), (35, 334419446691140261973329096736768), (37, 332994101357119972332790251257856), (39, 396275114399629403133283261218816), (40, 380791616301784091383114456104960)]⟩, .base⟩)]

private theorem hEC_1945 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9102 ecItem_1945 = true := by
  decide +kernel

@[expose] def ecItem_1946 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(41, 11, ⟨5, 43, [48], [3, 4, 8], [5, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[41, 42, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(41, 391570216866112081180411715125248), (42, 390684827011590227252780562644992), (45, 325069522157842352700695024500736), (47, 401383592235158782020952277385216), (48, 379666623091841596858814018093056), (49, 325076056141546509098511113388032), (50, 398481307508105510496733705011200), (51, 334419446691140261973329096736768), (53, 332994101357119972332790251257856), (55, 396275114399629403133283261218816), (56, 380791616301784091383114456104960)]⟩, .base⟩)]

private theorem hEC_1946 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9103 ecItem_1946 = true := by
  decide +kernel

@[expose] def ecItem_1947 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(7, 8, ⟨3, 11, [16], [4, 5, 6], [3, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[9, 10, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(9, 391570216866112081180411715125248), (10, 390684827011590227252780562644992), (13, 325069522157842352700695024500736), (15, 401383592235158782020952277385216), (16, 379666623091841596858814018093056), (17, 325076056141546509098511113388032), (18, 398481307508105510496733705011200), (19, 334419446691140261973329096736768), (21, 332994101357119972332790251257856), (23, 396275114399629403133283261218816), (24, 380791616301784091383114456104960)]⟩, .base⟩)]

private theorem hEC_1947 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9104 ecItem_1947 = true := by
  decide +kernel

@[expose] def ecItem_1948 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(140, 3, ⟨27, 29, [7], [4, 33], [7, 25, 26, 27, 28, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (1162705100428822768736270041637775197) (0)⟩)]

private theorem hEC_1948 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9105 ecItem_1948 = true := by
  decide +kernel

@[expose] def ecItem_1949 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(60, 10, ⟨7, 1, [33], [4], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (71608930228021042269211689497625377) (0)⟩)]

private theorem hEC_1949 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9106 ecItem_1949 = true := by
  decide +kernel

theorem hEdgeClauseChunk_38
    {φ : Finset E3 → E3 → E2} {par : Fin cap0.n → Fin cap0.n} {Tstar : Finset cap0.EdgeIdx}
    (hdev : IsDevelopment (cap0.faceFinsets pts0) φ)
    (hno : ¬ Overlaps (cap0.faceFinsets pts0) φ)
    (hrim : cap0.IsRimForest par)
    (hTconn : cap0.dualGraph.Connected Tstar)
    (hhinged : ∀ k ∈ Tstar, Hinged φ (cap0.faceFinset pts0 (cap0.face1 k)) (cap0.faceFinset pts0 (cap0.face2 k)))
    (hcompl : ∀ k : cap0.EdgeIdx, k ∉ Tstar ↔ par cap0.intEdges[k].1 = cap0.intEdges[k].2 ∨ par cap0.intEdges[k].2 = cap0.intEdges[k].1)
    (hdual : ∀ (u : Fin cap0.n), cap0.nRim ≤ u.val → ∀ (k₀ : cap0.EdgeIdx),
      (cap0.intEdges[k₀] = (u, par u) ∨ cap0.intEdges[k₀] = (par u, u)) →
      ∀ (P : List cap0.EdgeIdx), cap0.dualGraph.IsTrail Tstar (cap0.face1 k₀) (cap0.face2 k₀) P →
      ∀ k ∈ Tstar,
        (k ∈ P ↔
          (FinGraph.IsAncestor cap0.rimVerts par u cap0.intEdges[k].1 ↔
            ¬ FinGraph.IsAncestor cap0.rimVerts par u cap0.intEdges[k].2))) :
    ∀ j, 9057 ≤ j → j < 9107 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 9057 + (j - 9057) := by omega
  have hlt : j - 9057 < 50 := by omega
  rw [hsub]
  exact match j - 9057, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9057 ecItem_1900 hEC_1900 9057 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9058 ecItem_1901 hEC_1901 9058 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9059 ecItem_1902 hEC_1902 9059 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9060 ecItem_1903 hEC_1903 9060 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9061 ecItem_1904 hEC_1904 9061 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9062 ecItem_1905 hEC_1905 9062 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9063 ecItem_1906 hEC_1906 9063 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9064 ecItem_1907 hEC_1907 9064 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9065 ecItem_1908 hEC_1908 9065 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9066 ecItem_1909 hEC_1909 9066 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9067 ecItem_1910 hEC_1910 9067 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9068 ecItem_1911 hEC_1911 9068 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9069 ecItem_1912 hEC_1912 9069 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9070 ecItem_1913 hEC_1913 9070 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9071 ecItem_1914 hEC_1914 9071 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9072 ecItem_1915 hEC_1915 9072 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9073 ecItem_1916 hEC_1916 9073 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9074 ecItem_1917 hEC_1917 9074 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9075 ecItem_1918 hEC_1918 9075 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9076 ecItem_1919 hEC_1919 9076 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9077 ecItem_1920 hEC_1920 9077 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9078 ecItem_1921 hEC_1921 9078 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9079 ecItem_1922 hEC_1922 9079 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9080 ecItem_1923 hEC_1923 9080 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9081 ecItem_1924 hEC_1924 9081 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9082 ecItem_1925 hEC_1925 9082 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9083 ecItem_1926 hEC_1926 9083 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9084 ecItem_1927 hEC_1927 9084 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9085 ecItem_1928 hEC_1928 9085 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9086 ecItem_1929 hEC_1929 9086 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9087 ecItem_1930 hEC_1930 9087 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9088 ecItem_1931 hEC_1931 9088 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9089 ecItem_1932 hEC_1932 9089 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9090 ecItem_1933 hEC_1933 9090 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9091 ecItem_1934 hEC_1934 9091 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9092 ecItem_1935 hEC_1935 9092 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9093 ecItem_1936 hEC_1936 9093 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9094 ecItem_1937 hEC_1937 9094 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9095 ecItem_1938 hEC_1938 9095 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9096 ecItem_1939 hEC_1939 9096 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9097 ecItem_1940 hEC_1940 9097 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9098 ecItem_1941 hEC_1941 9098 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9099 ecItem_1942 hEC_1942 9099 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9100 ecItem_1943 hEC_1943 9100 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9101 ecItem_1944 hEC_1944 9101 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9102 ecItem_1945 hEC_1945 9102 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9103 ecItem_1946 hEC_1946 9103 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9104 ecItem_1947 hEC_1947 9104 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9105 ecItem_1948 hEC_1948 9105 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9106 ecItem_1949 hEC_1949 9106 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220MaxFeature

end
