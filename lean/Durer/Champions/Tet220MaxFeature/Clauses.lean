module

public import Durer.Lrat
public import Durer.Champions.Tet220MaxFeature.Clauses0
public import Durer.Champions.Tet220MaxFeature.Clauses1
public import Durer.Champions.Tet220MaxFeature.Clauses2
public import Durer.Champions.Tet220MaxFeature.Clauses3

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer.Cert

@[expose] def nStruct : Nat := 7157
@[expose] def nEdgeCl : Nat := 1995
@[expose] def nOrig : Nat := 9152
@[expose] def nTotal : Nat := 30694

@[expose] def clauseTree : CTree := (CTree.split 15360 (CTree.split 7680 clauseTree_0 clauseTree_1) (CTree.split 23040 clauseTree_2 clauseTree_3))

@[expose] noncomputable def clauseDB : Nat → Nat := clauseTree.get

theorem hEmptyClause : clauseOf clauseDB (nTotal - 1) = [] := by decide +kernel

end Durer.Champions.Tet220MaxFeature

end
