module

public import Durer.AsymptoticCapBridge.LensBridge
public import Durer.Champions.Lens87ZeroDeg3.Bot.Data
public import Durer.Champions.Lens87ZeroDeg3.Bot.CA.Vars
public import Durer.Champions.Lens87ZeroDeg3.Bot.CA.Clauses

public section

namespace Durer.Champions.Lens87ZeroDeg3.Bot.CA

open Durer.AsymptoticCapBridge
open Durer.Champions.Lens87ZeroDeg3.Bot (capC capNbrs)

private lemma checkOrigRange2_cat (s c1 c2 : ℕ)
    (h1 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB s c1 = true)
    (h2 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB (s + c1) c2 = true) :
    checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB s (c1 + c2) = true := by
  induction c1 generalizing s with
  | zero => simpa using h2
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [checkOrigRange2, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih (s + 1) h1.2 (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using h2)⟩

private lemma hSub_1_0 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 2400 400 = true := by decide +kernel
private lemma hSub_1_1 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 2800 400 = true := by decide +kernel
private lemma hSub_1_2 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 3200 400 = true := by decide +kernel
private lemma hSub_1_3 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 3600 400 = true := by decide +kernel
private lemma hSub_1_4 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 4000 58 = true := by decide +kernel
private lemma hSub_1_5 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 4058 92 = true := by decide +kernel

theorem hOrigChunk_1 :
    checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 2400 1750 = true := by
  have h0 := hSub_1_0
  have h1 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 2400 800 = true :=
    checkOrigRange2_cat 2400 400 400 h0 hSub_1_1
  have h2 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 2400 1200 = true :=
    checkOrigRange2_cat 2400 800 400 h1 hSub_1_2
  have h3 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 2400 1600 = true :=
    checkOrigRange2_cat 2400 1200 400 h2 hSub_1_3
  have h4 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 2400 1658 = true :=
    checkOrigRange2_cat 2400 1600 58 h3 hSub_1_4
  have h5 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 2400 1750 = true :=
    checkOrigRange2_cat 2400 1658 92 h4 hSub_1_5
  exact h5

end Durer.Champions.Lens87ZeroDeg3.Bot.CA

end
