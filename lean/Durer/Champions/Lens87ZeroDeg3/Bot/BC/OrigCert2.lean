module

public import Durer.AsymptoticCapBridge.LensBridge
public import Durer.Champions.Lens87ZeroDeg3.Bot.Data
public import Durer.Champions.Lens87ZeroDeg3.Bot.BC.Vars
public import Durer.Champions.Lens87ZeroDeg3.Bot.BC.Clauses

public section

namespace Durer.Champions.Lens87ZeroDeg3.Bot.BC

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

private lemma hSub_2_0 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 4491 59 = true := by decide +kernel
private lemma hSub_2_1 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 4550 400 = true := by decide +kernel
private lemma hSub_2_2 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 4950 77 = true := by decide +kernel
private lemma hSub_2_3 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 5027 40 = true := by decide +kernel
private lemma hSub_2_4 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 5067 40 = true := by decide +kernel
private lemma hSub_2_5 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 5107 33 = true := by decide +kernel

theorem hOrigChunk_2 :
    checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 4491 649 = true := by
  have h0 := hSub_2_0
  have h1 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 4491 459 = true :=
    checkOrigRange2_cat 4491 59 400 h0 hSub_2_1
  have h2 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 4491 536 = true :=
    checkOrigRange2_cat 4491 459 77 h1 hSub_2_2
  have h3 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 4491 576 = true :=
    checkOrigRange2_cat 4491 536 40 h2 hSub_2_3
  have h4 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 4491 616 = true :=
    checkOrigRange2_cat 4491 576 40 h3 hSub_2_4
  have h5 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 4491 649 = true :=
    checkOrigRange2_cat 4491 616 33 h4 hSub_2_5
  exact h5

end Durer.Champions.Lens87ZeroDeg3.Bot.BC

end
