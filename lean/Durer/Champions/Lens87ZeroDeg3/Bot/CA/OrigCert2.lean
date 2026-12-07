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

private lemma hSub_2_0 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 4150 400 = true := by decide +kernel
private lemma hSub_2_1 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 4550 50 = true := by decide +kernel
private lemma hSub_2_2 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 4600 40 = true := by decide +kernel
private lemma hSub_2_3 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 4640 40 = true := by decide +kernel
private lemma hSub_2_4 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 4680 27 = true := by decide +kernel

theorem hOrigChunk_2 :
    checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 4150 557 = true := by
  have h0 := hSub_2_0
  have h1 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 4150 450 = true :=
    checkOrigRange2_cat 4150 400 50 h0 hSub_2_1
  have h2 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 4150 490 = true :=
    checkOrigRange2_cat 4150 450 40 h1 hSub_2_2
  have h3 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 4150 530 = true :=
    checkOrigRange2_cat 4150 490 40 h2 hSub_2_3
  have h4 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB 4150 557 = true :=
    checkOrigRange2_cat 4150 530 27 h3 hSub_2_4
  exact h4

end Durer.Champions.Lens87ZeroDeg3.Bot.CA

end
