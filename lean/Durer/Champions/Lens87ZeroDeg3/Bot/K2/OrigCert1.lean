module

public import Durer.AsymptoticCapBridge
public import Durer.Champions.Lens87ZeroDeg3.Bot.K2.Data
public import Durer.Champions.Lens87ZeroDeg3.Bot.K2.Clauses

public section

namespace Durer.Champions.Lens87ZeroDeg3.Bot.K2

open Durer.AsymptoticCapBridge

private lemma checkOrigRange_cat (s c1 c2 : ℕ)
    (h1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB s c1 = true)
    (h2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB (s + c1) c2 = true) :
    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB s (c1 + c2) = true := by
  induction c1 generalizing s with
  | zero => simpa using h2
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [checkOrigRange, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih (s + 1) h1.2 (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using h2)⟩

private lemma hSub_1_0 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2151 166 = true := by decide +kernel
private lemma hSub_1_1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2317 40 = true := by decide +kernel
private lemma hSub_1_2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2357 40 = true := by decide +kernel
private lemma hSub_1_3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2397 40 = true := by decide +kernel
private lemma hSub_1_4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2437 40 = true := by decide +kernel
private lemma hSub_1_5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2477 40 = true := by decide +kernel

theorem hOrigChunk_1 :
    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2151 366 = true := by
  have h0 := hSub_1_0
  have h1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2151 206 = true :=
    checkOrigRange_cat 2151 166 40 h0 hSub_1_1
  have h2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2151 246 = true :=
    checkOrigRange_cat 2151 206 40 h1 hSub_1_2
  have h3 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2151 286 = true :=
    checkOrigRange_cat 2151 246 40 h2 hSub_1_3
  have h4 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2151 326 = true :=
    checkOrigRange_cat 2151 286 40 h3 hSub_1_4
  have h5 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB 2151 366 = true :=
    checkOrigRange_cat 2151 326 40 h4 hSub_1_5
  exact h5

end Durer.Champions.Lens87ZeroDeg3.Bot.K2

end
