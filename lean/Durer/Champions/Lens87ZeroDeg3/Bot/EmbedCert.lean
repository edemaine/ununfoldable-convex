module

public import Durer.AsymptoticCapBridge.LensBridge
public import Durer.Champions.Lens87ZeroDeg3.Bot.Data
public import Durer.Champions.Lens87ZeroDeg3.Bot.GeomCert
public import Durer.Champions.Lens87ZeroDeg3.Bot.K1.Data
public import Durer.Champions.Lens87ZeroDeg3.Bot.K1.GeomCert
public import Durer.Champions.Lens87ZeroDeg3.Bot.K1.SubWit
public import Durer.Champions.Lens87ZeroDeg3.Bot.K2.Data
public import Durer.Champions.Lens87ZeroDeg3.Bot.K2.GeomCert
public import Durer.Champions.Lens87ZeroDeg3.Bot.K2.SubWit

public section

namespace Durer.Champions.Lens87ZeroDeg3.Bot

open Durer Durer.Asymptotic Durer.AsymptoticCapBridge

@[expose] def fK1 (v : Fin 28) : Fin 62 :=
  match v.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨12, by decide⟩
  | 4 => ⟨13, by decide⟩
  | 5 => ⟨14, by decide⟩
  | 6 => ⟨15, by decide⟩
  | 7 => ⟨16, by decide⟩
  | 8 => ⟨17, by decide⟩
  | 9 => ⟨18, by decide⟩
  | 10 => ⟨19, by decide⟩
  | 11 => ⟨20, by decide⟩
  | 12 => ⟨21, by decide⟩
  | 13 => ⟨22, by decide⟩
  | 14 => ⟨23, by decide⟩
  | 15 => ⟨24, by decide⟩
  | 16 => ⟨25, by decide⟩
  | 17 => ⟨26, by decide⟩
  | 18 => ⟨27, by decide⟩
  | 19 => ⟨28, by decide⟩
  | 20 => ⟨29, by decide⟩
  | 21 => ⟨30, by decide⟩
  | 22 => ⟨31, by decide⟩
  | 23 => ⟨32, by decide⟩
  | 24 => ⟨33, by decide⟩
  | 25 => ⟨34, by decide⟩
  | 26 => ⟨35, by decide⟩
  | 27 => ⟨36, by decide⟩
  | _ => ⟨0, by decide⟩

@[expose] def fFaceK1 (i : Fin 51) : Fin 119 :=
  match i.val with
  | 0 => ⟨17, by decide⟩
  | 1 => ⟨18, by decide⟩
  | 2 => ⟨19, by decide⟩
  | 3 => ⟨20, by decide⟩
  | 4 => ⟨21, by decide⟩
  | 5 => ⟨22, by decide⟩
  | 6 => ⟨23, by decide⟩
  | 7 => ⟨24, by decide⟩
  | 8 => ⟨25, by decide⟩
  | 9 => ⟨26, by decide⟩
  | 10 => ⟨27, by decide⟩
  | 11 => ⟨28, by decide⟩
  | 12 => ⟨29, by decide⟩
  | 13 => ⟨30, by decide⟩
  | 14 => ⟨31, by decide⟩
  | 15 => ⟨32, by decide⟩
  | 16 => ⟨33, by decide⟩
  | 17 => ⟨34, by decide⟩
  | 18 => ⟨35, by decide⟩
  | 19 => ⟨36, by decide⟩
  | 20 => ⟨37, by decide⟩
  | 21 => ⟨38, by decide⟩
  | 22 => ⟨39, by decide⟩
  | 23 => ⟨40, by decide⟩
  | 24 => ⟨41, by decide⟩
  | 25 => ⟨42, by decide⟩
  | 26 => ⟨43, by decide⟩
  | 27 => ⟨44, by decide⟩
  | 28 => ⟨45, by decide⟩
  | 29 => ⟨46, by decide⟩
  | 30 => ⟨47, by decide⟩
  | 31 => ⟨48, by decide⟩
  | 32 => ⟨49, by decide⟩
  | 33 => ⟨50, by decide⟩
  | 34 => ⟨51, by decide⟩
  | 35 => ⟨52, by decide⟩
  | 36 => ⟨53, by decide⟩
  | 37 => ⟨54, by decide⟩
  | 38 => ⟨55, by decide⟩
  | 39 => ⟨56, by decide⟩
  | 40 => ⟨57, by decide⟩
  | 41 => ⟨58, by decide⟩
  | 42 => ⟨59, by decide⟩
  | 43 => ⟨60, by decide⟩
  | 44 => ⟨61, by decide⟩
  | 45 => ⟨62, by decide⟩
  | 46 => ⟨63, by decide⟩
  | 47 => ⟨64, by decide⟩
  | 48 => ⟨65, by decide⟩
  | 49 => ⟨66, by decide⟩
  | 50 => ⟨67, by decide⟩
  | _ => ⟨0, by decide⟩

@[expose] def fK2 (v : Fin 28) : Fin 62 :=
  match v.val with
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨37, by decide⟩
  | 4 => ⟨38, by decide⟩
  | 5 => ⟨39, by decide⟩
  | 6 => ⟨40, by decide⟩
  | 7 => ⟨41, by decide⟩
  | 8 => ⟨42, by decide⟩
  | 9 => ⟨43, by decide⟩
  | 10 => ⟨44, by decide⟩
  | 11 => ⟨45, by decide⟩
  | 12 => ⟨46, by decide⟩
  | 13 => ⟨47, by decide⟩
  | 14 => ⟨48, by decide⟩
  | 15 => ⟨49, by decide⟩
  | 16 => ⟨50, by decide⟩
  | 17 => ⟨51, by decide⟩
  | 18 => ⟨52, by decide⟩
  | 19 => ⟨53, by decide⟩
  | 20 => ⟨54, by decide⟩
  | 21 => ⟨55, by decide⟩
  | 22 => ⟨56, by decide⟩
  | 23 => ⟨57, by decide⟩
  | 24 => ⟨58, by decide⟩
  | 25 => ⟨59, by decide⟩
  | 26 => ⟨60, by decide⟩
  | 27 => ⟨61, by decide⟩
  | _ => ⟨0, by decide⟩

@[expose] def fFaceK2 (i : Fin 51) : Fin 119 :=
  match i.val with
  | 0 => ⟨68, by decide⟩
  | 1 => ⟨69, by decide⟩
  | 2 => ⟨70, by decide⟩
  | 3 => ⟨71, by decide⟩
  | 4 => ⟨72, by decide⟩
  | 5 => ⟨73, by decide⟩
  | 6 => ⟨74, by decide⟩
  | 7 => ⟨75, by decide⟩
  | 8 => ⟨76, by decide⟩
  | 9 => ⟨77, by decide⟩
  | 10 => ⟨78, by decide⟩
  | 11 => ⟨79, by decide⟩
  | 12 => ⟨80, by decide⟩
  | 13 => ⟨81, by decide⟩
  | 14 => ⟨82, by decide⟩
  | 15 => ⟨83, by decide⟩
  | 16 => ⟨84, by decide⟩
  | 17 => ⟨85, by decide⟩
  | 18 => ⟨86, by decide⟩
  | 19 => ⟨87, by decide⟩
  | 20 => ⟨88, by decide⟩
  | 21 => ⟨89, by decide⟩
  | 22 => ⟨90, by decide⟩
  | 23 => ⟨91, by decide⟩
  | 24 => ⟨92, by decide⟩
  | 25 => ⟨93, by decide⟩
  | 26 => ⟨94, by decide⟩
  | 27 => ⟨95, by decide⟩
  | 28 => ⟨96, by decide⟩
  | 29 => ⟨97, by decide⟩
  | 30 => ⟨98, by decide⟩
  | 31 => ⟨99, by decide⟩
  | 32 => ⟨100, by decide⟩
  | 33 => ⟨101, by decide⟩
  | 34 => ⟨102, by decide⟩
  | 35 => ⟨103, by decide⟩
  | 36 => ⟨104, by decide⟩
  | 37 => ⟨105, by decide⟩
  | 38 => ⟨106, by decide⟩
  | 39 => ⟨107, by decide⟩
  | 40 => ⟨108, by decide⟩
  | 41 => ⟨109, by decide⟩
  | 42 => ⟨110, by decide⟩
  | 43 => ⟨111, by decide⟩
  | 44 => ⟨112, by decide⟩
  | 45 => ⟨113, by decide⟩
  | 46 => ⟨114, by decide⟩
  | 47 => ⟨115, by decide⟩
  | 48 => ⟨116, by decide⟩
  | 49 => ⟨117, by decide⟩
  | 50 => ⟨118, by decide⟩
  | _ => ⟨0, by decide⟩

theorem hEmbedK1 : checkSubCapEmbed K1.capC capC K1.capPR K1.capZR K1.capKapR capPR capZR capKapR fK1 fFaceK1 = true := by
  decide +kernel

theorem hEmbedK2 : checkSubCapEmbed K2.capC capC K2.capPR K2.capZR K2.capKapR capPR capZR capKapR fK2 fFaceK2 = true := by
  decide +kernel

theorem embK1 : SubCapEmbedSpec K1.capAC capAC fK1 fFaceK1 :=
  checkSubCapEmbed_sound K1.hGrad K1.hNbrs K1.hLeftF K1.hKap hGrad hNbrs hLeftF hKap fK1 fFaceK1 hEmbedK1

theorem embK2 : SubCapEmbedSpec K2.capAC capAC fK2 fFaceK2 :=
  checkSubCapEmbed_sound K2.hGrad K2.hNbrs K2.hLeftF K2.hKap hGrad hNbrs hLeftF hKap fK2 fFaceK2 hEmbedK2

theorem hBot_noNet_1p :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → HasNoNet (capAC.capFaceFinsets verticalNeg s) := by
  refine bot_hasNoNet_1p_of_two_disjoint_subcaps verticalNeg embK1 embK2 K1.hSubWit K2.hSubWit ⟨3, by decide⟩ ?_ ?_ ?_
  · have hc : (List.finRange 28).all (fun b : Fin 28 => if b.val < 3 then decide ((fK1 b).val < 3 ∨ fK1 b = ⟨3, by decide⟩) else true) = true := by decide +kernel
    intro b hb; have h := List.all_eq_true.mp hc b (List.mem_finRange b)
    simp only [hb, ↓reduceIte, decide_eq_true_eq] at h; exact h
  · have hc : (List.finRange 28).all (fun b : Fin 28 => if b.val < 3 then decide ((fK2 b).val < 3 ∨ fK2 b = ⟨3, by decide⟩) else true) = true := by decide +kernel
    intro b hb; have h := List.all_eq_true.mp hc b (List.mem_finRange b)
    simp only [hb, ↓reduceIte, decide_eq_true_eq] at h; exact h
  · have hc : (List.finRange 28).all (fun u : Fin 28 => (List.finRange 28).all fun v : Fin 28 =>
      if decide (3 ≤ u.val) && decide (3 ≤ v.val) then fK1 u != fK2 v else true) = true := by decide +kernel
    intro u v hu hv; have h := List.all_eq_true.mp (List.all_eq_true.mp hc u (List.mem_finRange u)) v (List.mem_finRange v)
    simp only [decide_eq_true hu, decide_eq_true hv, Bool.and_self, ↓reduceIte, bne_iff_ne] at h; exact h

end Durer.Champions.Lens87ZeroDeg3.Bot

end
