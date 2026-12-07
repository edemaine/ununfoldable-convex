module

public import Durer.AsymptoticCapBridge
public import Durer.Champions.Lens87ZeroDeg3.Bot.Data

public section

namespace Durer.Champions.Lens87ZeroDeg3.Bot

open Durer Durer.Asymptotic Durer.Finite3DCapBridge Durer.AsymptoticCapBridge

lemma hDen : checkRawDenPos capPR capZR = true := by decide +kernel
lemma hDist : checkPRDistinct capPR = true := by decide +kernel
lemma hPos : checkFacesPosRaw capC capPR = true := by decide +kernel
lemma hFDist : checkCapFacesDistinct capC = true := by decide +kernel
lemma hShared : checkCapSharedEdgesInt capC = true := by decide +kernel
lemma hOpp : checkEdgeOppOrient capC = true := by decide +kernel

@[expose] noncomputable def capAC : AsymptoticCap :=
  ofAnisoRatCap 1 1 (by decide) (by decide) capC capPR capZR hDen hDist hPos hFDist hShared hOpp

lemma hGrad : checkGradsRaw capC capPR capZR capGradR = true := by decide +kernel
lemma hNbrs : checkNbrs capC capNbrs = true := by decide +kernel
lemma hLeftF : checkLeftF capC capNbrs capLeftF = true := by decide +kernel
lemma hKap : checkKappasRaw capC capGradR capNbrs capLeftF capKapR capKapDen = true := by decide +kernel

end Durer.Champions.Lens87ZeroDeg3.Bot

end
