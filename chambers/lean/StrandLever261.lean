import StrandWall261

/-! At an active lower collision the
    splitting derivative in the pressure
    y+z is strictly positive. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire
open FourCycles
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move)

open ChamberAscent (Kv Row Identity)
open ChamberMassBridge
open ChamberTimeIntegral (jDir eDir)
open ChamberEndpointVariation (outer)
variable {q A α β θ v M m d S n : ℝ} {w:ℝ→ℝ}
theorem mean (p:ChamberAscent.Wall q A α β θ v) (G:ChamberAscent.Row q A w M m d S)
    (H:Identity q A α β θ M m d S) (hS:Kv q A v*M<S) (hn:A<n) (hc:ChamberLoopMass.Switch w n):
    0<m+v*M:=by
  obtain ⟨a,b,ha,hab,hb,hp⟩:=hc.interval
  obtain ⟨hI,hJ⟩:=G.lever p.small
  have hP (y:ℝ) (hy:y∈Ioi 0) : 0<ChamberAscent.linear v y:=add_pos hy p.vpos
  have he:=ChamberAscent.single hI.1 hJ.1 p.variational hP hc.hi hc.ho ha hab hb hp
  rw [hI.2,hJ.2] at he
  have ha0:0<A:=by linarith only [p.A2]
  have hmn:=p.variational ha0 (ha0.trans hn) hn
  obtain ⟨hd,hA,_,_⟩:=p.coeff
  have hpos:=mul_pos (mul_pos p.a0 hA) (sub_pos.mpr hS)
  have hf:=mul_pos p.b0 hd
  have hb1:=(mul_lt_mul_of_pos_left hmn hf).trans p.exceeds
  have hz:=p.balance H
  apply pos_of_mul_pos_right _ (sub_pos.mpr hb1).le
  linarith only [hpos,hz,mul_lt_mul_of_pos_left he hf]

theorem below_pole (hq:0<q) (ha:0<A) (hv:0<v):Kv q A v<v/(A+v):=by
  unfold Kv
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos (mul_pos hv (add_pos ha hv))
    (show 0<v+2*q*(A+v) by positivity)]

theorem lever {p:Params} {v:ℝ} (h:ChamberLoopMass.General p) (hv:Wall p v)
    (hw:ChamberAscent.Wall p.q p.A p.α p.β p.θ v) (c:ChamberRight.Homoclinic p):
    0<outer c eDir+v*outer c jDir:=by
  obtain ⟨hp,M,m,d,S,W,I,hM,_⟩:=physical h c
  have hs:=slope_signs hp h.q0 h.large h.C h.alpha (lt_add_of_pos_right _ c.top) c.saddle
  let B:=pack c hp (by linarith only [h.q0]) hs.1
  obtain ⟨n,hn,_,hc⟩:=ChamberLoopMass.switch B.pair
  rw [B.same] at hc
  have hS:=(pole c hp h.q0 (by linarith only [h.q1]) h.large h.C h.alpha W).2 v hv.1 hv.2
  have hk:=mul_lt_mul_of_pos_right (below_pole h.q0 hp.1 hv.1) hM
  have he:=mean hw W I (hk.trans hS) hn.1 hc
  let pb:ChamberCollision.Basic p:=⟨hp.1,h.q0,by linarith only [h.q1]⟩
  obtain ⟨hI,_⟩:=ChamberPhysicalRank.bundle pb h.large B W I
  obtain ⟨k,hk,ht⟩:=ChamberTimeIntegral.unbounded_solo_of_pos (by linarith only [h.q0]) hp B W.nrm.1 W.ave.1 hI
  have hb:=ChamberLoopGeometry.bottom c
  let g:=k*p.R (p.A-c.M)
  have hg:0<g:=mul_pos hk hb
  have hl (X:Column):g*outer c X=ChamberTimeIntegral.read B X M m:=by
    unfold outer g
    rw [mul_assoc,mul_div_cancel₀ _ hb.ne']
    simpa only [W.nrm.2,W.ave.2] using! (ht X).2
  have hj:g*outer c jDir=M:=by
    simpa only [ChamberTimeIntegral.read,jDir,zero_mul,one_mul,zero_add,add_zero] using hl jDir
  have hh:g*outer c eDir=m:=by
    simpa only [ChamberTimeIntegral.read,eDir,zero_mul,one_mul,zero_add,add_zero] using hl eDir
  apply pos_of_mul_pos_right _ hg.le
  rwa [mul_add,mul_left_comm g v,hj,hh]

theorem Down_wall {v:Site} {a:Site→Plane} {x y:ℝ} (k:Peak v a) (ha:0<(decode v).α)
    (hd:Down a v x) (hw:Wall (decode v) y):
    ChamberAscent.Wall (decode v).q (decode v).A (decode v).α (decode v).β (decode v).θ y:=by
  obtain ⟨G,_,hr⟩:=hd.1.ray.orbit k.eval hd.1.fix
  have he:=hd.2
  rw [Confinement.delta_eq hd.1.ray k.eval,sub_nonpos] at he
  exact ChamberAscentBridge.of_return k.well.mode k.eval (k.tr_neg ha) k.height (k.surrounds _ hr.periodic)
    hr he hw.1 hw.2 (hw.at_min k.well)
end Chambers.Sct.Jump.Wire