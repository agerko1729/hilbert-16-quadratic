import DeltaTube261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Jetty.Triangle
variable {v w:Space} {x y l u s b K:ℝ}
open FourCycles (Params)
open ChamberPressure (Branch)
variable {p:Params} {σ:ℝ}
open Sct.Jump (Site decode)
open Sct.Jump.Fade (tower)
open Dock (baseC ocean Chart Label)
open Bautin (model)
variable {a δ q C A q' C':ℝ} {f f':Coeff}
theorem tube.join (h:tube a b δ A) (hq:q∈Icc a b) (hr:q'∈Icc a b)
    (hc:baseC q+δ≤C) (hc':baseC q'+δ≤C') (hf:Label f (ocean q C A)) (hg:Label f' (ocean q' C' A)):
    JoinedIn U f f':=by
  let S:=Icc a b ×ˢ Ici δ
  let W:=↥S
  let : PreconnectedSpace W:=Subtype.preconnectedSpace (isPreconnected_Icc.prod isPreconnected_Ici)
  let P:W→Space:=fun z=>((z.val.1,baseC z.val.1+z.val.2),A)
  let T:=tower ∘ P
  have ha (z:W):Chart (P z) ∧ ∀ f,Label f (decode (T z)) → ¬circuit (model (decode (T z))):=
    h _ z.property.1 _ (add_le_add_right z.property.2 _)
  have hj:Continuous T:=by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hk:= (ha z).1
    have hw:ContinuousAt (fun z:W=>z.val.1) z:=(continuous_fst.comp continuous_subtype_val).continuousAt
    have hv:ContinuousAt (fun z:W=>baseC z.val.1) z:=(breg ⟨hk.1,hk.2.1⟩).comp (x:=z) (f:=fun w:W=>w.val.1) hw
    exact hk.smooth.continuousAt.comp ((hw.prodMk (hv.add
      (continuous_snd.comp continuous_subtype_val).continuousAt)).prodMk continuousAt_const)
  let i:W:=⟨(q,C-baseC q),hq,show δ≤C-baseC q by linarith only [hc]⟩
  let j:W:=⟨(q',C'-baseC q'),hr,show δ≤C'-baseC q' by linarith only [hc']⟩
  have hi:decode (T i)=ocean q C A:=by simp [T,P,i,ocean]
  have hg':decode (T j)=ocean q' C' A:=by simp [T,P,j,ocean]
  have hy:=flow hj (fun y=>(ha y).1.dock) (fun y=>(ha y).2 f) (i:=i) (hi.symm ▸ hf) j
  exact (ha j).1.dock.unique hy (hg'.symm ▸ hg) ((ha j).2 f hy)
end Chambers.Jetty.Triangle
namespace Chambers.Jetty
open FourCycles (Params)
open Bautin (model)
theorem negative_sink_pair {p v:Params} {x y:Plane} (hp:Ascend.LeastSide p) (hv:Ascend.LeastSide v)
    (hx:Corners.Loaded 2 (model p) x) (hy:Corners.Loaded 2 (model v) y)
    (ht:p.field.trace x<0) (hu:v.field.trace y<0):JoinedIn U (model p) (model v):=by
  let a:=min p.q v.q
  let b:=max p.q v.q
  let δ:=min p.θ v.θ
  have hd:0<δ:=lt_min hp.theta hv.theta
  have ha: -1/2<a:=lt_min (by linarith only [hp.left]) (by linarith only [hv.left])
  have hb:b<0:=max_lt hp.right hv.right
  have hh:Icc a b⊆Ioo (-1/2) 0:=fun _ h=>⟨ha.trans_le h.1,h.2.trans_lt hb⟩
  obtain ⟨A,h,hA,hB⟩:=((Triangle.wide hd hh).and ((eventually_ge_atTop p.A).and (eventually_ge_atTop v.A))).exists
  obtain ⟨C,hC,_,hj⟩:=Dock.unlimited hp ht hx hA
  obtain ⟨D,hD,_,hk⟩:=Dock.unlimited hv hu hy hB
  have h₁:δ≤p.C-Dock.baseC p.q:=(min_le_left ..).trans_eq (Dock.theta_eq p)
  have h₂:δ≤v.C-Dock.baseC v.q:=(min_le_right ..).trans_eq (Dock.theta_eq v)
  exact h.join ⟨min_le_left ..,le_max_left ..⟩ ⟨min_le_right ..,le_max_right ..⟩
    (by linarith only [h₁,hC]) (by linarith only [h₂,hD]) hj hk
end Chambers.Jetty