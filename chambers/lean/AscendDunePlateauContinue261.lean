import AscendDunePlateauWind261
import AscendDuneBraidWindow261
import AscendBasinPatch261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D


namespace Plateau
open Arch.Arc
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index

open Loom
open Loom.Boom.Splash (Travel)
open Braid (Facet Pin bud)
open FourCycles.Variation (κ)
variable {g:ℝ→Params} {d:Base} {k:ℝ}

theorem near (h:Pin f p m x):∀ᶠw:Pair in 𝓝 (codeP p,x),∀m,Cross (param w.1) m w.2 →
    deriv (Δ (param w.1) m) w.2=0 → Pin f (param w.1) m w.2:=by
  obtain ⟨v⟩:=scene h.toSun h.edge.pos h.edge.zero ((determinant ..).trans_gt (h.pure _ ((evalu ..).symm.trans h.edge.zero)))
  have hd:=(v.reg h.toSun h.edge.ray h.edge.zero).1
  have hg:AnalyticAt ℝ v.second (codeP p,x):=Motion.col_reg (Motion.col_reg hd ray) ray
  have he:v.second (codeP p,x)<0:=(v.second_here hd).symm.trans_lt h.bent
  filter_upwards [h.near,continuousAt_fst.eventually (Braid.visible h.facet v),
    hg.continuousAt.eventually_mem (Iio_mem_nhds he),hd.eventually_analyticAt] with w hh ⟨hG,hθ,hy,hz,ht⟩ he hd m hx hv
  have hm:=hG.toSun.upper_eq hG.pure hy hz hx.pos hx.zero
  subst m
  exact hh _ ⟨hG,Braid.region hG.toSun hθ hG.away.le hx ht hv.le,ht,hx,hv,(v.second_eq hd).trans_lt he⟩

def Carries (g:ℝ→Params) (x t:ℝ):=Good (g t)∧0<(g t).θ∧
    (∃m,Cross (g t) m x ∧ deriv (Δ (g t) m) x=0)∧∃v k a,Travel g v k a t ∧ Mesa.Push (g t) k v

theorem arrives (h:Carries g x t) (hJ:∀ᶠs in 𝓝[<] t,∃m,Pin f (g s) m x):∃m,Pin f (g t) m x:=by
  obtain ⟨w,ht,⟨m,hx,hD⟩,v,k,a,hG,hP⟩:=h
  let p:=g t
  have hB:bud f p x:=isClosed_closure.mem_of_tendsto
    ((hG.code.prodMk continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds)
    (hJ.mono fun _ ⟨_,hj⟩=>subset_closure (Braid.grow hj))
  have hC:ContinuousAt (fun s=>Basin.code (g s)) t:=
    (hG.code.fst.prodMk hG.hold.route.continuousAt)
  have hi:Basin.Index p:=⟨by linarith only [w.left],hP.high,w.left.ne',w.down.ne,ht⟩
  have ha:Basin.Area p:=Basin.Area.closed hi (hC.tendsto.mono_left nhdsWithin_le_nhds)
    (hJ.mono fun _ ⟨_,hj⟩=>hj.small)
  have hp:0<p.α:=by
    apply ha.alpha.lt_of_ne
    intro he
    let hW:=hB.shrink w ha he.symm
    have hm:m=vertex p:=w.toSun.upper_eq w.pure w.pos hW.mark.zero hx.pos hx.zero
    exact hW.empty x (hm ▸ hx)
  let kF:=hB.facet w ha hx hp
  have hc:¬circuit (model p):=by
    intro hc
    rcases w.toSun.emits w.pure hc with hF|hF
    swap;exact Wing.impossible hF.some w.toSun.flip.range (Braid.back w.toSun ha)
    have hk:0<κ p:=div_pos (neg_pos.mpr kF.low) w.pos
    obtain ⟨l,r,hr,he⟩:=Mesa.downward hF.some hP hk.le
    exact Mesa.avoid hG l w hr he (hJ.frequently.mono fun _ ⟨m,hj⟩=>⟨m,x,hj⟩)
  exact ⟨m,w,ha,hc,kF.cold,hx,hD,hB.touch⟩

theorem carry (h₀:∃m,Pin f (g a) m x) (h:∀t∈Icc a b,Carries g x t):
    ∀t∈Icc a b,∃m,Pin f (g t) m x:=by
  apply Duets.forever (Q:=fun t=>∃m,Pin f (g t) m x) h₀
  · rintro t ht ⟨_,hJ⟩
    obtain ⟨_,_,_,hG,_⟩:=(h t ht).2.2.2
    filter_upwards [(hG.code.prodMk continuousAt_const).eventually (near hJ)] with s hs he
    rw [Shelf.recover] at hs
    obtain ⟨m,hx,hD⟩:=(h s he).2.2.1
    exact ⟨m,hs _ hx hD⟩
  intro t ht hJ
  apply arrives (h _ (Ioc_subset_Icc_self ht))
  filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
  exact hJ s (Ioo_subset_Ico_self hs)
end Plateau

end Chambers.Ascend.Dune
