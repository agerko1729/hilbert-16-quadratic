import SkiesBirchTrip261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Birch
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)

open Chambers.Affine Trine
variable {a:Price} {R:ℝ}
theorem fresh (h:Cool p) (he:grade p=0) (hr:0<R):
    ∃b∈Metric.ball (bud p) R,0<grade (form (truck p b)):=by
  have hu:p.q*p.A-p.k<0:=by
    rw [h.grade,score] at he
    exact neg_of_mul_neg_left (by linarith only [he,mul_pos (mul_pos h.k_pos (sq_pos_of_pos (add_pos zero_lt_one h.pos))) h.angle]) h.away.le
  let g:=fun t:ℝ=>(p.A,p.e+t)
  have hc:Continuous g:=by unfold g;fun_prop
  have hv:g 0=bud p:=by simp [g,bud]
  have ht:Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (bud p)):=hv ▸ (hc.tendsto _).mono_left nhdsWithin_le_nhds
  obtain ⟨t,hx,hy⟩:=((ht.eventually (Metric.ball_mem_nhds _ hr)).and self_mem_nhdsWithin).exists
  have hh:grade (form (truck p (g t)))=grade p-(p.q*p.A-p.k)*t:=by
    simp only [grade,Shelf.power,Shelf.red,Basin.form,truck,g,Params.t,Params.θ,Params.k];ring
  exact ⟨_,hx,hh.symm ▸ (by rw [he];exact sub_pos.mpr (mul_neg_of_neg_of_pos hu hy))⟩
theorem Floor.excluded (h:Floor (Stray v) a v p y):False:=by
  have he:=h.zero
  have hu:Focused.strength p<5:=lt_of_not_ge fun h₅=>(h.cost.frost h.cool.broad h₅).ne he
  obtain ⟨w,hw⟩:=h.act.install
  obtain ⟨R,hR,T,hT,hG⟩:=covers hw h.cool he.ge hu
  obtain ⟨b,hb,hd⟩:=fresh h.cool he hR
  let u:=form (truck p b)
  obtain ⟨hc,ha,hf,_⟩:=hG b hb 0 ⟨le_rfl,hT.le⟩
  obtain ⟨r,hr⟩:=ha.install
  obtain ⟨s,hs,hh⟩:=origin hr
  have hl:ell r<0:=neg_of_mul_pos_right (hh.symm.trans_gt hd) (neg_nonpos.mpr hs.le)
  have hj:=clean hr hc hd.le hf
  have ho:=Coast.Wave.clear_linked hr.h hr.south.le hl hj
  have hx:Continuous (fun z:Zone=>bud (form z.1)):=by unfold bud Basin.form;fun_prop
  obtain ⟨z,hz,hp⟩:=mem_closure_iff_nhds.mp h.near _ (hx.continuousAt.eventually (Metric.ball_mem_nhds _ hR))
  obtain ⟨x,hi,hn⟩:=hp.stay
  have hU:=truck_eq hp.glow.toRest (h.act.1.1.symm.trans hp.act.1.1) (h.act.1.2.symm.trans hp.act.1.2)
  have hi':v.Installed (form (truck p (bud (form z.1)))) x:=by rw [hU];exact hi
  exact hn (ho.prepend (hG.trip hT hz hb hi' (hp.glow.outer hi).lift hr (Coast.lift_clean hr.h one_ne_zero hl.ne hj)))
theorem source {w:Data} (h:Coast.Outer 1 w):Jet.Linked w:=by
  obtain ⟨v,p,hp,ht⟩:=opening h
  obtain ⟨a,y,hc⟩:=hp.afford
  by_contra! hn
  obtain ⟨u,t,hu⟩:=floor (show Stop (Stray v) a v p y from ⟨hc,hp,ht.active,_,ht,hn⟩)
  exact hu.excluded
end Chambers.Skies.Median.Haven.Birch
namespace Chambers.Skies.Median.Coast
open Chambers.Affine Trine
variable {w:Data}
theorem reached {x:Data} (hx:Backing 1 1 x) (hp:Plain x) (hg:Through x) (hk:¬neutral (atRate x 0).f):East x:=by
  have hj:JoinedIn U x.f x.f:=.refl hx.1.reg
  obtain ⟨hv,h₁|h₁⟩:=dock hx hp hg hk
  · have hh:ell (atRate x 0)<0:=by change ell x<0;linarith only [h₁.1]
    exact ⟨_,hx.1.reg,(Wave.clear_linked (at_roots hx.1.h 0) hx.2.1.le hh h₁.2).prepend hv,hj⟩
  exact ⟨_,hx.1.reg,(Haven.Birch.source h₁).prepend hv,hj⟩
end Chambers.Skies.Median.Coast