import ZephyrWaveEdge261
import ZephyrBluffSeed261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} 
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p:Params} {s w:ℝ}

namespace Tidepool
open Stream (P)
open Stream.Rill
open Arch.Arc.Loom (Scene)
open Slope (Peak)
open Slope.Ridge (pay)
variable {u d:Base} {t e T:ℝ} {i:Plane}
theorem joined (h:Bay p m) (ht:p.field.trace m=0) (ha:Basin.Area p):m=vertex p∧Rest p:=by
  obtain ⟨_,hx,_,_,he⟩:=station h.region h.zero
  rw [ht,Params.h] at he
  have hh:=(div_eq_zero_iff.mp he.symm).resolve_right h.upper.ne'
  have hp:0<m.2:=h.upper
  have hy:m.2=p.A:=sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (by positivity))
  have hm:m=vertex p:=by
    refine Prod.ext ?_ hy
    change m.1= -p.t
    rw [hx,hy,p.xNull_eq];field_simp [h.region.pos.ne']
  exact ⟨hm,h.region,zero_heat h.region h.upper h.zero ht,ha.theta.trans ha.back,hm ▸ h.positive⟩
theorem nonneg (h:Basin.Area p):0≤Ascend.score p:=by
  have hh:=h.cut
  have ht:0<1+p.A:=by linarith only [h.large]
  have hk:=h.k_pos
  have hv:p.f p.p=(p.k-p.q*p.A)/(p.k*(1+p.A)^2):=by
    unfold Params.f Params.p;field_simp;unfold Params.k;ring
  rw [hv,←mul_div_assoc,div_le_iff₀ (mul_pos hk (sq_pos_of_pos ht))] at hh
  unfold Ascend.score;linarith only [hh]

open Joint
theorem vanished (h:Rest p) (hs:0<Ascend.score p) (a:Scene p (vertex p)) (hb:NearStone f p 0):False:=by
  let v:=codeP p
  let M:=a.mark
  have he:M v=vertex p:=a.point
  have ha:AnalyticAt ℝ M v:=a.smooth
  have hz:vel (model p) (M v)=0:=by rw [he,←evalu,h.zero]
  have ht:tr (model p) (M v)=0:=by rw [he,←trace,h.weak]
  have hv:0<det (model p) (M v):=by rw [he,←determinant];exact h.positive
  have h₁:0<Chambers.Hopf.first (model p) (M v):=by rw [he];exact Brook.pos_first h hs
  obtain ⟨U,hR,hc⟩:=Chambers.Hopf.cubic hz ht hv h₁.ne'
  obtain ⟨δ,hδ,hH⟩:=shrinks (Chambers.Hopf.zeroTrace ht hv) hR
  have hN:∀ᶠu:Shelf.Site×ℝ in 𝓝 (v,0),dist (launch (M u.1) u.2) (M v)<δ:=by
    have hK:ContinuousAt (fun u:Shelf.Site×ℝ=>M u.1) (v,0):=
      ha.continuousAt.comp (x:=(v,0)) (f:=Prod.fst) continuousAt_fst
    have hh:ContinuousAt (fun u:Shelf.Site×ℝ=>launch (M u.1) u.2) (v,0):=by unfold launch;fun_prop
    exact hh.eventually_mem (show Metric.ball (M v) δ∈𝓝 (launch (M v) 0) by
      rw [show launch (M v) 0=M v by simp [launch]];exact Metric.ball_mem_nhds _ hδ)
  let F:=fun w=>(model (param w),M w)
  have hl:Tendsto F (𝓝 v) (𝓝 (model p,M v)):=by
    simpa only [v,Shelf.recover] using ((Shelf.works (v:=codeP p) h.left).prodMk ha.continuousAt).tendsto
  obtain ⟨⟨w,x⟩,hm,hh,hc,hK⟩:=((hb.tracks a h.pos).and_eventually ((continuousAt_fst.eventually
    (((Chambers.Hopf.params.tendsto _).comp hl).eventually hH)).and ((continuousAt_fst.eventually (hl.eventually (hc 1 zero_lt_one))).and hN))).exists
  have hx:Cross (param w) (M w) x:=hm.hit
  have hot:=(hm.cold)
  have hne:=hm.flat
  have hb:range hx.L.z∈Chambers.Hopf.small (model (param w)) (M w) U:=by
    simp only [Function.comp_apply,F,model_field,Flow.field_coefficients] at hh
    rw [Chambers.Hopf.small,model_field]
    exact ⟨hx.periodic,hh (horiz _) hx.zero _ hx.periodic hx.surrounds
      ⟨_,hx.launch_mem,hK⟩⟩
  have h₀:vel (model (param w)) (M w)=0:=(evalu ..).symm.trans hx.zero
  obtain ⟨G,hG,_,hg⟩:=(hc h₀).2 (mul_neg_of_neg_of_pos ((trace ..).symm.trans_lt hot) h₁)
  dsimp only [F] at hG hg
  rw [hg,mem_singleton_iff] at hb
  rw [←hb,model_field] at hG
  exact (Arch.Linen.slope_ne hx hG.2 hne).elim


end Tidepool

end Zephyr
end Chambers.Ascend.Dune
