import AscendDuneGladeFacet261
import AscendDuneLinenSeed261
import AscendDuneBraidCrest261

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


namespace Glade
open FourCycles Confinement Restoration One.Stable
open Duets (Cold)
open Gulf (Rail Desk)
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index

open Arch.Arc.Loom (scene Scene ray touch_closed)
def land (f:Coeff):Set Row:={w|∃m,Pin f (param w.1) m w.2}
def bud (f:Coeff) (p:Params) (x:ℝ):=pt p x∈closure (land f)
theorem grow (j:Pin f p m x):pt p x∈land f:=by
  exact ⟨m,by simpa [pt] using j⟩
theorem bud.touch (h:bud f p x):Touch 2 true f (codeP p):=by
  apply closure_minimal (s:=land f) (t:=Prod.fst ⁻¹' {v|Touch 2 true f v}) ?_
    ((touch_closed 2 true f).preimage continuous_fst) h
  rintro u ⟨m,hh⟩;simpa using hh.touch
theorem bud.radius (h:bud f p x):0≤x:=by
  apply closure_minimal (s:=land f) (t:=Prod.snd ⁻¹' Ici 0) ?_ (isClosed_Ici.preimage continuous_snd) h
  rintro u ⟨m,hh⟩;exact hh.edge.ray.pos.le

theorem faces (h:BasePoint p m) (a:Scene p m):
    ∀ᶠv in 𝓝 (pt p x),∀z,Pin f (param v.1) z v.2→z=a.mark v.1:=by
  have hv:=continuousAt_fst (p:=pt p x)
  have he:0<(a.mark (codeP p)).2:=by rw [a.point];exact h.base.2.1
  filter_upwards [hv.eventually a.solved,hv.eventually (a.smooth.continuousAt.snd.eventually_mem (Ioi_mem_nhds he))]
    with v hz hy z j
  exact j.toSun.upper_eq j.pure hy hz j.edge.pos j.edge.zero
theorem bud.flat (h:bud f p x) (w:BasePoint p m) (hx:Cross p m x):deriv (Δ p m) x=0:=by
  obtain ⟨a⟩:=scene w.toSun hx.pos hx.zero w.positive
  have he:AnalyticAt ℝ a.gap (pt p x):=(a.reg w.toSun hx.ray hx.zero).1
  rw [a.slope_here he]
  by_contra hn
  have ht:=((Motion.col_reg he ray).continuousAt.eventually_ne hn).and he.eventually_analyticAt
  obtain ⟨u,⟨m,j⟩,h₀,h₁,h₂⟩:=((mem_closure_iff_frequently.mp h).and_eventually
    ((faces (f:=f) w a).and ht)).exists
  have hu:=j.flat
  rw [h₀ _ j,a.slope_eq h₂.differentiableAt] at hu
  exact h₁ hu
theorem bud.score (h:bud f p 0) (w:BasePoint p m) (hv:p.α=0):Ascend.score p=0:=by
  obtain ⟨rfl,k⟩:=w.joined hv
  obtain ⟨a⟩:=scene w.toSun w.pos k.zero k.positive
  have hz:vel (model p) (vertex p)=0:=(evalu ..).symm.trans k.zero
  have ht:tr (model p) (vertex p)=0:=(trace ..).symm.trans k.weak
  have hh:0<det (model p) (vertex p):=(determinant ..).symm.trans_gt k.positive
  have hD:Chambers.Hopf.first (model p) (vertex p)=0:=by
    by_contra hn
    obtain ⟨R,hR,hc⟩:=Chambers.Hopf.cubic hz ht hh hn
    obtain ⟨δ,hδ,hH⟩:=shrinks (Chambers.Hopf.zeroTrace ht hh) hR
    let F:=fun v:Row=>(model (param v.1),a.mark v.1)
    have hl:Tendsto F (𝓝 (pt p 0)) (𝓝 (model p,vertex p)):=by
      have hu:=((Shelf.works (v:=codeP p) w.left).prodMk a.smooth.continuousAt).tendsto
      simp only [Shelf.recover,a.point] at hu
      exact hu.comp (continuousAt_fst (p:=pt p 0))
    have hs:∀ᶠv in 𝓝 (pt p 0),dist (launch (a.mark v.1) v.2) (vertex p)<δ:=by
      have ht:=((show Continuous (fun v:Plane×ℝ=>launch v.1 v.2) by unfold launch;fun_prop).tendsto (vertex p,0)).comp
        (hl.snd_nhds.prodMk_nhds (continuousAt_snd (p:=pt p 0)))
      have he:launch (vertex p) 0=vertex p:=by simp [launch]
      rw [he] at ht
      exact ht.eventually (Metric.ball_mem_nhds _ hδ)
    obtain ⟨v,⟨m,j⟩,hm,hs,hc,hh⟩:=((mem_closure_iff_frequently.mp h).and_eventually ((faces (f:=f) w a).and
      (hs.and ((hl.eventually (hc 1 zero_lt_one)).and (((Chambers.Hopf.params.tendsto _).comp hl).eventually hH))))).exists
    have he:=hm m j
    subst m
    let hx:=j.edge
    have hB:range hx.L.z∈Chambers.Hopf.small (model (param v.1)) (a.mark v.1) R:=by
      simp only [Function.comp_apply,F,model_field,Flow.field_coefficients] at hh
      rw [Chambers.Hopf.small,model_field]
      exact ⟨hx.periodic,hh (horiz _) hx.zero _ hx.periodic hx.surrounds ⟨_,hx.launch_mem,hs⟩⟩
    have h₀:vel (model (param v.1)) (a.mark v.1)=0:=(evalu ..).symm.trans hx.zero
    have hT:tr (model (param v.1)) (a.mark v.1)<0:=(trace ..).symm.trans_lt j.cold
    rcases (show Chambers.Hopf.first (model p) (vertex p)≠0 from hn).lt_or_gt with hk|hk
    · have he:=(hc h₀).1 (mul_pos_of_neg_of_neg hT hk)
      dsimp only [F] at he;rw [he] at hB;exact hB
    obtain ⟨G,hG,_,hg⟩:=(hc h₀).2 (mul_neg_of_neg_of_pos hT hk)
    dsimp only [F] at hG hg
    rw [hg,mem_singleton_iff] at hB
    rw [←hB,model_field] at hG
    exact Arch.Linen.slope_ne hx hG.2 j.flat
  have hh:=k.first
  rw [hD,mul_zero,eq_comm,mul_eq_zero] at hh
  exact hh.resolve_left w.pos.ne'

end Glade

end Chambers.Ascend.Dune
