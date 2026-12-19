import ZgladePond261
import AscendDuneRillCanvas261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune.Glade
open FourCycles Confinement Restoration One.Stable
open Chambers.Affine
open Bautin (model)
open Bautin.Sky (Flight Roof)
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
local notation "Δ" => Duets.D
variable {p c:Params} {v:Shelf.Site} {x y r t s:ℝ} {f:Coeff} {m:Plane}

open Arch.Arc.Loom (Scene scene)
open Arch.Sap
def Pool (v:Shelf.Site) (r:ℝ):=∀ᶠw in 𝓝 v, ∃m,Pond (param w) m r
def Foam (v:Shelf.Site) (r:ℝ):=∃m x,Pond (param v) m r∧x∈Ioo 0 r∧0<Δ (param v) m x

theorem Summit.pool (h:Summit p):∃r>0,Pool (codeP p) r:=by
  let w:=h.burn
  obtain ⟨_,P,hP⟩:=w.warm
  let ht:=h.polar.zeroTrace
  obtain ⟨H⟩:=ht.sectionFlow
  obtain ⟨R,hR,hg⟩:=prod_radius (FourCycles.Confinement.Hopf.hasRay H ht)
  obtain ⟨r,hr,h₁⟩:=Chambers.Hopf.stable_test P ht (mul_pos_of_neg_of_neg hP (show (-1:ℝ)<0 by norm_num)) hR
  obtain ⟨a⟩:=scene h.toSun (m:=vertex p) h.pos h.rest.zero h.rest.positive
  have hd:Tendsto (fun u=>(model (param u),a.mark u)) (𝓝 (codeP p)) (𝓝 (model p,vertex p)):=by
    simpa only [Shelf.recover,a.point] using ((Shelf.works (v:=codeP p) h.left).prodMk a.smooth.continuousAt).tendsto
  have hQ:Continuous (fun u:Coeff×Plane=>4*det u.1 u.2-(tr u.1 u.2)^2):=by
    unfold det tr;fun_prop
  have he:0<4*det (model p) (vertex p)-(tr (model p) (vertex p))^2:=by
    rw [←trace,←determinant,h.rest.weak,zero_pow (by decide),sub_zero]
    exact mul_pos (by norm_num) h.rest.positive
  have hθ:ContinuousAt (fun w:Shelf.Site=>(param w).θ) (codeP p):=by
    have hq:0<(codeP p).1.1:=h.left
    have hk:0<1-(codeP p).1.1:=h.toSun.k_pos
    unfold Params.θ Params.k Shelf.form;fun_prop (disch:=positivity)
  refine ⟨r,hr.1,?_⟩
  filter_upwards [Stream.Rill.Scene.visible a h.toGood h.pos,hd.eventually h₁,hd.eventually ((Chambers.Hopf.params.tendsto _).eventually hg),
    hd.eventually (hQ.continuousAt.eventually_mem (Ioi_mem_nhds he)),hθ.eventually_mem (Iio_mem_nhds (by simpa using h.angle))]
      with u ⟨hy,hz,hu⟩ h₁ hg he hθ
  rw [←trace,←determinant] at he
  refine ⟨a.mark u,hu,hθ,hy,⟨hz,sub_pos.mp he⟩,?_,?_⟩
  · simp only [FourCycles.Flow.field_coefficients,model_field] at hg
    exact fun y hy=>hg y (by rw [abs_of_pos hy.1];exact hy.2.trans_lt hr.2) hz hy.1
  simpa [Chambers.Hopf.displacement,model_field] using h₁ ((evalu ..).symm.trans hz)

theorem Pool.keep (h:Pool v r) (k:Foam v r):∀ᶠw in 𝓝 v,Foam w r:=by
  obtain ⟨m,x,g,hx,hD⟩:=k
  obtain ⟨a,ha,hh,he,_⟩:=Shelf.branch (b:=m) g.left g.up g.zero (good_det g.good)
  rw [←ha] at g hD
  filter_upwards [h,he,hh.continuousAt.snd.eventually_mem (Ioi_mem_nhds g.up),
    (Shelf.fixed_ray g.left hh (g.stem _ (Ioo_subset_Ioc_self hx)) g.zero).eventually_mem (Ioi_mem_nhds hD)]
      with w ⟨b,g⟩ he hy hD
  rw [g.toSun.upper_eq g.pure g.up g.zero hy he] at hD
  exact ⟨b,x,g,hx,hD⟩

theorem Pool.cold (h:Pool (codeP p) r) (k:Foam (codeP p) r) (hv:(codeP p).2.2.2<0):
    ¬Nonempty (Flight p):=by
  have hT:Tendsto (fun t=>codeP (drive.shift p t)) (𝓝 (0:ℝ)) (𝓝 (codeP p)):=by
    simpa only [Drive.zero] using (code_shift drive p).tendsto 0
  have hc:∀ᶠw in 𝓝 (codeP p),w.2.2.2<0:=continuousAt_snd.snd.snd.eventually_mem (Iio_mem_nhds hv)
  obtain ⟨t,ht,hf,hv⟩:=((Sheet.sign_freq false).and_eventually (hT.eventually ((h.keep k).and hc))).exists
  obtain ⟨m,x,g,hx,hD⟩:=hf
  rw [Shelf.recover] at g hD
  have hc:=g.toGood.heat (b:=true) g.up g.zero ((height_eq g.range).trans_lt hv)
  exact fired_no_front ht g.toGood (falls g.toGood g.angle hc (g.pair hc hx hD).some)

theorem Pool.weak (h:Pool (codeP p) r) (hr:0<r) (g:Pole p)
    (hw:5≤Focused.strength p) (hA:p.k<p.q*p.A):¬Nonempty (Flight p):=by
  have hT:Tendsto (fun t=>codeP (drive.shift p t)) (𝓝 (0:ℝ)) (𝓝 (codeP p)):=by
    simpa only [Drive.zero] using (code_shift drive p).tendsto 0
  obtain ⟨t,ht,m,k⟩:=((Sheet.sign_freq false).and_eventually (hT.eventually h)).exists
  rw [Shelf.recover] at k
  change 0<t at ht
  have hV:0<(drive.shift p t).R (drive.shift p t).A:=by
    rw [Drive.shifted_A,Drive.shifted_R,g.rest.flat];simpa [drive,Drive.eval] using ht
  have hV:=k.toGood.heat (b:=false) k.up k.zero hV
  obtain ⟨x,hx⟩:=k.hot hr hV
  refine fired_no_front ht k.toGood ⟨x,hx,fun _ _ hd=>lt_of_not_ge fun hn=>?_⟩
  rcases shorter (k.toSun.large k.angle) k.away.le hV hd hn with hl|hl
  · exact hw.not_gt hl
  change Dune.Stream.lo p<0 at hl
  unfold Dune.Stream.lo at hl
  linarith only [hl,hA,g.pos]

end Chambers.Ascend.Dune.Glade
