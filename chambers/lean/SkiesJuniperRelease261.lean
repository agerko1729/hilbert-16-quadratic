import SkiesJuniperCharge261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Juniper
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.Variation (κ b₀)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
open Ascend.Joint
open Ascend.Motion (col)
open Bautin.Sky.Press (V)
open FourCycles
open Yew (pull mass)
variable {m:Maps} {p:Params} {D:Point→ℝ} {u:Point} {x y d e:ℝ}

variable {t:ℝ}


open Holly (Span)


open ChamberWeakBound (X)
open Motion (Q)
open Sycamore (price bend velocity)
open Birch (slide damping)
variable {a:Base→Plane}

def Wind (p:Params) (k:Base):=∀ᶠw:Base×Base in 𝓝 (base p,k),Span (fit p w.1)→Cypress.pushes (fit p w.1) w.2 (-1)
structure Good (p:Params) (y:ℝ) (k:Base):Prop where
  up:0<k.1
  low:gain p y k<0
  wind:Wind p k
theorem Good.near {k:Base} (h:Good p y k):∀ᶠj in 𝓝 k,Good p y j:=by
  have hc:Continuous (gain p y):=by unfold gain Basin.speed;fun_prop
  filter_upwards [continuousAt_fst.eventually_const_lt h.up,hc.continuousAt.eventually_lt_const h.low,
    (continuousAt_const.prodMk continuousAt_id).eventually (eventually_eventually_nhds.mpr h.wind)] with z hh hl hv
  exact ⟨hh,hl,hv⟩
theorem release (hp:Area p) (hq:0<p.q) (hs:AnalyticAt ℝ a (base p))
    (hc:Cross p (a (base p)) x) (ht:p.field.trace (a (base p))<0) (hd:deriv (Confinement.delta p.field (a (base p))) x=0)
    (hy:y∈Ioo (0:ℝ) 1) (hv:well p y<0):
    let D:=gapD p a
    let w:=loc p x
    ∃k:Base,Good p y k∧col D (0,k) w=0∧(Q D w rad rad=0→0<Q D w rad (0,k)):=by
  let D:=gapD p a
  let w:=loc p x
  have h:=hp.mode hc ht hd.le
  have hf:=h.resolve_right (fun e=>hq.not_ge e.2.2.1.le)
  obtain ⟨hD,hr,hb,hi⟩:=Basin.action h rfl hs hc ht hd
  have hk:0<κ p:=div_pos ((div_pos_iff_of_pos_right (add_pos zero_lt_one hp.pos)).mp hf.2.2.1) hp.pos
  have hu:D w=0:=sub_eq_zero.mpr hc.fix
  obtain ⟨b⟩:=Joint.raw (p:=p) hs hc.pos hc.zero hc.ray hu
  obtain ⟨m,hm,hh⟩:=b.on_launch hp.range
  obtain ⟨d,hd,e,he,hl,hz,hq'⟩:=charge hp hq hs hc ht hd hy hv
  have hC:Cypress.Critical m p D (w,d,e):=by
    refine ⟨hh,hp,hq,hk,?_,hu,hr,hz⟩
    change (m.run w 0).2<p.A
    rw [show m.run w 0=m.sec w from hh.start.self_of_nhds,hm]
    simpa [sect,w,loc,FourCycles.launch] using Sycamore.less_A hp hq hc.zero hc.pos ht

  let k:= -(pull p d e).2
  have heq:((0,k):Point)= -pull p d e:=Prod.ext (by simp [Yew.pull,Basin.compete,Joint.pure,bias,shear]) rfl
  refine ⟨k,⟨?_,gain_pull hp hy hv hk.le hl.le,?_⟩,?_,?_⟩
  · unfold k;rw [Yew.pull_eq];exact neg_pos.mpr (Bautin.Sky.Press.stem hp)
  · have hj:=thrust hC hm hd he (s:= -1) (r:= -1) (by norm_num)
    rw [neg_one_smul] at hj
    have hv:Continuous (fun b:Base×Base=>((x,b.1),b.2)):=by fun_prop
    exact (hv.tendsto (base p,k)).eventually hj
  · rw [heq,col,map_neg,neg_eq_zero];exact hz
  intro he
  rw [heq,Q,map_neg,neg_pos]
  exact hq' he
end Chambers.Skies.Median.Haven.Juniper