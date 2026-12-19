import SkiesSycamorePrice261
import SkiesSycamoreDrive261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Sycamore
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.Variation (κ b₀)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
open Ascend.Joint
open Ascend.Motion (col)
open Bautin.Sky.Press (V)
open ChamberWeakBound (X)
variable {m:Maps} {p:Params} {D:Point→ℝ} {u:Point} {x y d e:ℝ}

open Yew (pull)
open Motion (Q)
open FourCycles
variable {a:Base→Plane}
theorem less_A {n:Plane} (h:Area p) (hq:0<p.q) (hz:p.field.eval n=0) (hy:0<n.2) (ht:p.field.trace n<0):n.2<p.A:=by
  have he:=Yew.trace_id hq n
  rw [hz,Prod.snd_zero,mul_zero,zero_add] at he
  exact sub_neg.mp (neg_of_mul_neg_left (he.symm.trans_lt (mul_neg_of_pos_of_neg hy ht)) (add_pos zero_lt_one hy).le)
theorem pure_diff (p:Params) (D:Point→ℝ) (d x:ℝ):Joint.diffAt p D (pull p d 0) x=Joint.diffAt p D (Joint.pure p) x:=by
  simp only [Joint.diffAt,Yew.pull,mul_zero,zero_smul,sub_zero,Basin.compete,Q,col,map_sub,map_smul,smul_eq_mul]
  ring
theorem charge (hm:Regular m p D (loc p x)) (hp:Area p) (hq:0<p.q) (hk:0<κ p)
    (hz:D (loc p x)=0) (hr:col D rad (loc p x)=0) (hb:0<col D bias (loc p x))
    (hh:Q D (loc p x) rad rad=0→Joint.diffAt p D (Joint.pure p) x<0)
    (hy:y∈Ioo (0:ℝ) 1) (hv:well p y<0):
    ∃d>0,∃e>0,part p y+e*y-d<0∧col D (pull p d e) (loc p x)=0∧
      (Q D (loc p x) rad rad=0→Joint.diffAt p D (pull p d e) x<0):=by
  let d:=price D p (loc p x)
  obtain ⟨hl,hu⟩:=price_high hm hp hq hk rfl hz hr hb hy hv
  have hc:Continuous d:=by unfold d price;fun_prop
  have hv:Continuous (fun e=>part p y+e*y-d e):=by fun_prop
  have hj:∀ᶠe in 𝓝 (0:ℝ),Q D (loc p x) rad rad=0→Joint.diffAt p D (pull p (d e) e) x<0:=by
    by_cases h:Q D (loc p x) rad rad=0
    swap;exact Eventually.of_forall fun _ he=>(h he).elim
    have hf:Continuous (fun e=>Joint.diffAt p D (pull p (d e) e) x):=by
      unfold Joint.diffAt Q col Yew.pull Basin.compete;fun_prop
    exact (hf.continuousAt.eventually_lt_const (show Joint.diffAt p D (pull p (d 0) 0) x<0 by rw [pure_diff];exact hh h)).mono (fun _ he _=>he)
  have h₀:part p y+0*y-d 0<0:=by simpa [d] using sub_neg.mpr hu
  obtain ⟨e,he,hd,hg,hj⟩:=((show ∀ᶠe in 𝓝[>] (0:ℝ),0<e from self_mem_nhdsWithin).and
    (((hc.continuousAt.eventually_const_lt (show 0<d 0 from hl.trans hu)).and ((hv.continuousAt.eventually_lt_const h₀).and hj)).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨d e,hd,e,he,hg,price_eq hk hb,hj⟩
def Weather (p:Params) (D:Point→ℝ) (w:Point) (k:Base):=
  ∀ᶠz in 𝓝 (w,k),Area (fit p z.1.2)→D z.1=0→Cypress.pushes (fit p z.1.2) z.2 1
theorem neutral_step (hp:Area p) (hq:0<p.q) (hs:AnalyticAt ℝ a (base p))
    (hc:Cross p (a (base p)) x) (ht:p.field.trace (a (base p))<0) (hd:deriv (Confinement.delta p.field (a (base p))) x=0)
    (hy:y∈Ioo (0:ℝ) 1) (hv:well p y<0):
    let D:=gapD p a
    let w:=loc p x
    ∃(d e:ℝ)(g:Decline D w (pull p d e)),part p y+e*y-d<0∧
      HasDerivAt (fun t=>(g.path (w,t)).2) (pull p d e).2 0∧Weather p D w (pull p d e).2:=by
  let D:=gapD p a
  let w:=loc p x
  have h:=hp.mode hc ht hd.le
  have hf:=h.resolve_right (fun e=>hq.not_ge e.2.2.1.le)
  obtain ⟨hD,hr,hb,hi⟩:=action h rfl hs hc ht hd
  rw [hp.Y] at hi
  have hk:0<κ p:=div_pos ((div_pos_iff_of_pos_right (add_pos zero_lt_one hp.pos)).mp hf.2.2.1) hp.pos
  have hu:D w=0:=sub_eq_zero.mpr hc.fix
  obtain ⟨b⟩:=Joint.raw (p:=p) hs hc.pos hc.zero hc.ray hu
  obtain ⟨m,hm,hh⟩:=b.on_launch hp.range
  obtain ⟨d,hd,e,he,hl,hz,hq'⟩:=charge hh hp hq hk hu hr hb hi hy hv
  obtain ⟨g,hg⟩:=compensated hD hr hb hq'
  have hv:compensator D w (pull p d e)=(pull p d e).2:=by
    unfold compensator;rw [show col D (pull p d e) w=0 from hz,zero_div,zero_smul,sub_zero]
  have hC:Cypress.Critical m p D (w,d,e):=by
    refine ⟨hh,hp,hq,hk,?_,hu,hr,hz⟩
    change (m.run w 0).2<p.A
    rw [show m.run w 0=m.sec w from hh.start.self_of_nhds,hm]
    simpa [sect,w,loc,FourCycles.launch] using less_A hp hq hc.zero hc.pos ht
  refine ⟨d,e,g,?_,hg.congr_deriv hv,?_⟩
  · exact hl
  have hm:=hC.thrust hd he (s:=1) (r:=1) (by norm_num)
  rw [one_smul] at hm
  exact hm
end Chambers.Skies.Median.Haven.Sycamore