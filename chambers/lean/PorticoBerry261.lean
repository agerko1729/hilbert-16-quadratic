import PorticoLinden261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Local
open Hinge.Pier (Yard)
open FourCycles.Confinement (HasRay ZeroTrace Signed)
open RootsChart
open FourCycles.Confinement.Hopf (Half)
open FourCycles.Focus.General (D4 D6 D8 mode)
variable {H:Signed (field f) 0} {B:Half H} {r s:ℝ} {u:Data}
variable {v:Leaf}
def twig (v:Leaf):Hopf.Charts 1:=(mark v.1,fun _=>v.2)
def seed (B:Half H) (v:Leaf×ℝ):=rem (Hopf.front H 1) (Hopf.site 1) (Hopf.partner B 1) 1 (twig v.1,v.2)
def twin (B:Half H) (v:Leaf):=Hopf.partner B 1 0 (twig v)
lemma stwig:ContDiff ℝ ω twig:=by
  unfold twig mark;apply ContDiff.prodMk
  · fun_prop
  apply contDiff_pi.mpr;intro;fun_prop
lemma twig_zero:twig (g,0)=((g,0),0):=rfl
lemma seed_smooth (B:Half H) (h:ZeroTrace (field f) 0) (he:vel f 0=0):ContDiffAt ℝ 1 (seed B) ((f,0),0):=by
  have hi:=((Hopf.chain B h he 1).smooth_rem le_rfl 1)
  have ht:ContDiff ℝ 1 (fun v:Leaf×ℝ=>(twig v.1,v.2)):=((stwig.of_le le_top).comp contDiff_fst).prodMk contDiff_snd
  exact ContDiffAt.comp ((f,0),0) hi ht.contDiffAt
lemma seed_zero (B:Half H) (he:vel g 0=0):seed B ((g,0),0)=Hopf.jet H (mark g) 2:=by
  have hx:=congrFun (diagonal (f:=Hopf.front H 1) (k:=1) (fun i _=>Hopf.site_nil 1 i (g,0))
    (fun i _=>Hopf.partner_nil B 1 i (g,0))) 0
  change seed B ((g,0),0)=Hopf.jet H (Hopf.guide (g,0)) 2 at hx
  rw [Hopf.guide_self (w:=(g,0)) he] at hx;exact hx
def Bud (H:Signed (field f) 0) (v:Leaf):=vel v.1 0=0 ∧ 0<v.2 ∧ front H v=0
def Stem (B:Half H) (v:Leaf):=twin B v<0 ∧ ∀x,front H (v.1,x)=(x-v.2)*(x-twin B v)*seed B (v,x)
lemma stems (B:Half H) (h:ZeroTrace (field f) 0) (he:vel f 0=0):∀ᶠv in 𝓝 (f,0),Bud H v→Stem B v:=by
  have hc:Tendsto twig (𝓝 (f,0)) (𝓝 ((f,0),0)):=stwig.continuous.tendsto _
  filter_upwards [hc.eventually (Hopf.chart_near B h he 1),hc.eventually (Hopf.chart_solves B h he 1)] with v hp hh hv
  have ho:(twig v).2∈ordered 1:=⟨fun i j h=>(h.ne (Subsingleton.elim _ _)).elim,fun _=>hv.2.1⟩
  have hk:Hopf.guide (twig v).1=mark v.1:=Hopf.guide_self hv.1
  have hz:Hopf.chart B 1 (twig v)=0:=(hh ho).mpr (fun _=>by rw [hk];exact hv.2.2)
  refine ⟨(hp ho).negative 0 (by decide),fun x=>?_⟩
  have hi:=(hp ho).factor hz (k:=0) (by decide) x
  change Signed.gap H (Hopf.data (Hopf.guide (twig v).1),x)=(x-v.2)*(x-twin B v)*seed B (v,x) at hi
  rw [hk] at hi;exact hi
def Berry (B:Half H) (r:ℝ) (v:Leaf):=(∀x∈Ioo 0 r,HasRay (field v.1) 0 x ∧ gap v.1 x=x*front H (v.1,x)) ∧
    (front H (v.1,0)<0↔tr v.1 0<0) ∧ DifferentiableAt ℝ (fun t=>seed B (v,t)) v.2 ∧ (Bud H v→Stem B v)
lemma berries (B:Half H) (h:ZeroTrace (field f) 0) (he:vel f 0=0):∃r>0,∀ᶠv in 𝓝 ((f,0):Leaf),vel v.1 0=0→Berry B r v:=by
  obtain ⟨r,hr,hv⟩:=FourCycles.Confinement.prod_radius (physical H h)
  refine ⟨r,hr,?_⟩
  have hc:Continuous (fun v:Leaf=>(v,v.2)):=by fun_prop
  filter_upwards [continuousAt_fst.eventually hv,continuousAt_fst.eventually (flat_front H h),
    (hc.tendsto (f,0)).eventually ((seed_smooth B h he).eventually (by simp)),stems B h he] with v hv hh hi he hz
  exact ⟨fun _ hx=>hv _ (by rw [abs_of_pos hx.1];exact hx.2) hz hx.1,(hh hz).1,
    (hi.differentiableAt one_ne_zero).comp _ ((differentiableAt_const _).prodMk differentiableAt_id),he⟩
lemma Berry.le (h:Berry B r v) (hs:s≤r):Berry B s v:=⟨fun _ hx=>h.1 _ ⟨hx.1,hx.2.trans_le hs⟩,h.2⟩
lemma Berry.speed (h:Berry B r v) (hv:Bud H v) (hs:v.2<r):
    deriv (gap v.1) v.2=(v.2*(v.2-twin B v))*seed B (v,v.2):=by
  have hi:=h.2.2.2 hv
  have he:gap v.1=ᶠ[𝓝 v.2] fun x=>x*((x-v.2)*(x-twin B v)*seed B (v,x)):=by
    filter_upwards [Ioo_mem_nhds hv.2.1 hs] with x hx
    rw [(h.1 _ hx).2,hi.2]
  let d:=hasDerivAt_id' v.2
  have hz:=(d.fun_mul (((d.sub_const v.2).fun_mul (d.sub_const (twin B v))).fun_mul h.2.2.1.hasDerivAt)).congr_of_eventuallyEq he
  rw [hz.deriv];ring
end Local
end Chambers.Portico
