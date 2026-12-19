import JettyKey261
import AscendValeRangeCore261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open FourCycles Saddle Restoration Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
variable {p:Params} {m:Plane} {x y L I J:ℝ}
open Sct.Jump (Site F decode)
open Sct.Jump.Fade (axis paint ink tower)
open ChamberWeakWall (Wall)
variable {v:Site} {z:Space}
namespace Dock
open Vale (Pin)
open Vale.Germ (tuned)
open Sct.Jump.Fade (cap canvas)
variable (h:Dock p) {a:Site→Plane} (ha:Pin p (Ascend.vertex p) a)
  (H:Signed (field (model p)) (Ascend.vertex p))
open Sct.Jump.Fade.Patch (Key floor rod bias gain Quarter Border)
abbrev Observation:=ℝ×Site×Plane
def initial (p:Params):Observation:=(0,code p,Ascend.vertex p)
def Shoots (w:Observation):Prop:=(decode w.2.1).field.eval w.2.2=0 ∧ Vale.depth w.2.1<0 ∧
  0<w.1 ∧ 0<δ (decode w.2.1) w.2.2 w.1
def Visit (f:Coeff):Set Observation:={w | Shoots w ∧ JoinedIn U f (F w.2.1)}
def Label (f:Coeff) (p:Params):Prop:=(field f).cycles.encard=2 ∧ initial p∈closure (Visit f)
theorem depth_neg (w:Pair p m) (hp:LeastSide p):Vale.depth (code p)<0:=by
  have he:0<p.α:=(w.least hp).shift
  have hs:Area p:=Basin.negative (w.least hp)
  change Ascend.height p (Ascend.base p)<0
  rw [←height_eq hs.range]
  rw [Params.α,lt_div_iff₀ (add_pos zero_lt_one hs.pos),zero_mul] at he
  exact neg_pos.mp he
theorem between (w:Pair p m):∃ r∈Ioo 0 w.c,0<δ p m r:=by
  have h:=eventually_nhdsWithin_sign_eq_of_deriv_neg w.slopes.2 (sub_eq_zero.mpr w.mid.fix)
  obtain ⟨r,hr,hp⟩:=((show ∀ᶠ s in 𝓝[<] w.c,s∈Ioo 0 w.c from Ioo_mem_nhdsLT w.mid.ray.pos).and
    (h.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨r,hr,sign_eq_one_iff.mp (hp.trans (sign_pos (sub_pos.mpr hr.2)))⟩
open Ascend.Basin.Peak (tail tail_le)
theorem reached (w:Arrival p) (hq:w.chart.q<0) (hf:(field (model p)).cycles.encard=2):Label (model p) w.chart:=by
  choose r hr hs using fun n=>between (w.nests n)
  have hy:=squeeze_zero (fun n=>(hr n).1.le) (fun n=>(hr n).2.le) (w.to_zero hq)
  have hv:Tendsto (fun n=>(r n,code (w.v n),w.a n)) tail (𝓝 (initial w.chart)):=by
    unfold initial;rw [←(w.mark hq).2];exact hy.prodMk_nhds (w.here.prodMk_nhds (w.marks.mono_left tail_le))
  refine ⟨hf,mem_closure_iff_frequently.mpr (hv.frequently ?_)⟩
  apply Eventually.frequently
  filter_upwards [w.here.eventually (Trident.vicinity w.range hq)] with n hh
  exact ⟨⟨(w.nests n).low.zero,depth_neg (w.nests n) hh.1,(hr n).1,hs n⟩,w.joined n⟩
include h ha
theorem curls (hc:Vale.Core p (Ascend.vertex p) J):∀ᶠ w in 𝓝 (initial p),Shoots w →
    a w.2.1=w.2.2 ∧ LeastSide (decode w.2.1) ∧ ∃ L,Curl (decode w.2.1) w.2.2 L w.1 J:=by
  have hv:Tendsto (fun w:Observation=>w.2.1) (𝓝 (initial p)) (𝓝 (code p)):=continuousAt_snd.fst
  have hu:Tendsto (fun w:Observation=>w.2) (𝓝 (initial p)) (𝓝 (code p,Ascend.vertex p)):=continuousAt_snd
  have hm:0<(initial p).2.2.2:=h.apos
  have hr:(initial p).1<J:=hc.1
  filter_upwards [hu.eventually ha.only,hv.eventually (Vale.Germ.true_sink h.mark ha),
    hv.eventually (hc.stays h.mark ha),hv.eventually (Trident.vicinity h.mark.toArea h.dn),
    continuousAt_snd.snd.snd.eventually_const_lt hm,continuousAt_fst.eventually_lt_const hr]
    with w he ht hc hv hy hr hw
  have he:=he hw.1
  specialize ht hw.2.1
  rw [he] at ht hc
  have hu:Ledge (decode w.2.1) w.2.2 w.1 J:=
    ⟨hr,fun _ hz=>hc.2.1 _ ⟨hw.2.2.1.trans_le hz.1,hz.2⟩,hw.2.2.2,hc.2.2⟩
  exact ⟨he,hv.1,hu.curl hw.1 hy ht.2⟩
end Dock
end Chambers.Jetty