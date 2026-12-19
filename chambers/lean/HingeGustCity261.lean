import HingeGustStrict261
import HingeGustSheet261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {x y r:ℝ}
variable {d t s k h:ℝ}
variable {R ε:ℝ} {P:ℝ→Coeff} {a b:Coeff}
open Skies.Median.Haven (Bare)
namespace Ore
variable {A B D W N:ℝ}
variable {e i j:ℝ} {u v:ℝ×ℝ}
open FourCycles.Focus.General (mode D4 D6 F4 F6 order)
open FourCycles.Confinement (HasRay LyapOrder)
open Rock.Reef.Lens (Little)
open Ascend.Basin.Peak (tail tail_le)
open Gust (Vec coeff raw power)
variable {p q:Vec} {G:Set Plane}

def City:Set Vec:={p|Land (raw p)}
def gray (f:Coeff):=Weak f ∧ ¬Reached f
def Bad:Set Vec:={p|gray (raw p)}
def Bright:Prop:=∀p∈Bad,¬Pair (raw p) 0
def shift (p:Vec) (t:ℝ):Vec:=(p.1-2*Gust.d p*t,p.2.1+3*Gust.T₀ p*t,Gust.d p,p.2.2.2+Gust.d p*t)
theorem shifted (p:Vec) (t:ℝ):raw (shift p t)=coeff p t:=rfl
theorem raw_cont:Continuous raw:=F_comp continuous_fst continuous_snd.fst continuous_snd.snd.fst continuous_snd.snd.snd
theorem coeff_cont:Continuous (fun z:Vec×ℝ=>coeff z.1 z.2):=by
  simp only [←shifted];apply raw_cont.comp;unfold shift Gust.T₀ T Gust.d;fun_prop
theorem to_raw (p:Vec):Tendsto (fun z:Vec×ℝ=>coeff z.1 z.2) (𝓝 (p,0)) (𝓝 (raw p)):=by
  simpa only [Gust.start] using coeff_cont.tendsto (p,0)
theorem bad_pos (h:p∈Bad):0<power p:=lt_of_not_ge (fun he=>h.2 (dim h.1 he))
theorem jet (p:Vec):Hopf.first (raw p) 0=power p:=focal ..
theorem shade (h:Active f):∀ᶠg in 𝓝 f,Active g→(Reached g ↔ Reached f):=by
  obtain ⟨a,ha⟩:=h.light
  filter_upwards [h.same a] with g hg hh
  have hb:=(hg hh).mpr ha
  exact ⟨fun hr=>⟨_,ha,hr.yields hb⟩,fun hr=>⟨_,hb,hr.yields ha⟩⟩
theorem open_bad:IsOpen Bad:=by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have h:=raw_cont.tendsto p
  filter_upwards [h.eventually hp.1.near,h.eventually (shade hp.1.active)] with q hq hu
  have ha:=hq (pinned ..) (flat ..)
  exact ⟨ha,fun hb=>hp.2 ((hu ha.active).mp hb)⟩
theorem at_bad (hh:p∈closure Bad) (ht:Weak (raw p)):p∈Bad:=by
  refine ⟨ht,?_⟩
  obtain ⟨q,hq,hj⟩:=((mem_closure_iff_frequently.mp hh).and_eventually
    ((raw_cont.tendsto p).eventually (shade ht.active))).exists
  exact fun hp=>hq.2 ((hj hq.1.active).mpr hp)
theorem outside (h:Land f) (ht:tr f 0=0) (hf:0<Hopf.first f 0) (hi:¬Inlet f)
    (hs:Sheet f r) (hx:0≤x) (hr:x<r):∃y∈Ioo x r,0<gap f 0 y:=by
  by_contra! hn
  obtain ⟨a,ha,hb⟩:=exists_between hr
  have he:gap f 0 =ᶠ[𝓝 a] fun _=>0:=by
    filter_upwards [Ioo_mem_nhds ha hb] with y hy
    exact le_antisymm (hn y hy) (le_of_not_gt (fun hv=>hi ⟨y,hx.trans_lt hy.1,hs.drop hy.2.le,hv⟩))
  have hu:AnalyticOnNhd ℝ (gap f 0) (Ioc 0 r):=fun y hy=>((hs y hy).regular h.axis.1.1).1.sub analyticAt_id
  have hw:=hu.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_Ioc ⟨hx.trans_lt ha,hb.le⟩ he
  obtain ⟨y,hy,hz⟩:=plus ht h hf (hx.trans_lt hr)
  exact hz.ne' (hw ⟨hy.1,hy.2.le⟩)

end Ore

end Chambers.Hinge
