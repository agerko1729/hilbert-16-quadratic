import SkiesSycamoreLanding261
import SkiesSycamoreMiddle261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Sycamore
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
open Larch (Bank Proper Sap Grove)

variable {m:Plane} {I J L R:ℝ}
open FourCycles FourCycles.One.Stable
open FourCycles.Confinement (disk_return horiz)
open Vale (Core Under)

variable {b:ℝ}

open Basin.Peak (tail tail_le)
abbrev Arc:=Point×ℝ
def yes (v:Deck) (f:Coeff) (b:ℝ) (p:Params) (a:Base→Plane):Set Arc:={z|
  let r:=fit p z.1.2
  let m:=a z.1.2
  Pass v f b r m z.2∧Cross r m z.1.1 ∧ deriv (δ r.field m) z.1.1<0}
namespace Sequence
variable (h:Sequence v f b p m y)
include h
theorem nurse (he:p.field.trace m=0):Ash.Nurse f p:=by
  have hv:=h.models.prodMk_nhds h.point
  have hu:Ash.holds 2 f (model p,m):=mem_closure_of_tendsto hv
    (Eventually.of_forall fun n=>⟨(h.valid n).placed,(h.valid n).same⟩)
  rwa [(h.area.at_vertex h.zero h.pos he).1] at hu
def radius (n:ℕ):=(h.valid n).toTwin.down.choose
theorem hit (n:ℕ):Cross (h.atN n) (h.marks n) (h.radius n)∧deriv (δ (h.atN n).field (h.marks n)) (h.radius n)<0:=
  (h.valid n).toTwin.down.choose_spec
def light:Light:=⟨p,m,h.area,h.zero,h.pos,h.plot.det,h.atN,h.marks,h.fields,h.point,h.radius,fun n=>(h.hit n).1,fun n=>(h.hit n).2.le⟩
def Pick (x:ℝ):=∃(φ:ℕ→ℕ),StrictMono φ ∧ Tendsto (h.radius∘φ) tail (𝓝 x)
theorem pick:∃x,(x=0∧p.field.trace m=0∨Cross p m x)∧h.Pick x:=by
  obtain ⟨φ,hφ,x,he,hx⟩:=h.light.source_pick h.q
  exact ⟨x,he,φ,hφ,hx⟩
theorem reaches {a:Base→Plane} (ha:a (base p)=m) (hc:ContinuousAt a (base p))
    (he:∀ᶠu in 𝓝 (base p),(fit p u).field.eval (a u)=0)
    (hg:h.Pick x):((x,base p),y)∈closure (yes v f b p a):=by
  obtain ⟨φ,hφ,hr⟩:=hg
  have hu:∀ᶠ n in atTop,h.marks n=a (h.data n).1:=by
    filter_upwards [h.lands.fst_nhds.eventually he,h.lands.fst_nhds.eventually
      (hc.snd.eventually_const_lt (ha.symm ▸ h.pos))] with n hn hh
    exact ((h.valid n).toTwin.toPlot.bay.unique _ hh hn).symm
  have hv:=(h.lands.comp hφ.tendsto_atTop).mono_left tail_le
  apply mem_closure_of_tendsto ((hr.prodMk_nhds hv.fst_nhds).prodMk_nhds hv.snd_nhds)
  filter_upwards [(hφ.tendsto_atTop.eventually hu).filter_mono tail_le] with n hn
  change Pass _ _ _ _ (a (h.data (φ n)).1) _∧Cross _ (a (h.data (φ n)).1) _∧deriv (δ _ (a (h.data (φ n)).1)) _<0
  rw [←hn];exact ⟨h.valid _,h.hit _⟩
theorem path (he:p.field.trace m=0):Nonempty (Larch.Path v p):=by
  obtain ⟨hm,ha⟩:=h.area.at_vertex h.zero h.pos he
  subst m
  obtain ⟨x,hg,φ,hφ,hr⟩:=h.pick
  refine ⟨⟨ha,x,hg.imp_left And.left,fun u hu=>?_⟩⟩
  have hj:=hu.stays ((evalu ..).symm.trans ha.zero) ((Ascend.trace ..).symm.trans ha.weak)
    (by rw [←field_det,model_field];exact ha.positive)
  apply ge_of_tendsto hr
  filter_upwards [(((h.models.prodMk_nhds h.point).comp hφ.tendsto_atTop).mono_left tail_le).eventually hj] with n hn
  have hk:=hn ((evalu ..).symm.trans (h.valid _).zero)
  unfold Larch.Top at hk
  simp only [comp_apply,model_field] at hk
  obtain ⟨hc,hd⟩:=h.hit (φ n)
  exact (h.valid (φ n)).toTwin.before hc hd (fun t ht=>hk.2.1 _ ⟨hc.ray.pos.trans_le ht.1,ht.2⟩) hk.2.2
end Sequence
end Chambers.Skies.Median.Haven.Sycamore