import SkiesPoplarScene261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Poplar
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

open Sycamore (Twin Plot Banked Pass)
variable {g:ℝ→Params} {t s:ℝ} {n:ℝ→Plane}

variable {a r u:ℝ}
open Vale (Pin depth)
open FourCycles.Confinement (Signed)
variable {i:Patch→Plane} {H:Signed (field (model p)) (vertex p)}

open Basin.Peak (tail tail_le)
def Trip (f:Coeff):Set (Patch×Plane):={z|Twin (form z.1) z.2 ∧JoinedIn U f (Ash.out (model (form z.1)))}
theorem recover (h:Mark p) (hq:0<p.q) (v:Deck) (hp:(code p,vertex p)∈closure (Trip f)):
    Ash.Nurse f p∧Nonempty (Larch.Path v p):=by
  obtain ⟨z,hz,hz'⟩:=mem_closure_iff_seq_limit.mp hp
  let u:=fun n=>form (z n).1
  let q:=fun n=>(z n).2
  have ht(n):Twin (u n) (q n):=(hz n).1
  have hu:Tendsto (fun n=>model (u n)) atTop (𝓝 (model p)):=(model_cont (v:=code p) h.toArea.toIndex).tendsto.comp hz'.fst_nhds
  have hh:Tendsto (fun n=>(model (u n),q n)) atTop (𝓝 (model p,vertex p)):=hu.prodMk_nhds hz'.snd_nhds
  refine ⟨mem_closure_of_tendsto hh (Eventually.of_forall fun n=>⟨(ht n).placed,(hz n).2⟩),?_⟩
  choose r hr hd using fun n=>(ht n).down
  let l:Light:=⟨p,vertex p,h.toArea,h.zero,h.toArea.pos,h.positive,u,q,hz'.fst_nhds,hz'.snd_nhds,r,hr,fun n=>(hd n).le⟩
  obtain ⟨φ,hφ,x,hg,hx⟩:=l.source_pick hq
  refine ⟨⟨h,x,hg.imp_left And.left,fun t hu=>?_⟩⟩
  have hj:=hu.stays ((evalu ..).symm.trans h.zero) ((Ascend.trace ..).symm.trans h.weak)
    (by rw [←field_det,model_field];exact h.positive)
  apply ge_of_tendsto hx
  filter_upwards [((hh.comp hφ.tendsto_atTop).mono_left tail_le).eventually hj] with n hn
  have hk:=hn ((evalu ..).symm.trans (ht _).zero)
  unfold Larch.Top at hk
  simp only [comp_apply,model_field] at hk
  have hc:=hr (φ n)
  exact (ht (φ n)).before hc (hd (φ n)) (fun t hh=>hk.2.1 _ ⟨hc.ray.pos.trans_le hh.1,hh.2⟩) hk.2.2
theorem arrive (h:Mark p) (hv:Grove v p) (hp:(code p,vertex p)∈closure (Trip f))
    (hf:¬Nonempty (Bautin.Sky.Flight p)):Coast.Gust.Basis 1 f:=by
  obtain ⟨hN,⟨g⟩⟩:=recover h hv.tree.left v hp
  obtain ⟨hw,hC⟩:=g.all_down hv.rise
  obtain ⟨w,hP⟩:=hv.proper.install
  have hs:¬circuit (v.rf p):=hP.eq ▸ Larch.unharmed hP hv.tree hf
  exact Ash.wall ⟨hv,hw,hC,hs⟩ hN
end Chambers.Skies.Median.Haven.Poplar