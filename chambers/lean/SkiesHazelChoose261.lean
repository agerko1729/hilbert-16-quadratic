import SkiesHazelAdvance261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Hazel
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

variable {r u:ℝ}

variable {d:ℝ}

open Holly (Span Vessel Band Touch)
open Ash.March (matchAt)
open Basin.Peak (tail tail_le)
open Motion (col col_reg)
open Willow (Center)
variable {a:Data→Plane} {q k:Data}
local notation "Solo" => Holly.Alone
open Willow (Ready alone_ready zone Fix fix)
variable {D:View→ℝ}

variable {G:Set View}
def Close (v:Deck) (f:Coeff) (b:ℝ) (p:Params) (a:Data→Plane) (x y:ℝ) (G:Set View):=
  (site p x,y)∈closure (area v f b p a G)
theorem Ride.over (h:Ride p x k) (hg:Good p y k) (hv:Top v f b p (a (loadP p)) y)
    (hs:AnalyticAt ℝ a (loadP p)) (he:∀ᶠq in 𝓝 (loadP p),(fitP p q).field.eval (a q)=0)
    (hn:h.Safe a G) (hc:Close v f b p a x y G):False:=by
  obtain ⟨t,ht,hj⟩:=h.advance hg hv hs he hn
  have ha:Continuous (fun z:Pose=>value z.1.2+t*(rise p k/2)):=by unfold value;fun_prop
  have hz:score p<value (site p x,y).1.2+t*(rise p k/2):=lt_add_of_pos_right _ (mul_pos ht (half_pos hg.up))
  obtain ⟨z,hz,hj,ha⟩:=((mem_closure_iff_frequently.mp hc).and_eventually (hj.and (ha.continuousAt.eventually_const_lt hz))).exists
  obtain ⟨hu,hh⟩:=hj hz
  exact (ha.trans hu).not_ge (hv.cap _ _ _ hh)
def Front (p:Params) (a:Data→Plane):Set View:={z|Cross (fitP p z.2) (a z.2) z.1}
def Empty (p:Params) (a:Data→Plane) (T:Set ℝ):Set View:={z|∀t∈T,¬Cross (fitP p z.2) (a z.2) t}
theorem visits (hv:Top v f b p (a (loadP p)) y) (hs:ContinuousAt a (loadP p))
    (he:∀ᶠq in 𝓝 (loadP p),(fitP p q).field.eval (a q)=0):
    ∃ᶠw:Site in 𝓝 (loadP p,y),Ticket v f b (fitP p w.1) (a w.1) w.2:=by
  have hk:∀ᶠw:Site×Plane in 𝓝 ((loadP p,y),a (loadP p)),w∈valid v f b p→Ticket v f b (fitP p w.1.1) (a w.1.1) w.1.2:=by
    filter_upwards [continuousAt_fst.fst.eventually he,continuousAt_fst.fst.eventually (hs.snd.eventually_const_lt hv.pos)] with w he hy hg
    rw [hg.1.one.toVessel.bay.unique _ hy he]
    exact hg
  intro hn
  obtain ⟨w,hw,hk,hn⟩:=((mem_closure_iff_frequently.mp hv.edge).and_eventually (hk.and (continuousAt_fst.eventually hn))).exists
  exact hn (hk hw)
theorem choose (hv:Top v f b p (a (loadP p)) y) (hs:ContinuousAt a (loadP p))
    (he:∀ᶠq in 𝓝 (loadP p),(fitP p q).field.eval (a q)=0) (x:ℝ):
    Close v f b p a x y (Front p a)∨∃T∈𝓝 x,Close v f b p a x y (Empty p a T):=by
  by_cases hh:Close v f b p a x y (Front p a)
  · exact .inl hh
  right
  let F:=fun w:ℝ×Site=>((w.1,w.2.1),w.2.2)
  have hc:Continuous F:=by unfold F;fun_prop
  have hp:∀ᶠw in 𝓝 (x,loadP p,y),F w∉area v f b p a (Front p a):=
    (hc.tendsto (x,loadP p,y)).eventually (show ∀ᶠw in 𝓝 (site p x,y),w∉area v f b p a (Front p a) from
      not_frequently.mp (mt mem_closure_iff_frequently.mpr hh))
  obtain ⟨T,hT,S,hS,hk⟩:=mem_nhds_prod_iff.mp hp
  refine ⟨T,hT,mem_closure_iff_frequently.mpr ?_⟩
  intro hn
  have ht:ContinuousAt (fun z:Site=>F (x,z)) (loadP p,y):=hc.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨z,hz,hn,hs⟩:=((visits hv hs he).and_eventually ((ht.eventually hn).and hS)).exists
  exact hn ⟨fun t ht hh=>hk (show (t,z)∈T×ˢ S from ⟨ht,hs⟩) ⟨hh,hz⟩,hz⟩
end Chambers.Skies.Median.Haven.Hazel