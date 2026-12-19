import SkiesRowanDrop261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Rowan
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
open Motion (col col_reg duration)
open Joint (loc)
open Yew (pull)
open Sycamore (Sequence Minimum yes Arc Weather bill Paid)
open Bautin.Sky.Press (V stem)
variable {a:Base→Plane} {z:Point} {k:Base} {d e:ℝ}

namespace Path
variable (u:Path p a x d e)
theorem advances (h:Sequence v f b p (a (base p)) y) (hs:AnalyticAt ℝ a (base p))
    (he:∀ᶠz in 𝓝 (base p),(fit p z).field.eval (a z)=0)
    (hc:Cross p (a (base p)) x) (ht:p.field.trace (a (base p))<0)
    (hg:u.Tangent) (hw:Weather p (gapD p a) (loc p x) (pull p d e).2)
    (hd:part p y+e*y-d<0):
    ∃t>0,∀ᶠw in 𝓝 (loc p x,y),w∈yes v f b p a→
      Pass v f b (u.field w.1 t) (u.mark w.1 t) (probe p y (w,t)):=by
  let r:=loc p x
  have hD:AnalyticAt ℝ (gapD p a) r:=(regular_ray (fit_reg p).contDiffAt.analyticAt hs hc.ray hc.zero).1
  have hT:ContinuousAt tick ((r,y),0):=by unfold tick;fun_prop
  have ha:=hT.eventually (u.trend h.plot hs he hc ht hg hw)
  have hb:=u.drop (f:=f) h.area h.q h.paid h.high hg hd
  obtain ⟨t,h₁,h₂⟩:=Motion.duration (ha.and hb)
  refine ⟨t,h₁,?_⟩
  filter_upwards [h₂,continuousAt_fst.eventually hD.eventually_analyticAt,
    continuousAt_fst.eventually u.begins] with w hk hU hh hW
  have hm:u.field w.1 0=fit p w.1.2:=congrArg (fun z:Point=>fit p z.2) hh
  have hn:u.mark w.1 0=a w.1.2:=congrArg (fun z:Point=>a z.2) hh
  have h₀:Twin (u.field w.1 0) (u.mark w.1 0):=by rw [hm,hn];exact hW.1.toTwin
  have hz:gapD p a w.1=0:=sub_eq_zero.mpr hW.2.1.fix
  have h₃:col (gapD p a) rad w.1<0:=(Ascend.radial hU.differentiableAt).symm.trans_lt hW.2.2
  obtain ⟨hv,hj⟩:=walk h₀ (fun t ht=>(hk t ht).1 ht.1 hz h₃) h₁.le
  obtain ⟨hl,hP⟩:=(hk t ⟨h₁.le,le_rfl⟩).2 h₁ hW
  rw [hm] at hj
  exact ⟨hv,h.fixed,hl,hP,hW.1.same.trans (Ash.out_join hj)⟩
end Path
theorem weak (h:Sequence v f b p m y) (hmin:Minimum v f b p):p.field.trace m=0:=by
  by_contra hn
  have ht:=h.trace.lt_of_ne hn
  obtain ⟨x,hc,hh⟩:=h.pick
  have hc:=hc.resolve_left (fun e=>hn e.2)
  obtain ⟨a,ha,hs,he,_⟩:=Ascend.branch (p:=p) (v:=base p) h.area.bank.ne' h.pos h.zero h.plot.det
  subst m
  have hv:=h.reaches rfl hs.continuousAt he hh
  have hd:=last_slope hs hc hv
  obtain ⟨d,e,u,hd,hg,hw⟩:=release h.area h.q h.C hs hc ht hd h.paid.1 (Sycamore.value h.area h.paid)
  obtain ⟨t,ht,hf⟩:=Path.advances u h hs he hc ht hg hw hd
  have ha: (pull p d e).2.1<0:=by rw [Yew.pull_eq];exact stem h.area
  have hk:Continuous (fun w:Sycamore.Arc=>w.1.2.1+t*(pull p d e).2.1):=by fun_prop
  have hj:(loc p x,y).1.2.1+t*(pull p d e).2.1<p.A:=add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht ha)
  obtain ⟨w,hw,hf,hj⟩:=((mem_closure_iff_frequently.mp hv).and_eventually
    (hf.and (hk.continuousAt.eventually_lt_const hj))).exists
  have hi:=hmin _ _ _ (hf hw)
  exact hj.not_ge (hi.trans_eq (u.first (w.1,t)))
end Chambers.Skies.Median.Haven.Rowan