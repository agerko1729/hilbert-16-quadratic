import SkiesRowanNear261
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

section
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
def direction (g:E×ℝ→F) (w:E×ℝ):=fderiv ℝ g w (0,1)
theorem course {g:E×ℝ→F} {w:E×ℝ} (h:ContDiffAt ℝ 1 g w):ContinuousAt (direction g) w∧
    HasDerivAt (fun t=>g (w.1,t)) (direction g w) w.2:=by
  refine ⟨(h.continuousAt_fderiv (by decide)).clm_apply continuousAt_const,?_⟩
  exact (h.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt w.2 ((hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id' w.2))
end
abbrev Path (p:Params) (a:Base→Plane) (x d e:ℝ):=Decline (gapD p a) (loc p x) (pull p d e)
namespace Path
variable (u:Path p a x d e)
def map (r:Point×ℝ):=(u.path r).2
def field (z:Point) (t:ℝ):=fit p (u.map (z,t))
def mark (z:Point) (t:ℝ):=a (u.map (z,t))
def Tangent:=HasDerivAt (fun t=>u.map (loc p x,t)) (pull p d e).2 0
theorem trend (h:Plot p (a (base p))) (hs:AnalyticAt ℝ a (base p))
    (he:∀ᶠz in 𝓝 (base p),(fit p z).field.eval (a z)=0)
    (hc:Cross p (a (base p)) x) (ht:p.field.trace (a (base p))<0)
    (hg:u.Tangent) (hw:Weather p (gapD p a) (loc p x) (pull p d e).2):
    ∀ᶠr in 𝓝 (loc p x,(0:ℝ)),0≤r.2→gapD p a r.1=0→col (gapD p a) rad r.1<0→Moves (u.field r.1) (u.mark r.1) r.2:=by
  let w:=(loc p x,(0:ℝ))
  have hu:u.path w=loc p x:=u.begins.self_of_nhds
  have hp:Tendsto u.path (𝓝 w) (𝓝 (loc p x)):=by
    have hh:Tendsto u.path (𝓝 w) (𝓝 (u.path w)):=u.smooth.continuousAt.tendsto
    rwa [hu] at hh
  have hr:ContDiffAt ℝ 1 u.map w:=u.smooth.contDiffAt.snd
  have hk:=course hr
  have hk':direction u.map w=(pull p d e).2:=hk.2.unique hg
  have hb:Tendsto (direction u.map) (𝓝 w) (𝓝 (pull p d e).2):=hk' ▸ hk.1.tendsto
  have h₀:(pull p d e).2.1<0:=by rw [Yew.pull_eq];exact stem h.a
  filter_upwards [u.level,u.keeps,hp.eventually (near h hs he hc ht),hp.snd_nhds.eventually hs.eventually_analyticAt,
    hr.eventually (by simp),hb.fst_nhds.eventually_lt_const h₀,(hp.prodMk_nhds hb).eventually hw] with r hL hK hP hS hU hB hW ht hz hd
  obtain ⟨hh,hv⟩:=hP (hL.trans hz) (hK ht hd)
  have hD:HasDerivAt (fun t=>u.map (r.1,t)) (direction u.map r) r.2:=(course hU).2
  have hT:Dune.Course.Track (u.field r.1) (direction u.map r) 1 r.2:=by
    refine ⟨fun _=>rfl,fun _=>rfl,hB.ne,zero_lt_one,?_,?_,?_⟩ <;>rw [one_mul]
    · exact hD.fst
    · exact hD.snd.fst
    exact hD.snd.snd
  have hA:ContinuousAt (u.mark r.1) r.2:=hS.continuousAt.comp (f:=fun t=>u.map (r.1,t)) (x:=r.2) hD.continuousAt
  exact ⟨hh,(fit_cont p).continuousAt.comp (f:=fun t=>u.map (r.1,t)) (x:=r.2) hD.continuousAt,hv,avoid hT hA hh (hW hh.a (hL.trans hz))⟩
end Path
end Chambers.Skies.Median.Haven.Rowan