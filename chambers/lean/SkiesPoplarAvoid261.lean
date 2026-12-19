import SkiesPoplarPressure261
import SkiesRowanWeak261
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

open Dune.Course (Lift)
open Bautin.Sky (Flight off)
open Bautin.Sky.Pull (edited)
theorem avoid (hm:ContinuousAt n t) (hp:Plot (push p a r t) (n t)) (ha:0<a) (hr:r<s^2)
    (hd:Covers (push p a r t) a s)
    (hv:∀ᶠx in 𝓝[<] t,Twin (push p a r x) (n x)):¬Nonempty (Flight (push p a r t)):=by
  rintro ⟨w⟩
  let l:=cushion w ha
  let J:=fun x=>Flight.run (push p a r x) (l.left ((t-x)*s) (n x).2) (n x).2
  have hP:=hp.pos
  have hQ:0<p.q:=hp.q
  have hc:Continuous (fun x:ℝ=>(t-x)*s):=by fun_prop
  have hk:ContinuousAt J t:=by
    have hb:ContinuousAt (fun x=>l.left ((t-x)*s) (n x).2) t:=
      ((w.tangent_rate hP).continuousAt.comp (f:=fun x=>(n x).2) hm.snd).add
      (hc.continuousAt.mul ((l.slope _ hP).continuousAt.comp (f:=fun x=>(n x).2) hm.snd))
    change ContinuousAt (fun x=>Flight.run p (l.left ((t-x)*s) (n x).2) (n x).2) t
    unfold Flight.run;fun_prop
  have h₀:0<J t:=by simpa [J,Lift.left,edited] using w.run_pos hp.pos
  have ht:Tendsto (fun x:ℝ=>t-x) (𝓝[<] t) (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using ((show Continuous (fun x:ℝ=>t-x) by fun_prop).tendsto t).mono_left (nhdsWithin_le_nhds (s:=Iio t))
    filter_upwards [self_mem_nhdsWithin] with x hx using sub_pos.mpr (show x<t from hx)
  obtain ⟨x,hh,hx,hk⟩:=(hv.and ((ht.eventually (bright w hd ha hr)).and
    ((hk.eventually_mem (Ioi_mem_nhds h₀)).filter_mono nhdsWithin_le_nhds))).exists
  change ∀y,0<y→0<l.load (push (push p a r t) a r (-(t-x))) ((t-x)*s) y at hx
  rw [again,show t+ -(t-x)=x by ring] at hx
  obtain ⟨w,hw⟩:=l.lee hh.toPlot.sun rfl hx
  let b:=hh.toPlot.bay
  apply Dune.no_lee b hh.toPlot.finite hh.descends w
  apply pos_of_mul_pos_left _ hh.pos.le
  change 0<(w.path (n x).2-(n x).1)*(n x).2
  rw [←w.span_eq _ hh.pos,w.span_run,←evalu,b.zero,Prod.snd_zero,sub_zero,hw]
  exact hk
end Chambers.Skies.Median.Haven.Poplar