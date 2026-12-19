import SkiesHazelTrack261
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
open FourCycles
open FourCycles.Confinement (disk_return horiz)
open Vale (Core Under)

variable {b:ℝ}

open Sycamore (Twin Plot Banked Pass)
variable {g:ℝ→Params} {t s:ℝ} {n:ℝ→Plane}

variable {r u:ℝ}

variable {d:ℝ}

open Holly (Span Vessel Band Touch)
open Ash.March (matchAt)
open Bautin.Sky (Flight off dip res)
open Dune.Course (Lift)
open FourCycles.Variation (κ)
open Bautin.Sky.Press (stroke V levy)
variable {c:Params} {z:Data} {a:ℝ}

open Dune.Course (pace)
open Bautin.Sky.Pull (edited)
open Holly (Beacon transfer Move circle circle_ct)
local notation "Solo" => Holly.Alone
theorem avoid {g:ℝ→Params} {n:ℝ→Plane} {t:ℝ} {k:Data} (h:Track g k t)
    (hm:ContinuousAt n t) (hp:Vessel (g t) (n t)) (hd:pushes (g t) k)
    (hv:∀ᶠx in 𝓝[<] t,Solo (g x) (n x)):¬Nonempty (Flight (g t)):=by
  rintro ⟨u⟩
  obtain ⟨l,r,hr,he⟩:=hd u
  let J:=fun x=>Flight.run (g x) (l.left (pace g (bare k) t x) (n x).2) (n x).2
  have hA:=h.A.continuousAt
  have hP:=hp.pos
  have hQ:=hp.span.q
  have hk:ContinuousAt J t:=by
    have hb:ContinuousAt (fun x=>l.left (pace g (bare k) t x) (n x).2) t:=
      ((u.tangent_rate hP).continuousAt.comp (f:=fun x=>(n x).2) hm.snd).add
      (h.paceD.continuousAt.mul ((l.slope _ hP).continuousAt.comp (f:=fun x=>(n x).2) hm.snd))
    have hq:ContinuousAt (fun x=>(g x).q) t:=h.frozen.code.fst.fst
    unfold J Flight.run off Bautin.Sky.dip Bautin.Sky.g
    fun_prop (disch:=positivity)
  have h₀:0<J t:=by simpa [J,Lift.left,edited] using u.run_pos hp.pos
  obtain ⟨x,hh,hx,hk⟩:=(hv.and ((h.trend l hr he).and
    ((hk.eventually_mem (Ioi_mem_nhds h₀)).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨w,hw⟩:=l.mantle hh.span.sun (h.q x) (fun y hy=>hx y hy)
  let b:=hh.toVessel.bay
  apply Dune.no_mantle b hh.span.finite hh.climbs w
  apply pos_of_mul_pos_left _ hh.pos.le
  change 0<(w.path (n x).2-(n x).1)*(n x).2
  rw [←w.span_eq _ hh.pos,w.span_run,←evalu,b.zero,Prod.snd_zero,sub_zero,hw]
  exact hk

theorem walk (h:Solo (g s) (n s)) (he:∀u∈Icc s t,Move (dock v (g u)) g n u)
    (hs:∀u∈Icc s t,(g u).field.trace (n u)<0)
    (hf:∀u∈Ioc s t,Beacon (dock v (g u)) (g u) (n u)→¬neutral (model (g u))) (ht:s≤t):
    Solo (g t) (n t)∧JoinedIn U (model (g s)) (model (g t)):=by
  let Q:=fun u=>Solo (g u) (n u)∧JoinedIn U (model (g s)) (model (g u))
  refine Duets.forever (Q:=Q) ⟨h,JoinedIn.refl h.live⟩ ?_ ?_ t ⟨ht,le_rfl⟩
  · intro u hu hh
    have hp:∀ᶠr in 𝓝 u,circle (model (g r),n r)<0:=
      (circle_ct.continuousAt.comp (he u hu).cont).eventually_mem (Iio_mem_nhds hh.1.shade)
    filter_upwards [(he u hu).cont.fst.eventually (joined_close hh.1.live),hp] with r hr hR hv
    exact ⟨transfer hh.1 ((he r hv).band.spot hR.le) (hs r hv) hr,hh.2.trans hr⟩
  intro u hu hh
  have hb:=he u (Ioc_subset_Icc_self hu)
  have hc:∀ᶠv in 𝓝[<] u,Q v:=(show ∀ᶠv in 𝓝[<] u,v∈Ioo s u from Ioo_mem_nhdsLT hu.1).mono (fun v hv=>hh v ⟨hv.1.le,hv.2⟩)
  have hh:=hc.mono fun _ hv=>hv.1
  have k:=hb.spot hh
  have hs:=hs u (Ioc_subset_Icc_self hu)
  have hf:=k.regular (hf u hu k) hs.ne (hb.calm hh)
  have ha:∀ᶠv in 𝓝 u,JoinedIn U (model (g u)) (model (g v)):=hb.cont.fst.eventually (joined_close hf)
  obtain ⟨v,hh,hj⟩:=(hc.and (ha.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨transfer hh.1 k hs hj.symm,hh.2.trans hj.symm⟩

end Chambers.Skies.Median.Haven.Hazel