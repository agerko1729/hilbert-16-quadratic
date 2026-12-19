import SkiesHazelTravel261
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

def value (u:Data):= -u.2.1*u.1
def rise (p:Params) (u:Data):= -p.C*u.1-u.2.1*p.A
def gain (p:Params) (y:ℝ) (u:Data):=Juniper.gain p y (bare u)+u.2.1*y^4
structure Good (p:Params) (y:ℝ) (z:Data):Prop where
  high:0<z.1
  move:0<z.2.1
  up:0<rise p z
  low:gain p y z<0
  wind:Hazel.wind p z
theorem Good.near (h:Good p y z):∀ᶠj in 𝓝 z,Good p y j:=by
  have hc:Continuous (gain p y):=by unfold gain Juniper.gain Basin.speed bare;fun_prop
  have hr:Continuous (rise p):=by unfold rise;fun_prop
  filter_upwards [continuousAt_fst.eventually_const_lt h.high,continuousAt_snd.fst.eventually_const_lt h.move,
    hr.continuousAt.eventually_const_lt h.up,hc.continuousAt.eventually_lt_const h.low,
    (continuousAt_const.prodMk continuousAt_id).eventually (eventually_eventually_nhds.mpr h.wind)] with z hh hm ht hl hv
  exact ⟨hh,hm,ht,hl,hv⟩
theorem ready (h:Mark p) (hv:Top v f b p (vertex p) y):∃t>0,Good p y (sweep p t):=by
  have hp:=neg_pos.mpr (Juniper.stem hv.span)
  have hr:0<rise p (sweep p 0):=by simpa [rise,sweep] using mul_pos (neg_pos.mpr hv.span.C) hp
  have he:gain p y (sweep p 0)<0:=by
    have hh:=Juniper.gain_pull (e:=0) (d:=part p y) h.toArea hv.paid.1 (hv.paid.2.1.trans_lt hv.paid.2.2)
      (zeroK h).ge (by simp)
    rw [Yew.pull_eq,zeroK h] at hh
    simp only [gain,bare,sweep,mul_zero,sub_zero,zero_mul,add_zero] at hh ⊢;exact hh
  have hc:Continuous (fun t=>gain p y (sweep p t)):=by unfold gain Juniper.gain Basin.speed bare sweep;fun_prop
  have hg:Continuous (fun t=>rise p (sweep p t)):=by unfold rise sweep;fun_prop
  have ht:∀ᶠt in 𝓝[>] (0:ℝ),0<t:=self_mem_nhdsWithin
  obtain ⟨t,ht,hr,he⟩:=(ht.and (((hg.continuousAt.eventually_const_lt hr).and
    (hc.continuousAt.eventually_lt_const he)).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨t,ht,hp,ht,hr,he,windy h hv.span ht⟩
end Chambers.Skies.Median.Haven.Hazel