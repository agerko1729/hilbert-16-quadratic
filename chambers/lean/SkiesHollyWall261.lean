import SkiesHollyEnter261
import StrandRefSplitBound261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Holly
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

variable {d:ℝ}

open Sycamore (Tile match_fit)
open FourCycles.Confinement

def Charge (b:ℝ) (p:Params) (y:ℝ):=y∈Ioo 0 1∧well p y≤b∧b<0
structure Ticket (v:Deck) (f:Coeff) (b:ℝ) (p:Params) (m:Plane) (y:ℝ):Prop extends Candidate v f p m where
  paid:Charge b p y
theorem Candidate.obtain (h:Candidate v f p m):∃b y,Ticket v f b p m y:=by
  obtain ⟨z,hz,he⟩:=h.span.between
  have hy: -z∈Ioo (0:ℝ) 1:=⟨neg_pos.mpr hz.2,by linarith only [hz.1]⟩
  refine ⟨_, -z,h,hy,le_rfl,?_⟩
  convert he using 1
  unfold well Fence.Two.quartic FourCycles.Confinement.c₁ FourCycles.Confinement.c₂;ring
def valid (v:Deck) (f:Coeff) (b:ℝ) (p:Params):Set (Tile×Plane):={w|Ticket v f b (fit p w.1.1) w.2 w.1.2}
structure Wall (v:Deck) (f:Coeff) (b:ℝ) (p:Params) (m:Plane) (y:ℝ):Prop extends Band v p m where
  paid:Charge b p y
  meet:∃x,Touch p m x∧Below p m x
  edge:((base p,y),m)∈closure (valid v f b p)
theorem Ticket.block (h:Ticket v f b p m y) (hn:¬Aim f):
    ∃r z,Wall v f b r z y∧r.A=p.A:=by
  obtain ⟨d,hd,hg⟩:=h.one.choose_dir h.paid.1.1
  have hk:Hill v p m y d:=⟨h.toCandidate.toBand,h.one,h.paid.1,h.paid.2.1.trans_lt h.paid.2.2,hd,hg⟩
  obtain ⟨t,ht,hr,hx⟩:=hk.block h.same hn
  have hu (s) (hs:0≤s):Charge b (climb p d s) y:=⟨h.paid.1,(hk.bill hs).trans h.paid.2.1,h.paid.2.2⟩
  refine ⟨climb p d t,guide p d t,⟨hk.band (Ioo_subset_Icc_self ht),hu t ht.1.le,hx,?_⟩,rfl⟩
  have hc:Continuous (fun s=>((base (climb p d s),y),guide p d s)):=((climb_base p d).prodMk continuous_const).prodMk hk.ct
  apply mem_closure_of_tendsto (b:=𝓝[<] t) ((hc.tendsto t).mono_left nhdsWithin_le_nhds)
  filter_upwards [hr,Ioo_mem_nhdsLT ht.1] with s hs hj
  exact ⟨⟨hk.band ⟨hj.1.le,(hj.2.trans ht.2).le⟩,hs.1,hs.2⟩,hu s hj.1.le⟩
namespace Wall
variable (h:Wall v f b p m y)
include h
theorem area:Area p:=h.meet.choose_spec.1.region
theorem bound:p.A<ChamberSplitBound.cutoff p.q p.θ:=by
  obtain ⟨x,hc,hb⟩:=h.meet
  let hu:=hc.hit
  have ha:0<p.α:=h.span.alpha.lt_of_ne' (fun e=>(hc.strong hb).ne (h.toBand.toVessel.flat (by
    unfold Params.α at e;exact neg_eq_zero.mp ((div_eq_zero_iff.mp e).resolve_right (add_pos zero_lt_one h.span.pos).ne'))))
  have hy:=h.paid.1
  have hh:=h.paid.2.1.trans_lt h.paid.2.2
  rw [well_val _ hy.1] at hh
  obtain ⟨G,hG,hP⟩:=hu.ray.orbit hu.zero hu.fix
  have hv:launch m x∈G∩markRay m:=hG.symm ▸ mem_singleton _
  have hz:=periodic_inside hP.periodic (enclosed_good hu.surrounds hu.zero) (horiz p) hv.1
  have he:=hc.slope.le
  rw [FourCycles.Confinement.delta_eq hu.ray hu.zero,sub_nonpos] at he
  exact ChamberSplitBound.physical h.span.q h.span.high h.span.pos ha h.span.back h.span.theta le_rfl hy.1 hy.2
    (neg_of_mul_neg_right hh (sq_nonneg y)).le (FourCycles.Confinement.upper_orbit hP.periodic hz hu.zero hu.pos) hP he
end Wall
end Chambers.Skies.Median.Haven.Holly