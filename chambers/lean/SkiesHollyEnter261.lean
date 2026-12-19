import SkiesHollyLeave261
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

open Chambers.Affine Trine Coast
variable {w:Data} {r:Pole w}

theorem sway (w:Data) (t:ℝ):ContinuousAt (fun s=>(hi (route w s)).δ) t:=by
  change ContinuousAt (fun s=>(route w s).m+w.k*w.C*(-w.v)+(w.k-1)*w.B*w.A) t
  exact ((smooth_m (smooth w t)).add continuousAt_const).add continuousAt_const
theorem shore_entry (h:Backing 1 1 w) (ha:Level w∨Aligned w) (hn:¬Through w):Taken w.f:=by
  obtain ⟨t,ht,hj,hf⟩:=leaves h hn
  obtain ⟨hm,hq,r,hr,hs,hv⟩:=interruption h ha ht hj
  have hh:Span (read (route w t).f):=by rw [read_eq hr hs];exact coast_shape hr hv
  have hk:ContinuousAt (fun s=>code (read (route w s).f)) t:=
    (read_ct hr hs).comp (f:=fun s=>(route w s).f) (beach h.1.h).continuousAt
  obtain ⟨u,hu,hq,hm,hv⟩:=((show ∀ᶠu in 𝓝[>] t,u∈Ioo t 1 from Ioo_mem_nhdsGT ht.2).and
    (((sway w t).eventually_const_lt hq).and (((smooth_m (smooth w t)).eventually_lt_const hm).and
      (hk.eventually hh.cont)) |>.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨hb,hj⟩:=riding h ⟨ht.1.trans hu.1,hu.2.le⟩ (fun s hs=>hf s ⟨hu.1.trans_le hs.1,hs.2⟩)
  obtain ⟨r,hr,he⟩:=Coast.high hb.1.h (hb.1.turns one_pos) hq
  change 0≤(read (route w u).f).α→Span (read (route w u).f) at hv
  rw [read_eq he hr] at hv
  exact (embark he hr hb hm (hv (he.front_pos hr (by simpa using hb.2.2)).le)).prepend hj
theorem enter (h:Backing 1 1 w) (hn:¬Aim w.f):Taken w.f:=by
  obtain ⟨z,hz,hp,hm,hj⟩:=Coast.normal h one_pos
  by_cases ht:Through z
  swap;exact (shore_entry hz (.inl hm) ht).prepend hj
  obtain ⟨x,hx,he,ha,_,hk,hl⟩:=Coast.aligned hz hp ht
  have hn:¬Through x:=fun e=>hn (Aim.prepend (Coast.reached hx he e hk) (hj.trans hl))
  exact (shore_entry hx (.inr ha) hn).prepend (hj.trans hl)
end Chambers.Skies.Median.Haven.Holly