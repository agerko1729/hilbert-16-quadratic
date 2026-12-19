import SkiesWillowFace261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Willow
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

open Sycamore (Tile match_fit)

open Basin.Peak (tail tail_le)
open Motion (col col_reg)
open Joint (loc)

open Holly (Touch Drift Below Span Vessel Band Ticket Top)
open Juniper (Good)
open Motion (Q)
variable {a:Base→Plane} {q k:Base} {D:Point→ℝ}

local notation "Solo" => Holly.Alone

theorem zone {Z:Type*} [TopologicalSpace Z] {z:Z} {P:ℝ→Z→Prop}
    (h:∀ᶠw in 𝓝 (x,z),P w.1 w.2):∃T∈𝓝 x,∀ᶠu in 𝓝 z,∀r∈T,P r u:=by
  obtain ⟨T,hT,S,hS,hv⟩:=mem_nhds_prod_iff.mp h
  exact ⟨T,hT,Filter.mem_of_superset hS (fun s hs r hr=>hv (show (r,s)∈T×ˢ S from ⟨hr,hs⟩))⟩
def straight (p:Params) (x:ℝ) (k:Base):Ride p x k where
  F w:=w.1.2+w.2 • k
  smooth:=by fun_prop
  starts:=by simp
  rate:=by simpa using ((hasDerivAt_id' (0:ℝ)).smul_const k).const_add (base p)
namespace Ride
variable (h:Ride p x k)
include h
theorem improve (hd:ContDiffAt ℝ 1 D (loc p x)) (hk:0<col D (0,k) (loc p x)):
    ∃T∈𝓝 x,∀ᶠw in 𝓝 (loc p x,0),∀r∈T,0<w.2→D (r,w.1.2)<D (r,h.F w):=by
  let A:=(x,loc p x)
  let g:=fun w:(ℝ×Point)×ℝ=>(w.1.1,h.F (w.1.2,w.2))
  have hc:ContDiffAt ℝ 1 g (A,0):=contDiffAt_fst.fst.prodMk
    ((h.smooth.of_le (by norm_num)).comp (A,0) (contDiffAt_fst.snd.prodMk contDiffAt_snd))
  have hz:g (A,0)=loc p x:=Prod.ext rfl h.start
  have hD:ContDiffAt ℝ 1 (D∘g) (A,0):=(hz.symm ▸ hd).comp _ hc
  have hj:HasDerivAt (fun t=>D (g (A,t))) (col D (0,k) (loc p x)) 0:=
    (hd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq _ ((hasDerivAt_const _ x).prodMk h.rate) hz.symm
  have hv:=Vale.signed_c₁ (b:=true) hD (hj.deriv.trans_gt hk)
  have hu:Continuous (fun w:ℝ×Run=>((w.1,w.2.1),w.2.2)):=by fun_prop
  apply zone
  filter_upwards [(hu.tendsto (x,loc p x,0)).eventually hv,continuousAt_snd.fst.eventually h.starts] with w hv hh ht
  have ha:D (w.1,h.F (w.2.1,0))<D (w.1,h.F w.2):=sub_pos.mp (hv ht)
  rwa [hh] at ha
theorem reduce (hd:ContDiffAt ℝ 1 D (loc p x)) (hk:col D (0,k) (loc p x)<0):
    ∃T∈𝓝 x,∀ᶠw in 𝓝 (loc p x,0),∀r∈T,0<w.2→D (r,h.F w)<D (r,w.1.2):=by
  have hv:0<col (-D) (0,k) (loc p x):=by simpa [col,fderiv_neg] using hk
  simpa using h.improve hd.neg hv
end Ride
end Chambers.Skies.Median.Haven.Willow