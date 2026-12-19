import SkiesHazelForce261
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
variable {a:Patch→Plane} {q k:Data}
local notation "Solo" => Holly.Alone
open Willow (Ready alone_ready zone Fix fix)
variable {D:View→ℝ}
open Vale (depth Pin)
open FourCycles.Confinement (Signed)
namespace Weak
variable {H:Signed (field (model p)) (vertex p)}

def rate (D:View→ℝ) (w:View):=2*D w+w.1*col D radialV w
theorem rate_reg (h:ContDiffAt ℝ 2 D (site p 0)):ContDiffAt ℝ 1 (rate D) (site p 0):=by
  have hd:ContDiffAt ℝ 1 (col D radialV) (site p 0):=
    (h.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  exact (contDiffAt_const.mul (h.of_le (by norm_num))).add (contDiffAt_fst.mul hd)
variable (h:Mark p) (ha:Pin p (vertex p) a) (H:Signed (field (model p)) (vertex p))
include h ha
theorem tuned (hg:grade p=0) (ht:0<t):Tuned p 0 (funD a H) (sweep p t):=by
  let k:=sweep p t
  let S:=response a H
  have hs:=response_reg h ha H
  have hr:=rate_reg hs
  refine ⟨rate S,id,hr,?_,?_⟩
  · have hu:=along (hr.differentiableAt (by norm_num)) (velocity h hg t) (axis_start h _)
    have hl:HasDerivAt (fun u=>rate S (0,axis p k u)) (2*col S (0,k) (site p 0)) 0:=by
      have he:=along (hs.differentiableAt (by norm_num)) (velocity h hg t) (axis_start h _)
      simpa only [rate,zero_mul,add_zero] using he.const_mul 2
    exact (hu.unique hl).trans_gt (mul_pos two_pos (force h ha H hg ht))
  filter_upwards [(reg h ha H).eventually (by norm_num),hs.eventually (by norm_num)] with w hd hs hW
  obtain ⟨r,q⟩:=w
  have hu:=sliceD (hd.differentiableAt (by norm_num))
  have he:=sliceD (hs.differentiableAt (by norm_num))
  have hi:HasDerivAt (fun x=>funD a H (x,q)) (r*rate S (r,q)) r:=by
    apply (((((hasDerivAt_id' r).pow 2).fun_mul he).const_add (depth (pack p q)))).congr_deriv
    simp only [rate,S,Pi.pow_apply];ring
  exact ⟨hW,hu.unique hi⟩
end Weak
theorem impossible (hv:Top v f b p (vertex p) y) (hm:Mark p) (he:grade p=0):False:=by
  obtain ⟨t,ht,hk⟩:=ready hm hv
  obtain ⟨a,ha⟩:=Vale.pin hm
  obtain ⟨H⟩:=(Vale.point_trace hm).sectionFlow
  have hA:Weak.tag p a (loadP p)=vertex p:=ha.point
  rw [←hA] at hv
  exact excluded (Weak.chart hm ha H he) hv (Weak.tag_reg ha) (Weak.tag_zero ha) (Weak.lift hm ha H) hk
    (Weak.stays hm ha H he t) (fun _=>Weak.tuned hm ha H he ht)
end Chambers.Skies.Median.Haven.Hazel

namespace Chambers.Skies.Median
theorem singles:Last.tally 1 3 1≤4:=Haven.Hazel.reduce (fun _ _ _ _ _=>Haven.Hazel.impossible)
end Chambers.Skies.Median