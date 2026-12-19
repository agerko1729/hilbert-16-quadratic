import SkiesWillowSecond261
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

theorem strong (h:Top v f b p m y) (hc:Touch p m x) (hl:Below p m x):False:=by
  obtain ⟨a,ha,hs,he,_⟩:=Ascend.branch (p:=p) (v:=base p) h.area.bank.ne' h.pos h.zero h.toBand.toVessel.det
  subst m
  let D:=gapD p a
  let z:=loc p x
  have ht:=hc.strong hl
  have hc':=strong_chart hc hl hs
  obtain ⟨hD,hr,hb,_⟩:=Basin.action (h.area.mode hc.hit ht hc.slope.le) rfl hs hc.hit ht hc.slope
  obtain ⟨k,hk,hm,hQ⟩:=Juniper.release h.area h.span.q hs hc.hit ht hc.slope h.paid.1 (h.paid.2.1.trans_lt h.paid.2.2)
  apply excluded hc' h hs he hb hk hm
  intro hv
  have hh:∀ᶠt in 𝓝[<] x,D (t,base p)≤0:=by
    filter_upwards [Ioo_mem_nhdsLT hc.hit.ray.pos] with t ht;exact hl _ ht
  have hS:=second hD (show D z=0 from sub_eq_zero.mpr hc.hit.fix) hr hh (above hc' hv)
  refine ⟨col D rad,fun _=>1,(col_reg hD rad).contDiffAt,?_,Eventually.of_forall (fun _ _=>⟨zero_lt_one,(one_mul _).symm⟩)⟩
  have hU:HasDerivAt (fun t:ℝ=>z+t • ((0,k):Point)) (0,k) 0:=by simpa using ((hasDerivAt_id' (0:ℝ)).smul_const ((0,k):Point)).const_add z
  have hz:z+(0:ℝ) • ((0,k):Point)=z:=by simp
  have hd:=Motion.col_D (a:=rad) hD hU hz
  have hf:HasDerivAt (fun t:ℝ=>col D rad (z+t • ((0,k):Point))) (col (col D rad) (0,k) z) 0:=
    (col_reg hD rad).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hU hz.symm
  exact (hf.unique hd).trans_gt ((Motion.Q_symm hD (0,k) rad).trans_gt (hQ hS))
end Chambers.Skies.Median.Haven.Willow