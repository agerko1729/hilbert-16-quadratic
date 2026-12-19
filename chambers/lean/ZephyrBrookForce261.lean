import ZephyrBrookGuard261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} 
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p d:Params} {s w:ℝ}

namespace Brook
open Stream.Rill
variable {t:ℝ}
open Arch.Arc.Loom (Scene)
open Joint (loc)
open Motion (col)
theorem response_pos (a:Scene p m) (h:High p) (hx:Cross p m x) (hd:deriv (Δ p m) x=0):
    0<fderiv ℝ a.gap (pt p x) (crosswind p (dir p),0):=by
  have he:(crosswind p (dir p),(0:ℝ))= -(crosswind p (Stream.Rill.wind p (push p) (-push p)),0):=by
    unfold dir crosswind;ext <;> dsimp <;> ring
  have h₀:0≤Stream.Rill.H p:=by unfold Stream.Rill.H;rw [Stream.start h.toSun,h.pole];simp
  rw [he,map_neg,neg_pos,impulse a h.toSun hx,speedF_eq h.toSun]
  have he:=(origin_debit a.thread h.toSun h₀ hx hd).1
  have hg:0<col a.thread.val shear (loc p x):=a.thread.push h.toSun hx hd (Load.light _ 1 0 (by simp))
  have hh:0<col a.thread.val bias (loc p x):=a.thread.push h.toSun hx hd (Load.light _ 0 1 (by simp))
  unfold col at *
  rw [map_add,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  linarith only [mul_pos (edge h) hg,mul_pos (edge h) hh,he]
theorem High.roadD (h:High p) (ht:p.A≤t):
    HasDerivAt (road p) (k₀ p t • crosswind (run p t) (dir (run p t))) t:=by
  have hv:HasDerivAt (fun t:ℝ=>t) (k₀ p t*(dir (run p t)).1) t:=by rw [h.aD ht];exact hasDerivAt_id' _
  have hz:(dir (run p t)).2.2=0:=by rw [base_eq (h.high ht)]
  have he:=((hasDerivAt_const t (p.q,p.C)).prodMk (hv.prodMk ((h.eD ht).prodMk (hasDerivAt_const t (0:ℝ)))))
  apply he.congr_deriv
  unfold crosswind V speedF ed
  rw [hz]
  ext <;> simp [smul_eq_mul]
theorem High.moves (h:High p) (ht:p.A≤t) (a:Scene (run p t) m) (hx:Cross (run p t) m x) (hd:deriv (Δ (run p t) m) x=0):
    0<deriv (fun s=>a.gap (road p s,x)) t:=by
  have he:pt (run p t) x=(road p t,x):=by simp [pt,run]
  have hd:=response_pos a (h.high ht) hx hd
  have ha:AnalyticAt ℝ a.gap (pt (run p t) x):=(a.reg (h.high ht).toSun hx.ray hx.zero).1
  have hh:HasDerivAt (fun u=>(road p u,x)) (k₀ p t • (crosswind (run p t) (dir (run p t)),(0:ℝ))) t:=by
    simpa using (h.roadD ht).prodMk (hasDerivAt_const t x)
  have hh:= (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq t hh he).deriv
  rw [map_smul,smul_eq_mul] at hh
  exact hh.trans_gt (mul_pos (h.positive ht) hd)

end Brook

end Zephyr
end Chambers.Ascend.Dune
