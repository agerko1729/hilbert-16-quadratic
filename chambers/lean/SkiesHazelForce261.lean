import SkiesHazelChart261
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

theorem along {P:ℝ→Data} (hs:DifferentiableAt ℝ D (site p 0)) (ht:HasDerivAt P k 0) (he:P 0=loadP p):
    HasDerivAt (fun t=>D (0,P t)) (col D (0,k) (site p 0)) 0:=by
  exact hs.hasFDerivAt.comp_hasDerivAt_of_eq _ ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk ht) (Prod.ext rfl he.symm)
variable (h:Mark p) (ha:Pin p (vertex p) a) (H:Signed (field (model p)) (vertex p))
include h ha
theorem lift:0<col (funD a H) liftJ (site p 0):=by
  let P:=fun t:ℝ=>(p.A,p.C,p.e,p.j+t)
  have he:P 0=loadP p:=by simp [P,loadP]
  have ht:HasDerivAt P liftJ.2 0:=(hasDerivAt_const 0 p.A).prodMk ((hasDerivAt_const 0 p.C).prodMk
    ((hasDerivAt_const 0 p.e).prodMk ((hasDerivAt_id' (0:ℝ)).const_add p.j)))
  have hf:=along ((reg h ha H).differentiableAt (by norm_num)) ht he
  have hv:(fun t=>funD a H (0,P t))=(fun t:ℝ=>t):=by
    ext t;rw [value0,depth_eq]
    change p.j+t-Ascend.ceiling p p.A p.e=t
    rw [h.ceiling];ring
  rw [hv] at hf
  exact (hf.unique (hasDerivAt_id' _)).trans_gt zero_lt_one
theorem stays (hg:grade p=0) (t:ℝ):col (funD a H) (0,sweep p t) (site p 0)=0:=by
  have hf:=along ((reg h ha H).differentiableAt (by norm_num)) (velocity h hg t) (axis_start h _)
  have hv:(fun u=>funD a H (0,axis p (sweep p t) u))=(fun _:ℝ=>0):=by
    ext u;rw [value0,axis_depth]
  rw [hv] at hf
  exact hf.unique (hasDerivAt_const _ _)
theorem force (hg:grade p=0) (ht:0<t):0<col (response a H) (0,sweep p t) (site p 0):=by
  let k:=sweep p t
  let P:=axis p k
  let Q:=pack p ∘ P
  have hP:HasDerivAt P k 0:=velocity h hg t
  have h₀:P 0=loadP p:=axis_start h k
  have hQ:DifferentiableAt ℝ Q 0:=((pack_reg (ω:=⊤) p).differentiable (by simp)).differentiableAt.comp _ hP.differentiableAt
  have ho:Q 0=code p:=by unfold Q;rw [comp_apply,h₀];rfl
  have hs:0<deriv (fun u=>grade (form (Q u))) 0:=(slopeG h k).deriv.trans_gt (growth h hg ht)
  have hu:=Vale.Germ.open_rises h ha H ((Vale.grade_eq_zero h).mp hg) hQ ho
    (Eventually.of_forall fun s=>axis_depth p k s) hs
  exact (along ((response_reg h ha H).differentiableAt (by norm_num)) hP h₀).deriv.symm.trans_gt hu
end Weak
end Chambers.Skies.Median.Haven.Hazel