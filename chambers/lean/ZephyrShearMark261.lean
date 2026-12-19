import ZephyrShear261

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
variable {c : Params} {z : Plane} {b : Bool}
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

namespace Shear
variable (h:Shear p d s w)
include h
def widen (_:Shear p d s w) (m:Plane):Plane:=(s*m.1,w*m.2)
def shrink (_:Shear p d s w) (m:Plane):Plane:=(m.1/s,m.2/w)
theorem undo (m:Plane):h.widen (h.shrink m)=m:=by
  ext <;> dsimp [widen,shrink] <;> field_simp [h.width.ne',h.pos.ne']
theorem eval_snd (v:Plane):s*w*(vel (model d) v).2=(vel (model p) (h.widen v)).2:=by
  simp [vel,hom,model,widen]
  have he:=h.pole
  unfold g at he
  linear_combination he
theorem eval_fst (v:Plane):s^2*(vel (model d) v).1=(vel (model p) (h.widen v)).1+(s/w-1)*(vel (model p) (h.widen v)).2:=by
  simp [vel,hom,model,widen,h.q]
  have he:=h.origin
  unfold g at he
  have hh:(s/w-1)*w=s-w:=by field_simp [h.width.ne']
  linear_combination he+v.2*h.linear+v.2^2*h.bend+s*v.1*h.offset-s*v.1*v.2*hh
theorem zero (v:Plane):vel (model d) v=0↔vel (model p) (h.widen v)=0:=by
  rw [Prod.ext_iff,Prod.ext_iff]
  simp only [Prod.fst_zero,Prod.snd_zero]
  have he:=h.eval_snd v
  have hf:=h.eval_fst v
  rw [←he] at hf ⊢
  simp only [mul_eq_zero, (mul_pos h.pos h.width).ne',false_or]
  constructor
  · rintro ⟨hr,ht⟩;rw [hr,ht] at hf
    exact ⟨by simpa using hf.symm,ht⟩
  rintro ⟨hr,ht⟩;rw [hr,ht] at hf
  exact ⟨by simpa [h.pos.ne'] using hf,ht⟩
theorem tr_eq (v:Plane):s*tr (model d) v=tr (model p) (h.widen v)+(s-w)*v.2:=by
  simp [tr,model,widen,h.q]
  linear_combination h.offset
theorem det_eq (v:Plane):s^2*det (model d) v=det (model p) (h.widen v):=by
  simp [det,model,widen,h.q]
  linear_combination s*v.1*h.offset-2*v.2^2*h.bend-v.2*h.linear
theorem pure (hf:Pure (model p)):Pure (model d):=by
  intro v hv
  exact pos_of_mul_pos_right ((h.det_eq v).symm ▸ hf _ ((h.zero v).mp hv)) (sq_nonneg s)
theorem mark (he:p.field.eval m=0):d.field.eval (h.shrink m)=0:=by
  rw [evalu,h.zero,h.undo,←evalu,he]
theorem trace_eq (m:Plane):s*d.field.trace (h.shrink m)=p.field.trace m+(s/w-1)*m.2:=by
  rw [trace,trace,h.tr_eq,h.undo]
  unfold shrink
  field_simp [h.width.ne']
end Shear

end Zephyr
end Chambers.Ascend.Dune
